"""Directed path through every matched pair under the two double Hall conditions.

A run with no extra cuts emits a *necessary* CNF for a smallest counterexample.
Use replay.py to add further necessary conditions and verify LRAT refutations.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from itertools import combinations, pairwise, permutations, product
from pathlib import Path
from typing import TypeAlias

from audit import check_obstruction

Type: TypeAlias = tuple[int, ...]
Arc: TypeAlias = tuple[int, int]
Rows: TypeAlias = tuple[int, ...]


def partitions(n: int, lower: int = 2) -> Iterator[Type]:
    if n == 0:
        yield ()
    for d in range(lower, n + 1):
        for p in partitions(n - d, d):
            yield (d, *p)


@dataclass
class Encoding:
    sizes: Type
    compact: bool

    def __post_init__(self) -> None:
        if len(self.sizes) < 3 or min(self.sizes) < 2:
            raise ValueError(self.sizes)
        self.n = sum(self.sizes)
        self.vertices = tuple(range(self.n))
        self.cycles = tuple(
            tuple(range(sum(self.sizes[:i]), sum(self.sizes[: i + 1])))
            for i in range(len(self.sizes))
        )
        self.succ = tuple(y for block in self.cycles for y in block[1:] + block[:1])
        self.variables = self.n * self.n
        self.clauses: list[tuple[int, ...]] = []
        for i in self.vertices:
            self.add(self.var(i, self.succ[i]))
            self.add(self.var(i, i))  # store closed rows

    def new(self) -> int:
        self.variables += 1
        return self.variables

    def var(self, i: int, j: int) -> int:
        return i * self.n + j + 1

    def add(self, *lits: int) -> None:
        self.clauses.append(lits)

    def forbid(self, arcs: Iterable[Arc]) -> None:
        selected = tuple(arcs)
        check_obstruction(self.sizes, selected)
        self.add(*(-self.var(i, j) for i, j in selected))

    def hall(self, group: Type, flip: bool) -> None:
        if not self.compact:
            # Witnesses w imply at least two neighbors in group. One clause per
            # possible exception suffices, or just the diagonal exception if known.
            witnesses = []
            k = len(group)
            for j in self.vertices:
                w = self.new()
                witnesses.append(w)
                for omit in (j,) if j in group else group:
                    self.add(
                        -w,
                        *(
                            self.var(j, i) if flip else self.var(i, j)
                            for i in group
                            if i != omit
                        ),
                    )
            for chosen in combinations(witnesses, self.n - k + 1):
                self.add(*chosen)
            return
        # A column already hit by the diagonal and a cycle edge is free.
        # One fixed hit needs only one more. Otherwise choose two distinct hits.
        k = len(group)
        witnesses = []
        for j in self.vertices:
            known = [
                i
                for i in group
                if i == j or (self.succ[j] == i if flip else self.succ[i] == j)
            ]
            if len(known) >= 2:
                k -= 1
                continue
            w = self.new()
            witnesses.append(w)
            for omit in known or group:
                self.add(
                    -w,
                    *(
                        self.var(j, i) if flip else self.var(i, j)
                        for i in group
                        if i != omit
                    ),
                )
        if k <= 0:
            return
        if k <= 3 or k >= len(witnesses) - 1:
            for chosen in combinations(witnesses, len(witnesses) - k + 1):
                self.add(*chosen)
            return
        # prev[j-1] implies at least j of the witnesses seen so far.
        prev: list[int] = []
        for item in witnesses:
            curr = []
            for t in range(min(k, len(prev) + 1)):
                v = self.new()
                curr.append(v)
                prefix = (-v, prev[t]) if t < len(prev) else (-v,)
                self.add(*prefix, item)
                if t:
                    self.add(*prefix, prev[t - 1])
            prev = curr
        self.add(prev[-1])

    def port_paths(self) -> None:
        # Each block is opened once. Use the fixed cyclic order, with any
        # entry and the corresponding exit. A full chain is a spanning path.
        full = (1 << len(self.cycles)) - 1
        states = {}
        for mask in range(1, full + 1):
            for b in indices(mask):
                rest = mask ^ (1 << b)
                for j in self.cycles[b]:
                    v = self.new()
                    states[mask, j] = v
                    if not rest:
                        self.add(v)
                    if mask == full:
                        self.add(-v)
                    for c in indices(rest):
                        for i in self.cycles[c]:
                            self.add(-states[rest, i], -self.var(i, self.succ[j]), v)

    def middle_paths(self) -> None:
        if len(self.sizes) != 3:
            return
        for left, middle, right in permutations(self.cycles):
            if len(middle) < 4 or len(middle) > 11:
                continue
            # Start anywhere in left, traverse a spanning path of middle,
            # then reach right. This opens each outer cycle just once.
            full = sum(1 << i for i in middle)
            states = {}
            sub = 0
            while sub != full:
                sub = (sub - full) & full
                for x in indices(sub):
                    v = self.new()
                    states[sub, x] = v
                    rest = sub ^ (1 << x)
                    if not rest:
                        for i in left:
                            self.add(-self.var(i, x), v)
                    for y in indices(rest):
                        self.add(-states[rest, y], -self.var(y, x), v)
                    if sub == full:
                        for j in right:
                            self.add(-v, -self.var(x, j))

    def one_pass(self) -> None:
        # Any directed cycle using one cut per distinct block improves the
        # cover. Encode up to six breaks. Use rotations only once.
        for k in range(5, min(6, len(self.sizes)) + 1):
            for chosen in combinations(self.cycles, k):
                for tails in product(*chosen):
                    for other in permutations(tails[1:]):
                        p = tails[:1] + other
                        self.forbid((i, self.succ[j]) for i, j in zip(p, p[1:] + p[:1]))

    def min_degree(self) -> None:
        for i, j in permutations(self.vertices, 2):
            self.add(*(self.var(i, k) for k in self.vertices if k not in (i, j)))
            self.add(*(self.var(k, i) for k in self.vertices if k not in (i, j)))

    def triples(self) -> None:
        for flip in (False, True):
            for triple in combinations(self.vertices, 3):
                self.hall(triple, flip)

    def pairs(self) -> None:
        for flip in (False, True):
            for pair in combinations(self.vertices, 2):
                self.hall(pair, flip)

    def leaders(self, limit: int = 30) -> None:
        # The maximal row-major labeling suffices. Compare to each generator.
        def compare(image: list[int], transpose: bool = False) -> None:
            prefix = ()
            remaining = limit
            for i, j in product(self.vertices, repeat=2):
                if i == j or self.succ[i] == j:
                    continue
                a = self.var(i, j)
                b = (
                    self.var(image[j], image[i])
                    if transpose
                    else self.var(image[i], image[j])
                )
                if a == b:
                    continue
                self.add(*prefix, a, -b)
                remaining -= 1
                if remaining == 0:
                    return
                w = self.new()
                self.add(*prefix, a, w)
                self.add(*prefix, -b, w)
                prefix = (-w,)

        reverse = list(self.vertices)
        for block in self.cycles:
            reverse[block[0] : block[-1] + 1] = block[:1] + block[:0:-1]
            for shift in range(1, len(block)):
                image = list(self.vertices)
                image[block[0] : block[-1] + 1] = block[shift:] + block[:shift]
                compare(image)
        compare(reverse, True)
        for a, b in combinations(self.cycles, 2):
            if len(a) != len(b):
                continue
            for shift in range(len(a)):
                image = list(self.vertices)
                for i, j in zip(a, b[shift:] + b[:shift]):
                    image[i], image[j] = j, i
                compare(image)

    def ring_cuts(self, bound: int = 4) -> None:
        # Cut t original arcs in the cycle factor. Each of the t segments
        # begins at succ(cut) and ends at the next cut in the same cycle.
        # Forbid reconnecting into fewer cycles or same count but lower sum
        # of squared lengths. Never use a diagonal edge as an arc.
        for k in range(2, min(self.n, bound) + 1):
            orders = tuple(
                p
                for p in permutations(range(k))
                if all(i != j for i, j in enumerate(p))
            )
            for cuts in combinations(self.vertices, k):
                owners = [b for b in self.cycles if any(i in cuts for i in b)]
                if len(owners) < 2:
                    continue
                target = len(owners), sum(len(b) ** 2 for b in owners)
                for p in orders:
                    arcs = tuple((i, self.succ[cuts[j]]) for i, j in zip(cuts, p))
                    if any(i == j for i, j in arcs):
                        continue
                    next_vertex = list(self.succ)
                    for i, j in arcs:
                        next_vertex[i] = j
                    rank = score(owners, next_vertex)
                    if rank < target:
                        self.forbid(arcs)

    def path_cuts(self, extra: int = 1, limit: int = 100_000) -> None:
        # Open every block once, then split up to 'extra' more arcs.
        for k in range(len(self.sizes), len(self.sizes) + extra + 1):
            for cuts in combinations(self.vertices, k):
                if not all(any(i in cuts for i in b) for b in self.cycles):
                    continue
                segments = []
                for i in cuts:
                    j = self.succ[i]
                    while j not in cuts:
                        j = self.succ[j]
                    segments.append((self.succ[i], j))
                for p in permutations(segments):
                    arcs = tuple((x[1], y[0]) for x, y in pairwise(p))
                    if any(self.succ[i] == j for i, j in arcs):
                        continue
                    self.forbid(arcs)
                    limit -= 1
                    if not limit:
                        return

    def dimacs(self, path: Path) -> None:
        with path.open("w", encoding="ascii") as f:
            f.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for c in self.clauses:
                f.write(" ".join(map(str, c)) + " 0\n")


def indices(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def score(blocks: Iterable[Type], succ: list[int]) -> tuple[int, int]:
    seen = set()
    count = squares = 0
    for block in blocks:
        for i in block:
            if i in seen:
                continue
            length = 0
            while i not in seen:
                seen.add(i)
                length += 1
                i = succ[i]
            count += 1
            squares += length * length
    return count, squares
