"""Check the formulas against an independent exact optimizer on explicit graphs."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
import csv
import io
import subprocess
import sys
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from math import prod
from pathlib import Path

L = range(16)
DIRECTIONS = (1, 2, 4, 8, 15)
Pair = tuple[int, int]
Matching = tuple[Pair, ...]
RowFamily = dict[Pair, tuple[int, ...]]


def perfect(remaining: frozenset[int]) -> Iterator[Matching]:
    if not remaining:
        yield ()
        return
    x = min(remaining)
    for v in DIRECTIONS:
        y = x ^ v
        if y in remaining:
            for rest in perfect(remaining - {x, y}):
                yield ((x, y),) + rest


def direction_counts(pairs: Matching) -> tuple[int, ...]:
    return tuple(sorted(Counter(x ^ y for x, y in pairs).values(), reverse=True))


def squares(pairs: Matching) -> Iterator[tuple[int, int, int, int]]:
    """Start with each oriented matched edge. Find each opposite edge directly."""
    for x, y in pairs:
        for w, v in ((x, y), (y, x)):
            for a, b in pairs:
                if a == x:
                    continue
                for u, t in ((a, b), (b, a)):
                    if (w ^ u) in DIRECTIONS and (v ^ t) in DIRECTIONS:
                        yield w, v, t, u


def catalog() -> dict[tuple[int, ...], Matching]:
    representatives: dict[tuple[int, ...], Matching] = {}
    counts: Counter[tuple[int, ...]] = Counter()
    for matching in perfect(frozenset(L)):
        parts = direction_counts(matching)
        counts[parts] += 1
        representatives.setdefault(parts, matching)
        actual = list(squares(matching))
        if len(actual) != sum(x * x for x in parts) or {
            w for w, _, _, _ in actual
        } != set(L):
            raise ValueError(matching)
    if counts != {(8,): 5, (6, 2): 80, (4, 4): 60, (4, 2, 2): 360, (2, 2, 2, 2): 200}:
        raise ValueError(counts)
    return representatives


@dataclass(frozen=True)
class Result:
    order: int
    count: int


@dataclass(frozen=True)
class Graph:
    m: int
    joins: RowFamily

    def emit(self, file: io.StringIO) -> None:
        print(self.m, len(self.joins), file=file)
        for (x, y), rows in sorted(self.joins.items()):
            print(x, y, *rows, file=file)

    def neighborhoods(self) -> tuple[tuple[int, ...], ...]:
        all_bits = (1 << self.m) - 1
        rows = [[all_bits] * 16 for _ in range(self.m * 16)]
        for (i, j), family in self.joins.items():
            for v, row in enumerate(family):
                rows[i * self.m + v][j] = row
                rows[j * self.m + v][i] = sum(
                    ((r >> v) & 1) << u for u, r in enumerate(family)
                )
        return tuple(
            tuple(row[j] if (i // self.m) ^ j in DIRECTIONS else 0 for j in L)
            for i, row in enumerate(rows)
        )

    def formula(self) -> Result:
        m = self.m
        full = (1 << m) - 1
        neighbors = self.neighborhoods()
        losses = [5 * m - sum(mask.bit_count() for mask in row) for row in neighbors]
        D, e = max(losses), min(losses)
        if 2 * D > m - 2:
            raise ValueError("formula outside its domain")
        stars = 5 * m - e + 1
        fan = 4 * m + 5
        square = 4 * m + D + 4
        top = max(stars, fan, square)
        count = losses.count(e) if stars == top else 0
        if fan == top:

            def choices(q: int, w: int, z: int, i: int) -> int:
                leaf = q ^ i
                pair = leaf ^ w
                hit = neighbors[m * (q ^ w) + z][pair]
                return sum(
                    (hit >> v) & 1
                    for v in range(m)
                    if neighbors[pair * m + v][leaf] == full
                )

            for q in L:
                for w in DIRECTIONS:
                    for z in range(m):
                        count += prod(choices(q, w, z, i) for i in DIRECTIONS if i != w)
        if square == top:
            for _, v, t, u in squares(tuple(self.joins)):
                marked = losses[v * m : (v + 1) * m].count(D)
                missing = sum(
                    m - row[t].bit_count() for row in neighbors[u * m : (u + 1) * m]
                )
                count += 3 * (m - D) * marked * missing
        return Result(top, count)


def build(m: int, pairs: Matching, loss: int, irregular: bool = False) -> Graph:
    """Remove cyclic offsets. In irregular cases restore some edges or vary offsets."""
    joins: RowFamily = {}
    full = (1 << m) - 1
    for k, pair in enumerate(pairs):
        rows = []
        for i in range(m):
            cuts = loss - int(irregular and (i + k) % 3 == 0)
            stride = m - 1 if k % 2 else 1
            row = full ^ sum(
                1 << ((i * stride + offset + k) % m) for offset in range(cuts)
            )
            rows.append(row)
        joins[pair] = tuple(rows)
    return Graph(m, joins)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument(
        "--full",
        action="store_true",
        help="also optimize all 705 perfect matchings at m=6, D=2",
    )
    args = parser.parse_args()
    all_pairs = catalog()
    regular = all_pairs[(8,)]
    samples = [
        Graph(3, {}),
        Graph(4, {}),
        build(4, regular, 1),
        build(4, regular[1:5], 1, True),
        build(5, regular, 1),
    ]
    for pattern in sorted(all_pairs):
        pairs = all_pairs[pattern]
        samples.extend(
            (build(6, pairs, 2), build(6, pairs, 2, True), build(7, pairs, 2))
        )
    samples.extend(
        (
            build(8, regular, 2),
            build(8, regular, 3),
            build(8, all_pairs[(4, 2, 2)][1:4], 2),
        )
    )
    # Outside the sufficient region. A smaller matched degree permits larger trees.
    shifted = tuple(sum(1 << ((v + a) % 6) for a in (0, 1, 3)) for v in range(6))
    controls = [
        build(6, regular, 3),
        build(4, regular, 2),
        build(3, regular, 1),
        Graph(6, {pair: shifted for pair in regular}),
    ]
    extras = (
        [
            build(6, pairs, 2)
            for pairs in perfect(frozenset(L))
            if pairs not in all_pairs.values()
        ]
        if args.full
        else []
    )
    samples.extend(extras)
    stream = io.StringIO()
    for graph in samples + controls:
        graph.emit(stream)
    run = subprocess.run(
        [args.solver.resolve()],
        input=stream.getvalue(),
        text=True,
        check=True,
        capture_output=True,
    )
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        (
            "sample",
            "class_size",
            "directions",
            "max_missing",
            "min_missing",
            "largest_tree",
            "count",
            "passes_tree_bound",
        )
    )
    for idx, (g, line) in enumerate(
        zip(samples + controls, run.stdout.splitlines(), strict=True)
    ):
        size, count = map(int, line.split())
        result = Result(size, count)
        losses = [
            5 * g.m - sum(n.bit_count() for n in row) for row in g.neighborhoods()
        ]
        D, e = max(losses), min(losses)
        if idx < len(samples):
            if result != g.formula():
                raise ValueError(idx, result, g.formula())
        elif size <= 5 * g.m - D + 2:
            raise ValueError(idx, result)
        if len(samples) - len(extras) <= idx < len(samples):
            continue
        out.writerow(
            (
                idx if idx < len(samples) else idx - len(extras),
                g.m,
                "+".join(map(str, direction_counts(tuple(g.joins)))) or "none",
                D,
                e,
                size,
                count,
                int(size <= 5 * g.m - D + 2),
            )
        )


if __name__ == "__main__":
    main()
