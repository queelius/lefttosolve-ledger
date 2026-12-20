"""Higman–Sims graph from a binary Golay code, with a cycle and matching."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import json
from dataclasses import dataclass
from itertools import combinations

Graph = tuple[frozenset[int], ...]
Cycle = tuple[int, ...]


@dataclass(frozen=True)
class Construction:
    graph: Graph
    cycle: Cycle
    mate: tuple[int, ...]

    def solid(self) -> Graph:
        return tuple(n - {self.mate[i]} for i, n in enumerate(self.graph))


def hexads() -> list[int]:
    """Octads through the last two positions, shortened by those positions."""
    gen = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    out = []
    for u in range(1 << 12):
        code = 0
        for j in range(12):
            if u >> j & 1:
                code ^= gen << j
        if code.bit_count() == 7 and code >> 22:
            out.append(code & ((1 << 22) - 1))
    return sorted(out)


def higman_sims() -> Graph:
    # Apex 0, points 1..22, blocks 23..99.
    blocks = hexads()
    if len(blocks) != 77 or len(set(blocks)) != 77:
        raise ValueError(len(blocks))
    masks = [0] + [1 << i for i in range(22)] + blocks
    neighbors = [set() for _ in masks]
    for i, j in combinations(range(len(masks)), 2):
        if i == 0:
            edge = j <= 22
        elif j <= 22:
            edge = False
        elif i <= 22:
            edge = bool(masks[i] & masks[j])
        else:
            edge = not (masks[i] & masks[j])
        if edge:
            neighbors[i].add(j)
            neighbors[j].add(i)
    return tuple(map(frozenset, neighbors))


def find_cycle(g: Graph) -> Cycle:
    """Smallest residual degree first, then lowest label."""
    path = [0]
    unused = set(range(1, len(g)))

    def extend() -> bool:
        if not unused:
            return 0 in g[path[-1]]
        if not (g[0] & unused):
            return False
        for x in sorted(g[path[-1]] & unused, key=lambda v: (len(unused & g[v]), v)):
            unused.remove(x)
            path.append(x)
            if extend():
                return True
            path.pop()
            unused.add(x)
        return False

    if not extend():
        raise ValueError("no cycle")
    return tuple(path)


def build() -> Construction:
    g = higman_sims()
    h = find_cycle(g)
    mate = [0] * len(g)
    for u, v in zip(h[::2], h[1::2]):
        mate[u] = v
        mate[v] = u
    cs = find_cycle(tuple(n - {mate[i]} for i, n in enumerate(g)))
    return Construction(g, cs, tuple(mate))


Pair = tuple[int, int]


def matching_groups(b: Construction) -> list[list[Pair]]:
    """Color the graph in which two matched edges induce just those edges."""
    pairs = [(x, y) for x, y in enumerate(b.mate) if x < y]
    conflict = {
        p: {
            q
            for q in pairs
            if p != q and all(x not in b.graph[y] for x in p for y in q)
        }
        for p in pairs
    }
    colors: dict[Pair, int] = {}
    groups: list[list[Pair]] = []

    def forbidden(p: Pair) -> set[int]:
        return {colors[q] for q in conflict[p] if q in colors}

    while len(colors) < len(pairs):
        x = max(
            (p for p in pairs if p not in colors),
            key=lambda p: (len(forbidden(p)), len(conflict[p] - colors.keys()), -p[0]),
        )
        c = next(i for i in range(len(pairs)) if i not in forbidden(x))
        colors[x] = c
        if c == len(groups):
            groups.append([])
        groups[c].append(x)
    return groups


if __name__ == "__main__":
    b = build()
    print("{")
    print('  "hexads": ' + json.dumps(hexads()) + ",")
    print('  "matching_groups": [')
    print(",\n".join("    " + json.dumps(g) for g in matching_groups(b)))
    print("  ],")
    print('  "cycle": ' + json.dumps(b.cycle))
    print("}")
