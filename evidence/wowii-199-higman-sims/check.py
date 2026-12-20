"""Validate the small Higman–Sims certificate without searching for any witnesses."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
import json
from collections.abc import Iterable
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

ORDER = 100
DOMAIN = range(ORDER)
Pair = tuple[int, int]
Graph = tuple[int, ...]  # Open neighborhoods as bit sets.


class Invalid(ValueError):
    pass


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise Invalid(reason)


def integers(x: object, n: int, upper: int) -> tuple[int, ...]:
    if (
        not isinstance(x, list)
        or len(x) != n
        or not all(type(v) is int and 0 <= v < upper for v in x)
    ):
        raise Invalid("integer list")
    return tuple(x)


@dataclass(frozen=True)
class Example:
    graph: Graph
    solid: Graph
    cycle: tuple[int, ...]
    mate: tuple[int, ...]

    def edges(self, m: int) -> Iterable[Pair]:
        """Label (i,a) by i*m+a. Output each edge only once."""
        require(m >= 1, "fiber size")
        for i, j in combinations(DOMAIN, 2):
            if self.solid[i] >> j & 1:
                for a in range(m):
                    for b in range(m):
                        yield (i * m + a, j * m + b)
            elif self.mate[i] == j:
                for a in range(m):
                    yield (i * m + a, j * m + a)

    def tour(self, m: int) -> tuple[int, ...]:
        return tuple(i * m + a for a in range(m) for i in self.cycle)


def base(hexads: tuple[int, ...]) -> Graph:
    """Apex, points and blocks of a 3-(22,6,1) design."""
    require(
        len(set(hexads)) == 77 and all(x.bit_count() == 6 for x in hexads), "hexads"
    )
    for triple in combinations(range(22), 3):
        mask = sum(1 << i for i in triple)
        require(sum(x & mask == mask for x in hexads) == 1, "Steiner triple coverage")
    neighbors = [0] * ORDER

    def add(i: int, j: int) -> None:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i

    for j in range(1, 23):
        add(0, j)
    for i, x in enumerate(hexads, 23):
        for bit in range(22):
            if x >> bit & 1:
                add(i, bit + 1)
        for j in range(23, i):
            if not x & hexads[j - 23]:
                add(i, j)
    return tuple(neighbors)


def check_local(g: Graph) -> None:
    require(all(row.bit_count() == 22 for row in g), "degree")
    for x, y in combinations(DOMAIN, 2):
        adj = bool(g[x] >> y & 1)
        require((g[x] & g[y]).bit_count() == (0 if adj else 6), "common neighbors")
        if not adj:
            continue
        # Check the local graph used in the moment argument for every edge.
        subset = ((1 << ORDER) - 1) ^ (g[x] | g[y])
        outside = [z for z in DOMAIN if subset >> z & 1]
        require(
            len(outside) == 56
            and all((g[z] & subset).bit_count() == 10 for z in outside),
            "edge complement",
        )
        for u, v in combinations(outside, 2):
            require(
                (g[u] & g[v] & subset).bit_count() == (0 if g[u] >> v & 1 else 2),
                "common neighbors in the edge complement",
            )


def load(path: Path) -> Example:
    data = json.loads(path.read_text())
    require(
        isinstance(data, dict) and set(data) == {"hexads", "matching_groups", "cycle"},
        "fields",
    )
    g = base(integers(data["hexads"], 77, 1 << 22))
    cycle = integers(data["cycle"], ORDER, ORDER)
    require(set(cycle) == set(DOMAIN), "tour labels")
    rows = data["matching_groups"]
    require(isinstance(rows, list) and 1 <= len(rows) <= 7, "matching groups")
    mate = [-1] * ORDER
    for row in rows:
        require(isinstance(row, list) and bool(row), "empty group")
        pairs = [integers(entry, 2, ORDER) for entry in row]
        for u, v in pairs:
            require(mate[u] == mate[v] == -1 and g[u] >> v & 1 == 1, "matching")
            mate[u], mate[v] = v, u
        for p, q in combinations(pairs, 2):
            require(
                any(g[i] >> j & 1 for i in p for j in q),
                "two edges without a cross edge",
            )
    require(-1 not in mate, "perfect matching")
    solid = tuple(g[i] ^ (1 << mate[i]) for i in DOMAIN)
    for i, u in enumerate(cycle):
        require(solid[u] >> cycle[i - 1] & 1 == 1, "solid cycle")
    check_local(g)
    for u, v in combinations(DOMAIN, 2):
        require(
            any(solid[u] >> w & 1 and solid[w] & solid[v] for w in DOMAIN),
            "length-three path",
        )
    return Example(g, solid, cycle, tuple(mate))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path(__file__).with_name("certificate.json"),
    )
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--neighborhoods",
        action="store_true",
        help="output the 21 solid neighbors followed by the mate of each label",
    )
    modes.add_argument(
        "--edges", type=int, metavar="M", help="output the graph as an edge list"
    )
    modes.add_argument(
        "--cycle", type=int, metavar="M", help="output a Hamiltonian cycle"
    )
    args = parser.parse_args()
    b = load(args.certificate)
    if args.neighborhoods:
        for u in DOMAIN:
            print(*(v for v in DOMAIN if b.solid[u] >> v & 1), b.mate[u])
    elif args.edges is not None:
        for edge in b.edges(args.edges):
            print(*edge)
    elif args.cycle is not None:
        require(args.cycle >= 1, "fiber size")
        print(*b.tour(args.cycle))
    else:
        print(
            "Checked 77 hexads, 100 labels, 1100 edge complements, the matching, cycle and paths."
        )


if __name__ == "__main__":
    main()
