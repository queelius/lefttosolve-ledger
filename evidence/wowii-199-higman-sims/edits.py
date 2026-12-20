"""Check the label elimination for arbitrary edge edits in the projective examples."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import csv
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from check import DOMAIN, Example, Pair, load, require

# If fewer than m^2 edges change, two occurring types can exclude at most
# 24 labels between them. A label is excluded when every possible partner
# fails the neighborhood condition. See arbitrary.md for the argument.
LIMIT = 24


def adjacent(rows: tuple[int, ...], i: int, j: int) -> bool:
    return bool(rows[i] & (1 << j))


def candidates(base: Example) -> set[Pair]:
    return {
        (i, j)
        for i, j in combinations(DOMAIN, 2)
        if adjacent(base.solid, base.mate[i], j)
        and adjacent(base.solid, base.mate[j], i)
    }


def excluded(base: Example, pair: Pair, possible: Iterable[Pair]) -> frozenset[int]:
    """A label k seeing only the i side needs a partner seeing the j side."""
    partners = [0] * len(DOMAIN)
    for k, l in possible:
        partners[k] |= 1 << l
        partners[l] |= 1 << k
    return frozenset(
        k
        for i, j in (pair, (pair[1], pair[0]))
        for k in DOMAIN
        if adjacent(base.solid, i, k)
        and not adjacent(base.graph, j, k)
        and not (partners[k] & base.graph[j])
    )


@dataclass(frozen=True)
class Round:
    number: int
    before: int
    least: int
    most: int
    after: int


def prune(base: Example) -> Iterable[Round]:
    pairs = candidates(base)
    require(len(pairs) == 280, "initial alternating pairs")
    blocked = {p: frozenset[int]() for p in pairs}
    number = 0
    while blocked:
        number += 1
        new = {}
        for p, labels in blocked.items():
            possible = (
                q for q, other in blocked.items() if len(labels | other) <= LIMIT
            )
            new[p] = labels | excluded(base, p, possible)
        lengths = [len(v) for v in new.values()]
        old = blocked
        blocked = {p: k for p, k in new.items() if len(k) <= LIMIT}
        require(blocked != old, "elimination stopped before exhausting candidates")
        yield Round(number, len(old), min(lengths), max(lengths), len(blocked))


def main() -> None:
    base = load(Path(__file__).with_name("certificate.json"))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("round", "before", "min_excluded", "max_excluded", "after"))
    for step in prune(base):
        writer.writerow((step.number, step.before, step.least, step.most, step.after))


if __name__ == "__main__":
    main()
