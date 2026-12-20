"""Eliminate supports incompatible with a cover in the one-third theorem."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
import csv
import sys
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import reduce
from itertools import combinations
from operator import and_, or_
from pathlib import Path

from check import DOMAIN, Example, load, require

Support = tuple[int, ...]


def indices(mask: int) -> Iterator[int]:
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask -= first


def union(masks: Iterable[int]) -> int:
    return reduce(or_, masks, 0)


def candidates(base: Example) -> Iterator[Support]:
    for i in DOMAIN:
        yield (i,)
    for size in (2, 3):
        for labels in combinations(DOMAIN, size):
            mask = sum(1 << i for i in labels)
            if all(mask & base.solid[base.mate[i]] for i in labels):
                yield labels


@dataclass(frozen=True)
class Catalog:
    supports: tuple[Support, ...]
    containing: tuple[int, ...]
    compatible: tuple[int, ...]

    @classmethod
    def build(cls, base: Example) -> Catalog:
        supports = tuple(candidates(base))
        refs = [0] * len(DOMAIN)
        universe = (1 << len(supports)) - 1
        singletons = 0
        for slot, labels in enumerate(supports):
            if len(labels) == 1:
                singletons |= 1 << slot
            for k in labels:
                refs[k] |= 1 << slot

        # Entry k gives the partners that touch k in the full or solid graph.
        full = tuple(union(refs[u] for u in indices(row)) for row in base.graph)
        solid = tuple(union(refs[u] for u in indices(row)) for row in base.solid)

        def partners(labels: Support) -> int:
            sites = union(base.solid[i] for i in labels)
            missed = union(refs[j] for j in DOMAIN if not (sites >> j & 1))
            every = reduce(and_, (solid[i] for i in labels))
            blank = universe ^ union(full[i] for i in labels)
            return blank | (every & ~missed) | (singletons if len(labels) == 1 else 0)

        return cls(supports, tuple(refs), tuple(map(partners, supports)))

    def rounds(self) -> Iterator[tuple[int, tuple[int, ...]]]:
        active = (1 << len(self.supports)) - 1
        while True:
            yield (
                active,
                tuple(
                    sum(len(self.supports[i]) == size for i in indices(active))
                    for size in (1, 2, 3)
                ),
            )
            remaining = sum(
                1 << i
                for i in indices(active)
                if all(active & self.compatible[i] & mask for mask in self.containing)
            )
            if remaining == active:
                break
            active = remaining
        require(
            all(len(self.supports[i]) == 1 for i in indices(active))
            and active.bit_count() == len(DOMAIN),
            "fixed point",
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--detail", action="store_true", help="print each retained support"
    )
    args = parser.parse_args()
    base = load(Path(__file__).with_name("certificate.json"))
    catalog = Catalog.build(base)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.detail:
        writer.writerow(("round", "singles", "pairs", "triples", "total"))
    for step, (active, counts) in enumerate(catalog.rounds()):
        if args.detail:
            for i in indices(active):
                writer.writerow((step, *catalog.supports[i]))
        else:
            writer.writerow((step, *counts, active.bit_count()))


if __name__ == "__main__":
    main()
