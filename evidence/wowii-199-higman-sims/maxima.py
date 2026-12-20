"""Enumerate the patterns remaining in the equality proof and count their lifts."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import json
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from check import DOMAIN, Example, load, require

SOURCE = Path(__file__).with_name("certificate.json")


def partial_choices(b: Example) -> tuple[int, ...]:
    """Try one matched edge per group, avoiding every cross edge."""
    groups = json.loads(SOURCE.read_text())["matching_groups"]
    choices = [0]
    lengths = []
    for group in (7, 6, 3, 1, 2, 4, 5):
        choices = [
            s | (1 << u) | (1 << v)
            for s in choices
            for u, v in groups[group - 1]
            if not s & (b.graph[u] | b.graph[v])
        ]
        lengths.append(len(choices))
    return tuple(lengths)


@dataclass(frozen=True)
class Census:
    free: int
    tied: int
    six: int
    misses: tuple[int, ...]

    def total(self, m: int) -> int:
        require(m >= 3, "fiber size")
        branches = (self.free + self.six) * m**6 + self.tied * m**5 if m <= 4 else 0
        stars = 100 * m if m >= 4 else 0
        return branches + stars


def census(b: Example) -> Census:
    free = tied = six = 0
    histogram = [0] * 6
    for q, p in enumerate(b.graph):
        points = [u for u in DOMAIN if p >> u & 1]
        for i, j in combinations(points, 2):
            # Two points have five common blocks and the central label q.
            through = b.graph[i] & b.graph[j] & ~(1 << q)
            group = [u for u in DOMAIN if through >> u & 1]
            require(len(group) == 5, "five blocks")
            heavy = p ^ (1 << i) ^ (1 << j)
            misses = sum(heavy >> b.mate[u] & 1 for u in group)
            histogram[misses] += 1
            if misses == 0:
                for z in (i, j):
                    if through >> b.mate[z] & 1:
                        tied += 1
                    else:
                        free += 1
            if misses < 4:
                continue
            # A sixth block through exactly one of the holes. Every heavy class
            # must have exactly one full join into the selected blocks.
            for u in DOMAIN:
                if not (b.graph[i] ^ b.graph[j]) >> u & 1:
                    continue
                seen = 0
                for v in (*group, u):
                    row = b.solid[v] & heavy
                    if seen & row:
                        break
                    seen |= row
                else:
                    if seen == heavy:
                        six += 1
    require(sum(histogram) == 23100, "hole pairs")
    return Census(free, tied, six, tuple(histogram))


def main() -> None:
    graph = load(SOURCE)
    sizes = partial_choices(graph)
    require(sizes[-1] == 0, "seven disjoint matched edges")
    result = census(graph)
    require(result.six == 0, "six centers")
    print(
        json.dumps(
            {
                "partial_choices": sizes,
                "by_misses": result.misses,
                "free": result.free,
                "tied": result.tied,
                "six": result.six,
                "largest_trees": [
                    {"m": m, "sets": result.total(m)} for m in (3, 4, 5, 7)
                ],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
