"""Small certificates that do not depend on which edges survive at matched joins."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from functools import cache
from itertools import combinations
from pathlib import Path

from check import DOMAIN, Example, Pair, load, require


@dataclass(frozen=True)
class Level:
    matched_pairs: int
    choices: int
    max_additional: int


def pair_bounds(b: Example) -> list[Level]:
    """Choose all doubled pairs. Each further singleton must avoid all endpoints."""

    @cache
    def independent(allowed: int) -> int:
        if not allowed:
            return 0
        x = allowed & -allowed
        mask = allowed ^ x
        return max(
            independent(mask), 1 + independent(mask & ~b.graph[x.bit_length() - 1])
        )

    counts = [0] * (len(b.mate) // 2 + 1)
    remaining = [0] * len(counts)

    def extend(pairs: tuple[Pair, ...], depth: int, allowed: int) -> None:
        counts[depth] += 1
        if depth >= 4:
            remaining[depth] = max(remaining[depth], independent(allowed))
        for i, (x, y) in enumerate(pairs):
            if (allowed >> x) & (allowed >> y) & 1:
                extend(pairs[i + 1 :], depth + 1, allowed & ~(b.graph[x] | b.graph[y]))

    all_pairs = tuple((x, y) for x, y in enumerate(b.mate) if x < y)
    extend(all_pairs, 0, (1 << len(b.mate)) - 1)
    levels = [Level(j, c, remaining[j]) for j, c in enumerate(counts) if c and j >= 4]
    require(
        all(2 * r.matched_pairs + r.max_additional < 18 for r in levels),
        "eighteen labels with at least four doubled pairs",
    )
    return levels


@dataclass(frozen=True)
class Sixth:
    holes: int
    four_or_more: int
    tested: int
    possible: int


def sixth_blocks(b: Example) -> Sixth:
    """Test disjointness alone. We do not require the solid sets to cover."""
    holes = eligible = tested = possible = 0
    for q, p in enumerate(b.graph):
        for x, y in combinations([i for i in DOMAIN if p >> i & 1], 2):
            holes += 1
            heavy = p ^ (1 << x) ^ (1 << y)
            shared = b.graph[x] & b.graph[y] & ~(1 << q)
            through = [i for i in DOMAIN if shared >> i & 1]
            require(len(through) == 5, "blocks through two points")
            if sum(heavy >> b.mate[i] & 1 for i in through) < 4:
                continue
            eligible += 1
            covered = 0
            for i in through:
                covered |= heavy & b.solid[i]
            for v in DOMAIN:
                if (b.graph[x] ^ b.graph[y]) >> v & 1:
                    tested += 1
                    if not (covered & b.solid[v]):
                        possible += 1
    require(
        holes == 23100 and possible == 0, "sixth block with disjoint solid neighbors"
    )
    return Sixth(holes, eligible, tested, possible)


@dataclass(frozen=True)
class Weight:
    first: int
    second: int
    coefficient: int


@dataclass(frozen=True)
class Lifts:
    free: int
    by_pair: list[Weight]


def weights(b: Example) -> Lifts:
    """Each allowed choice uses either one variable join or none."""
    count = {(i, j): 0 for i, j in enumerate(b.mate) if i < j}
    free = 0
    for q, p in enumerate(b.graph):
        for x, y in combinations([i for i in DOMAIN if p >> i & 1], 2):
            blocks = b.graph[x] & b.graph[y] & ~(1 << q)
            heavy = p ^ (1 << x) ^ (1 << y)
            if any(blocks >> b.mate[i] & 1 for i in DOMAIN if heavy >> i & 1):
                continue
            for z in (x, y):
                target = b.mate[z]
                if blocks >> target & 1:
                    count[min(z, target), max(z, target)] += 1
                else:
                    free += 1
    require(free == 12196 and sum(count.values()) == 4690, "branch coefficients")
    return Lifts(free, [Weight(i, j, w) for (i, j), w in count.items()])


@dataclass(frozen=True)
class Certificate:
    levels: list[Level]
    sixth: Sixth
    lifts: Lifts


if __name__ == "__main__":
    base = load(Path(__file__).with_name("certificate.json"))
    cert = Certificate(pair_bounds(base), sixth_blocks(base), weights(base))
    print(json.dumps(asdict(cert), indent=2))
