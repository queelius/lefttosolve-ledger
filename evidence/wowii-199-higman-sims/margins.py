"""Exact finite checks for the degree bands and the number of allowed assignments."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
import csv
import math
import sys
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path

from check import DOMAIN, Example, load, require


def label_counts(base: Example) -> tuple[int, int]:
    """Two invariant colorings of the fixed labeled graph with its matching."""
    neighbors = tuple([i for i in DOMAIN if row >> i & 1] for row in base.solid)
    first = tuple(
        sum(base.mate[j] in neighbors[base.mate[i]] for j in neighbors[i])
        for i in DOMAIN
    )
    second = {(first[i], tuple(sorted(first[j] for j in neighbors[i]))) for i in DOMAIN}
    return len(set(first)), len(second)


@dataclass(frozen=True)
class Band:
    total: int
    regular: int


def degree_band(m: int, r: int) -> Band:
    """Fix row and column degrees in {r,r+1}, count matrices with labeled lines."""

    @cache
    def fill(n: int, histogram: tuple[int, ...]) -> int:
        if not n:
            return int(histogram[0] == m)
        remaining = sum(j * c for j, c in enumerate(histogram))
        high = remaining - r * n
        if not 0 <= high <= n:
            return 0
        demand = r + int(high > 0)
        # Fill the next row, grouping columns by their remaining demand.
        # A column needing all remaining rows is compulsory.
        eligible = tuple((j, c) for j, c in enumerate(histogram) if j and c)
        if any(j > n for j, c in eligible):
            return 0
        choices = tuple(
            (c,) if j == n else range(min(c, demand) + 1) for j, c in eligible
        )
        total = 0
        for used in product(*choices):
            if sum(used) != demand:
                continue
            next_hist = list(histogram)
            weight = 1
            for (j, c), k in zip(eligible, used, strict=True):
                weight *= math.comb(c, k)
                next_hist[j] -= k
                next_hist[j - 1] += k
            total += weight * fill(n - 1, tuple(next_hist))
        return total

    samples = [fill(m, (0,) * r + (m - k, k)) for k in range(m + 1)]
    answer = Band(
        sum(math.comb(m, k) ** 2 * value for k, value in enumerate(samples)), samples[0]
    )
    fill.cache_clear()
    return answer


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--end", type=int, default=10)
    parser.add_argument("--start", type=int, default=4)
    args = parser.parse_args()
    base = load(Path(__file__).with_name("certificate.json"))
    colors = label_counts(base)
    require(colors[1] == len(DOMAIN), "label signatures are not distinct")
    print("Distinct colors", *colors, file=sys.stderr)
    joins = len(base.mate) // 2
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(
        (
            "m",
            "central_min",
            "central_matrices",
            "central_regular",
            "ln_band_over_main_term",
            "log2_admissible",
            "log10_wholly_above_half",
        )
    )

    def mass(bands: list[Band], lo: int) -> int:
        return sum(q.total**joins for q in bands[lo:]) - sum(
            q.regular**joins for q in bands[lo + 1 :]
        )

    for m in range(args.start, args.end + 1):
        if m < 4:
            raise ValueError(m)
        bands = [degree_band(m, r) for r in range(m)]
        require(
            all(
                b.total == c.total for b, c in zip(bands, reversed(bands), strict=True)
            ),
            "complement symmetry",
        )

        total = mass(bands, 0)
        high = mass(bands, m // 2 + 1)
        center = (m - 1) // 2
        k = center - (m - 1) / 2
        central = bands[center]
        predicted = (
            m * m * math.log(2)
            + m * math.log(2 / (math.pi * m))
            + math.log(m)
            + 0.5 * math.log(math.pi / 2)
            + math.log(math.comb(2 * m, m))
            - 2
            - 2 * k * k
        )
        output.writerow(
            (
                m,
                center,
                central.total,
                central.regular,
                round(math.log(central.total) - predicted, 8),
                round(math.log2(total), 6),
                round(math.log10(high) - math.log10(total), 8),
            )
        )
        sys.stdout.flush()


if __name__ == "__main__":
    main()
