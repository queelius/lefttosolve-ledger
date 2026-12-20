"""Enclose every cell of the representation-count law and audit it separately."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import csv
import sys
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from decimal import Decimal
from itertools import pairwise
from math import comb
from pathlib import Path

import crosscheck as other
import density
from density import SCALE, Interval, weighted
from orders import LAST, check

HERE = Path(__file__).resolve().parent
VARIANCE = HERE.parents[1] / "erdos11-tail" / "variance"
MOMENT_SCALE = 10**18


class ConsistencyError(ArithmeticError):
    """The two arithmetic methods or a moment identity disagree."""


@dataclass(frozen=True)
class Cell:
    length: int
    successes: int
    probability: Interval

    def fields(self) -> tuple[int, int, str, int, int]:
        # A normalized 24-digit lower bound. The upper bound has the
        # same unit and the next integer coefficient.
        p = self.probability.require_positive(28)
        rounded = Decimal(p.rounded(18))
        places = 23 - rounded.adjusted()
        lo = p.lo * 10**places // SCALE
        if not 10**23 <= lo < 10**24 or p.hi * 10**places > (lo + 1) * SCALE:
            raise ConsistencyError(self)
        # Certify nearest rounding to 18 significant digits by integers.
        center = int(rounded.scaleb(places))
        if not center - 500000 < lo or not lo + 1 < center + 500000:
            raise ConsistencyError(self)
        return self.length, self.successes, str(rounded), lo, places


def primary() -> Iterator[tuple[Cell, ...]]:
    primes = density.primes_through(density.CUTOFF)
    factors = density.tail_factors(primes)
    row = [density.no_hit(i, primes, factors) for i in range(LAST + 1)]
    # Columns indexed by the number k kept, rows by m before the large primes.
    # The j-th forward difference with sign (-1)^j forces j additional hits.
    kernel: list[list[Interval]] = [[] for _ in row]
    for j in range(LAST + 1):
        for k, probability in enumerate(row):
            kernel[k + j].append(probability.ratio(comb(k + j, k), 1))
        row = [a.minus(b) for a, b in pairwise(row)]
    for r in range(1, LAST + 1):
        weights = density.residual(r)
        yield tuple(
            Cell(
                r,
                k,
                weighted(
                    ((w, kernel[m][m - k]) for m, w in weights.items() if m >= k),
                    weights.total(),
                ),
            )
            for k in range(r + 1)
        )


def after_finite(primes: Sequence[int]) -> list[list[other.Bounds]]:
    """Transition for 11 <= p <= 65536 from m survivors to exactly j."""
    low, high = other.initial(primes)
    result = []
    for m in range(LAST + 1):
        row = []
        for j in range(m + 1):
            # The recurrence computes all-hit probabilities. Forbid hits at
            # j named positions, and require them at the other m-j positions.
            a = b = 0
            for h in range(j + 1):
                i = m - j + h
                coefficient = (-1) ** h * comb(j, h)
                a += coefficient * (high[i] if h % 2 else low[i])
                b += coefficient * (low[i] if h % 2 else high[i])
            ways = comb(m, j)
            row.append(other.Bounds(ways * max(0, a), ways * b))
        result.append(row)
    return result


def after_tail(primes: Sequence[int]) -> list[list[other.Bounds]]:
    """Disjoint assignments of distinct primes to sites in the infinite tail."""
    unit = other.UNIT
    hit = other.tail_one(primes)
    upper = other.up(unit * hit.upper, unit - hit.upper)
    largest = other.up(unit, (other.LIMIT + 1) ** 2)
    result = []
    for j in range(LAST + 1):
        a = b = unit
        row = []
        for h in range(j + 1):
            # h specified sites hit. The lower bound forbids every other
            # prime from hitting any of the j sites, ensuring disjointness.
            ways = comb(j, h)
            row.append(other.Bounds(ways * a * (unit - j * upper) // unit, ways * b))
            a = a * max(0, hit.lower - h * largest) // unit
            b = other.up(b * upper, unit)
        result.append(row[::-1])
    return result


def transition(
    source: Sequence[other.Bounds], kernel: Sequence[Sequence[other.Bounds]]
) -> list[other.Bounds]:
    out = []
    for k in range(len(source)):
        a = b = 0
        for m in range(k, len(source)):
            a += source[m].lower * kernel[m][k].lower
            b += source[m].upper * kernel[m][k].upper
        out.append(other.Bounds(a // other.UNIT, other.up(b, other.UNIT)))
    return out


def audit() -> Iterator[list[other.Bounds]]:
    primes = other.sieve()
    finite = after_finite(primes)
    tail = after_tail(primes)
    for r, counts in enumerate(other.mixtures()[1:], 1):
        source = [
            other.Bounds(
                n * other.UNIT // other.MODULUS, other.up(n * other.UNIT, other.MODULUS)
            )
            for n in counts[: r + 1]
        ]
        yield transition(transition(source, finite), tail)


def moments(
    row: Sequence[Cell],
    fluctuation: tuple[int, int, int],
    mean: tuple[int, int],
    second: tuple[int, int],
) -> None:
    r, a, b = fluctuation
    if len(row) != r + 1:
        raise ConsistencyError(r)
    for j, (lo, hi) in enumerate(
        (
            (MOMENT_SCALE, MOMENT_SCALE),
            (r * mean[0], r * mean[1]),
            (a + r * r * second[0], b + r * r * second[1]),
        )
    ):
        observed = weighted((c.successes**j, c.probability) for c in row)
        if (j == 0 and not observed.lo <= SCALE <= observed.hi) or (
            j > 0
            and not lo * SCALE
            <= observed.lo * MOMENT_SCALE
            <= observed.hi * MOMENT_SCALE
            <= hi * SCALE
        ):
            raise ConsistencyError((r, j))


def verified() -> Iterator[Cell]:
    check()
    with (VARIANCE / "moments.csv").open(newline="") as f:
        records = csv.reader(f)
        next(records)
        totals = {key: (int(a), int(b)) for key, a, b in records}
    with (
        (HERE / "intervals.csv").open(newline="") as f,
        (VARIANCE / "fluctuations.csv").open(newline="") as g,
    ):
        zeros = csv.reader(f)
        variances = csv.reader(g)
        next(zeros)
        next(variances)
        for row, bounds, zero, fluct in zip(
            primary(), audit(), zeros, variances, strict=True
        ):
            r, lo, hi, *_ = map(int, zero)
            if row[0] != Cell(r, 0, Interval(lo, hi)):
                raise ConsistencyError((r, 0))
            n, a, b = map(int, fluct)
            moments(row, (n, a, b), totals["mean"], totals["EZ2"])
            for k, (cell, wide) in enumerate(zip(row, bounds, strict=True)):
                p = cell.probability
                if (
                    cell.length != r
                    or cell.successes != k
                    or not wide.encloses(p.lo, p.hi, SCALE)
                    or not wide.relative_guarantee(3)
                ):
                    raise ConsistencyError((r, k, wide))
                yield cell


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("r", "k", "probability", "lower", "places"))
    writer.writerows(cell.fields() for cell in verified())
