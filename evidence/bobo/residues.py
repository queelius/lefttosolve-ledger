"""Exceptional Bobo numbers in progressions, without expanding an entire column.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6).
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from bobo import exception, multiplicities


@dataclass(frozen=True)
class Coefficients:
    density: Fraction
    linear: Fraction


@dataclass(frozen=True)
class Period:
    columns: tuple[int, ...]

    @staticmethod
    def make(m: int) -> Period:
        if m < 1:
            raise ValueError(m)
        prev = q = 1
        cycle = []
        for k in range(2 * m):
            if k % 2 == 0:
                cycle.append(q)
            prev, q = q, ((4 * k + 6) * q + prev) % (2 * m)
        if (q, prev) != (1, 1):
            raise ArithmeticError(m)
        return Period(tuple(cycle))

    def residue(self, j: int, i: int) -> int:
        m = len(self.columns)
        return ((2 * i + 1) * self.columns[j % m] + 1) // 2 % m

    def coefficient(self, r: int) -> Coefficients:
        m = len(self.columns)
        weights = [sum(self.residue(j, i) == r for j in range(m)) for i in range(m)]
        main = sum(a for q in self.columns if (2 * r - 1) % (a := gcd(q, m)) == 0)
        if sum(weights) != main:
            raise ArithmeticError(r)
        sign = sum((m - 1 - 2 * i) * count for i, count in enumerate(weights))
        return Coefficients(Fraction(main, m * m), Fraction(sign, 2 * m * m))

    def through(self, column: int, within: int) -> tuple[int, ...]:
        """Count up to the chosen start. BBands certifies this rational floor."""
        if not 1 <= column <= 8_499_999:
            raise ValueError(column)
        sizes = multiplicities(column)
        if not 1 <= within <= sizes.last:
            raise ValueError(within)
        m = len(self.columns)
        tally = [0] * m
        numerator, denominator = 19586686559, 10**11
        for i in range(sizes.last):
            y = (2 * i + 1) ** 2 * denominator
            first = max(1, (y - 6 * numerator) // (8 * numerator) + 1)
            if first > column:
                raise ArithmeticError(i)
            cycles, extra = divmod(column - first, m)
            for j in range(m):
                tally[self.residue(first + j, i)] += cycles + (j < extra)
            if i < within:
                tally[self.residue(column, i)] += 1
        if sum(tally) != sizes.earlier + within:
            raise ArithmeticError((column, within))
        return tuple(tally)


def four_mod_seven(column: int, within: int) -> int:
    """Independent count by blocks where each column contains the same number."""

    # Use the strict upper rational enclosure of c from BBands.
    def first(i: int) -> int:
        top = 19586686563
        return max(1, ((2 * i + 1) ** 2 * 10**11 - 6 * top) // (8 * top) + 1)

    # Only Q_(2j) with j = 4, 5 mod 7 vanish modulo seven.
    def zeros(stop: int) -> int:
        cycles, rest = divmod(stop, 7)
        return cycles * 2 + int(rest >= 5) + int(rest >= 6)

    count = 0
    length = 1
    start = 1
    while start < column:
        stop = min(first(length), column)
        every = zeros(stop) - zeros(start)
        count += every * length + (stop - start - every) * ((length + 3) // 7)
        length += 1
        start = stop
    count += within if column % 7 in (4, 5) else (within + 3) // 7
    return count


def check() -> None:
    starts = [exception(i) for i in range(1, 101)]
    # The 101st has multiplier 3 at Q_76. The hundredth is first in that column.
    for m in (1, 2, 3, 4, 7, 8, 9, 14, 29, 45):
        observed = Counter(n % m for n in starts)
        assert Period.make(m).through(38, 1) == tuple(observed[r] for r in range(m))
    for exponent in range(2, 13):
        m = 2**exponent
        lifts = Counter({x: 2 for x in range(2 * m) if x % 8 in (1, 7)})
        assert Counter(Period.make(m).columns) == lifts
    assert Period.make(7).coefficient(4) == Coefficients(Fraction(19, 49), Fraction())
    assert Period.make(3).coefficient(0) == Coefficients(Fraction(1, 3), Fraction(1, 9))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    for modulus in (3, 4, 7, 8, 11, 21):
        period = Period.make(modulus)
        print("modulus", modulus)
        counts = period.through(8312478, 509)
        if modulus == 7:
            assert counts[4] == four_mod_seven(8312478, 509)
        print("first 10000000000", *counts)
        values = [period.coefficient(r) for r in range(modulus)]
        print("densities", *(v.density for v in values))
        print("linear terms", *(v.linear for v in values))
