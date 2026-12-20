"""Exact short-range checks for Cantrell's formula and eight near integers."""

from __future__ import annotations

from fractions import Fraction
from math import factorial


def bounds(n: int) -> tuple[Fraction, Fraction]:
    e = sum((Fraction(1, factorial(i)) for i in range(25)), Fraction())
    v = 2 * n - 1

    def f(x: Fraction) -> Fraction:
        return (v * x - 1) / 2 + (x - 1 / x) / (12 * v)

    return f(e), f(e + Fraction(1, factorial(24)))


def check() -> None:
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert bounds(1)[0] // 1 == bounds(1)[1] // 1 == 1
    found: list[tuple[int, int]] = []
    # Include the two later starts in the square-root list.
    for n in [*range(2, 36), 36, 107]:
        lo, hi = bounds(n)
        assert lo // 1 == hi // 1
        top = lo // 1
        value = sum((Fraction(1, j) for j in range(n, top + 1)), Fraction())
        assert value < 1 < value + Fraction(1, top + 1)
        for m in range(top - 1, top + 3):
            assert m < lo or m > hi
            lower, upper = sorted((n**3 * (lo - m) ** 2, n**3 * (hi - m) ** 2))
            assert lower > Fraction(25, 4) or upper < Fraction(25, 4)
            if upper < Fraction(25, 4):
                found.append((n, m))
                left = 1
                right = 3
                if (n, m) == (4, 9):
                    left, right = Fraction(3357, 10000), Fraction(3358, 10000)
                elif (n, m) == (36, 96):
                    left, right = Fraction(3809, 10000), Fraction(3810, 10000)
                assert left**2 < lower < upper < right**2
                print(
                    n, m, "below" if hi < m else "above", f"{float(lower) ** 0.5:.10f}"
                )
    assert found == [
        (2, 3),
        (2, 4),
        (3, 6),
        (4, 9),
        (8, 20),
        (11, 28),
        (36, 96),
        (107, 289),
    ]


if __name__ == "__main__":
    check()
