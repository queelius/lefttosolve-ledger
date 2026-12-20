"""Exact counts for 0 < c+2 e n^2 E(n,l) <= 1. Python 3.10+, standard library."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
from typing import Iterator


@dataclass(frozen=True)
class Column:
    j: int
    denominator: int


def size(j: int) -> int:
    return (1+isqrt(8*j+1))//2


def columns() -> Iterator[Column]:
    """Yield the even selected columns, two recurrence steps per iteration."""
    q0, q1, j = 1, 1, 0
    while True:
        yield Column(j, q1)
        q0, q1 = q1, (8*j+6)*q1+q0
        q0, q1 = q1, (8*j+10)*q1+q0
        j += 1


@dataclass(frozen=True)
class Count:
    last: Column
    full: int
    partial: int

    def total(self) -> int:
        return self.full+self.partial


def count(nmax: int) -> Count:
    if nmax < 2:
        raise ValueError(nmax)
    v = 2*nmax-1
    it = columns()
    last = next(it)
    for c in it:
        if c.denominator > v:
            break
        last = c
    j = last.j
    if j == 0:
        return Count(last, 0, 0)
    m = size(j-1)
    full = j*m - (m-1)*m*(m+1)//6 - 1
    partial = min(size(j), (v//last.denominator+1)//2)
    return Count(last, full, partial)


def check_prefix() -> None:
    """All 1,921 pairs in the small rectangle, using rational interval arithmetic."""
    low, high = Q(2718, 1000), Q(2719, 1000)
    cmin, cmax = (low-1/low)/12, (high-1/high)/12
    first: list[int] = []
    for n in range(2, 36):
        error = Q(-1)
        crossing = None
        for l in range(n, 4*n+1):
            error += Q(1, l)
            scale = 2*n*n*error
            lo, hi = sorted((scale*low, scale*high))
            if lo+cmin > Q(17, 10):
                if crossing is None:
                    crossing = l
            elif hi+cmax >= -Q(18, 100) or crossing is not None:
                raise ArithmeticError((n, l))
        if crossing is None:
            raise ArithmeticError(n)
        first.append(crossing)
    print("First upper endpoints for 2 through 35:", *first)


def check_counts() -> None:
    # Independently use all digits of the ordinary continued fraction.
    older, current = 1, 0
    inputs: list[int] = []
    for i in range(1, 6*80+3):
        digit = 2 if i == 1 else 2*(i//3) if i%3 == 0 else 1
        older, current = current, digit*current+older
        if i%6 != 2 or i == 2:
            continue
        j = (i-2)//6
        inputs.extend((d*current+1)//2 for d in range(1, isqrt(8*j+6)+1, 2))
    for rank, n in enumerate(inputs, 1):
        if count(n-1).total() != rank-1 or count(n).total() != rank:
            raise ArithmeticError((n, rank))
    print("Both sides of", len(inputs), "successive jumps verified")


if __name__ == "__main__":
    check_prefix()
    check_counts()
    print("log10(N), J, M_full, M_partial, total")
    for power in (2, 3, 6, 12, 50, 100, 1000, 10000, 100000):
        result = count(10**power)
        print(power, result.last.j, result.full, result.partial, result.total())
