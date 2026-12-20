"""Exact rank, outgoing gap counts and selection for Bobo numbers (A242679).

The exceptional count certifies all relevant threshold inequalities itself.
A too-close comparison raises ArithmeticError instead of rounding.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import isqrt


@dataclass(frozen=True)
class Counts:
    total: int
    exceptional: int
    four: int
    seven: int
    eleven: int


@dataclass(frozen=True)
class Column:
    j: int
    denominator: int


@dataclass(frozen=True)
class Multiplicities:
    earlier: int
    last: int

    def through(self, column: Column, n: int) -> int:
        return self.earlier + min(
            self.last, ((2 * n - 1) // column.denominator + 1) // 2
        )


def _sinh(terms: int) -> tuple[int, int]:
    """Strictly bracket c=sinh(1)/6 between A/D and (A+1)/D."""
    a, b = 1, 1
    for i in range(1, terms):
        factor = 2 * i * (2 * i + 1)
        a, b = a * factor + 1, b * factor
    return a, 6 * b


@lru_cache(maxsize=32)
def multiplicities(j: int) -> Multiplicities:
    """Transpose the sum over even k=2,4,...,2j into one over odd g."""
    if j < 1:
        return Multiplicities(0, 0)
    end = 8 * j + 6
    a, d = _sinh(max(16, end.bit_length()))
    earlier = last = 0
    for g in range(1, isqrt(end) + 1, 2):
        y = g * g * d
        begin = max(1, (y - 6 * a) // (8 * a) + 1)
        if begin <= j:
            x = 8 * begin + 6
            if 10 * (x * a - y) * x <= d:
                raise ArithmeticError((g, begin))
            earlier += j - begin
            last += 1
        if begin > 1:
            for x in (14, 8 * min(j, begin - 1) + 6):
                if (y - x * (a + 1)) * x <= d:
                    raise ArithmeticError((g, x))
    return Multiplicities(earlier, last)


@dataclass(frozen=True)
class Frame:
    """p/q is a convergent of d=(3-e)/2. Column has the last even index."""

    p: int
    q: int
    column: Column

    @staticmethod
    def covering(n: int) -> Frame:
        p, prev_p, q, prev_q = 0, 1, 1, 0
        k = 0
        last = Column(0, 1)
        while q <= 2 * n + 14:
            if k % 2 == 0 and q <= 2 * n - 1:
                last = Column(k // 2, q)
            a = 4 * k + 6 if k else 7
            p, prev_p, q, prev_q = a * p + prev_p, p, a * q + prev_q, q
            k += 1
        return Frame(p, q, last)

    def regular(self, n: int) -> int:
        """Parity recursion. One full division followed by small quotients."""
        m, q, p = 2 * n, self.q, self.p
        h, rem = divmod(m * p, q)
        twice = h
        sign = 1
        k = 0
        while h:
            a = 4 * k + 6 if k else 7
            jump = -(-rem // p)
            tail = m - a * h - jump
            twice += sign * ((h + tail) % 2)
            sign = -sign
            m, h, rem, q, p = h, tail, jump * p - rem, p, q - a * p
            k += 1
        if twice % 2:
            raise ArithmeticError(n)
        return twice // 2

    def exceptional(self, n: int) -> int:
        return multiplicities(self.column.j).through(self.column, n)

    def membership(self, n: int, residue: int) -> bool:
        if residue > self.q - self.p:
            return True
        cap = multiplicities(self.column.j).last
        if not cap or 2 * n - 1 < self.column.denominator:
            return False
        g, r = divmod(2 * n - 1, self.column.denominator)
        return r == 0 and g <= 2 * cap - 1

    def floor(self, n: int, shift: int = 0) -> int:
        """Floor of ne + shift*(7e-19)/2, including negative n."""
        return 3 * n + shift + (-(2 * n + 7 * shift) * self.p // self.q)


def count(n: int) -> Counts:
    """Count starts at most n, with outgoing gaps allowed to cross the cutoff."""
    if n < 1:
        return Counts(0, 0, 0, 0, 0)
    frame = Frame.covering(n + 4)
    regular = frame.regular(n)
    exc = frame.exceptional(n)
    split = frame.exceptional(n + 4)
    beta = sum(frame.floor(n + j) - frame.floor(j) for j in range(1, 8)) - 19 * n
    gamma = 11 * n + sum(
        frame.floor(j, 1) - frame.floor(n + j, 1) for j in range(-3, 1)
    )
    four = regular - gamma + split
    return Counts(regular + exc, exc, four, regular - beta + exc, beta - four)


def select(index: int) -> int:
    """One global rank query and a short local walk, starting at index one."""
    if index < 1:
        raise ValueError(index)
    frame = Frame.covering(11 * index)
    upper = frame.exceptional(11 * index)
    n = max(4 * index, (index - upper) * frame.q // frame.p)
    rank = frame.regular(n) + frame.exceptional(n)
    residue = (-2 * n * frame.p) % frame.q
    while rank < index:
        n += 1
        residue = (residue - 2 * frame.p) % frame.q
        rank += frame.membership(n, residue)
    while True:
        if frame.membership(n, residue):
            if rank == index:
                return n
            rank -= 1
        n -= 1
        residue = (residue + 2 * frame.p) % frame.q


def exception(index: int) -> int:
    """Select in A277603, using one-based indices."""
    if index < 1:
        raise ValueError(index)
    lo, hi = 0, 1
    while True:
        mult = multiplicities(hi)
        if mult.earlier + mult.last >= index:
            break
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (hi + lo) // 2
        mult = multiplicities(mid)
        if mult.earlier + mult.last < index:
            lo = mid
        else:
            hi = mid
    g = 2 * (index - multiplicities(hi).earlier) - 1
    q, prev = 1, 1
    for k in range(2 * hi):
        q, prev = (4 * k + 6) * q + prev, q
    return (g * q + 1) // 2
