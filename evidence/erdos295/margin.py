"""Enclose the large-prime calculation with rational operations only.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6).
See sieve.md for the derivation. Requires Python 3.10 or newer.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import NamedTuple


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError((self.lo, self.hi))

    @classmethod
    def exact(cls, x: Q) -> "Interval":
        return cls(x, x)

    def __add__(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def scale(self, k: Q) -> "Interval":
        a, b = self.lo * k, self.hi * k
        return Interval(min(a, b), max(a, b))

    def digits(self, places: int = 12) -> str:
        # Round outward. All reported quantities are positive.
        factor = 10**places
        a, b = (self.lo * factor) // 1, -((-self.hi * factor) // 1)
        assert 0 <= a <= b
        return (
            f"[{a // factor}.{a % factor:0{places}d}, "
            f"{b // factor}.{b % factor:0{places}d}]"
        )


def log_bounds(x: Q) -> Interval:
    """Log via atanh and a geometric majorant for its omitted terms."""
    if x <= 0:
        raise ValueError(x)
    if x < 1:
        return log_bounds(1 / x).scale(Q(-1))
    r = (x - 1) / (x + 1)
    total, term, n = Q(0), r, 1
    while True:
        total += 2 * term / n
        term *= r * r
        n += 2
        error = 2 * term / (n * (1 - r * r))
        if error < Q(1, 10**22):
            return Interval(total, total + error)


def primitive(x: Q) -> Interval:
    return (log_bounds(x) - Interval.exact(Q(1))).scale(x)


class Budget(NamedTuple):
    raw: Interval
    semiprimes: Interval
    charged: Interval


def log_budget(t: Q, beta: Q, divisor: Q = Q(131, 416)) -> Budget:
    """Limit with an arbitrarily small fixed retreat from the open endpoints."""
    D = divisor
    b0 = 4 * t - 1
    c = (t - D) / (1 - D)
    u0, u1 = (8 * t - 2) / 3, (7 * t - 1) / 4
    v = b0 - c
    assert Q(1, 3) < t < Q(1, 2) < 1 - t < beta < b0
    assert t < u0 < u1 < v < beta
    assert u0 < 9 * t / 8  # the factor of smaller size can be at least X^(u/3)
    assert 3 * (u0 - t) > (b0 - u0) / 2  # both primes survive the Selberg weights
    assert b0 - u0 == u0 / 2 and b0 - u1 == 3 * (u1 - t)
    assert c + (1 - c) * D == t and 2 * beta - 1 < t
    assert beta - t < 1 - beta  # the reciprocal phase error
    raw = Interval.exact(u0 - 2 * (v - u0) + (beta * beta - v * v) / c)
    raw += log_bounds((b0 - u0) / (b0 - v)).scale(2 * b0)

    def antiderivative(u: Q) -> Interval:
        return (
            primitive(b0 - u).scale(Q(-1))
            - primitive(3 * t - 2 * u).scale(Q(1, 2))
            - primitive(3 * u - 3 * t).scale(Q(1, 3))
            - primitive(2 * u - b0).scale(Q(1, 2))
        )

    semi = antiderivative(u1) - antiderivative(u0)
    return Budget(raw, semi, raw - semi)


if __name__ == "__main__":
    for theta in [Q(3, 7), Q(4283, 10000)]:
        cutoff = 1 - theta + Q(1, 10**6)
        witness = log_budget(theta, cutoff)
        assert witness.raw.lo > 1
        assert witness.charged.hi < Q(99994, 100000)
        print("theta", theta, "beta", cutoff)
        for quantity, interval in witness._asdict().items():
            print(quantity, interval.digits())
