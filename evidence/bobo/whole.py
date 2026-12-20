"""Full decimal check by a factorial sum, using python-flint 0.9.0."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256

from flint import fmpz as Z

from leading import Digits, ends


@dataclass(frozen=True)
class Sum:
    p: Z
    q: Z
    t: Z

    def join(self, other: Sum) -> Sum:
        return Sum(
            self.p * other.p, self.q * other.q, self.t * other.q + self.p * other.t
        )


def factorial_sum(m: int, start: int, stop: int) -> Sum:
    """Product and sum of prefix products of -(m+h)(m-h+1)/h."""
    if stop - start <= 48:
        p = q = 1
        t = 0
        for h in range(start, stop):
            p *= (h + m) * (h - m - 1)
            q *= h
            t = t * h + p
        return Sum(Z(p), Z(q), Z(t))
    mid = (start + stop) // 2
    left = factorial_sum(m, start, mid)
    right = factorial_sum(m, mid, stop)
    return left.join(right)


def denominator(k: int) -> Z:
    m = k + 1
    block = factorial_sum(m, 1, m + 1)
    v, r = divmod(block.t, block.q)
    if r:
        raise ArithmeticError(k)
    return (-1) ** m * (1 + v)


def calculate(k: int, g: int) -> None:
    print("factorial sum", k, g, flush=True)
    q = denominator(k)
    print("denominator bits", q.bit_length(), flush=True)
    if q % 2 != 1:
        raise ArithmeticError(k)
    term = (q * g + 1) // 2
    digits = str(term)
    print("decimal length", len(digits), flush=True)
    check = Digits(len(digits), int(digits[:100]), int(digits[-100:]))
    if check != ends(k, g):
        raise ArithmeticError(check)
    print("matched both ends", check)
    print("decimal SHA256", sha256(digits.encode("ascii")).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for k, q in enumerate((1, 7, 71, 1001, 18089)):
        if denominator(k) != q:
            raise ArithmeticError(k)
    calculate(35816, 61)
    if args.full:
        calculate(16_624_956, 1017)
