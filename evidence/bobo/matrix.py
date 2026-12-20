"""Recover the complete decimal hashes by products of recurrence matrices."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256

from flint import fmpz as Z

from bobo import multiplicities


@dataclass(frozen=True)
class Matrix:
    a: Z
    b: Z
    c: Z
    d: Z

    def __matmul__(self, r: Matrix) -> Matrix:
        return Matrix(
            self.a * r.a + self.b * r.c,
            self.a * r.b + self.b * r.d,
            self.c * r.a + self.d * r.c,
            self.c * r.b + self.d * r.d,
        )


def advance(start: int, stop: int) -> Matrix:
    if stop - start <= 72:
        a, b, c, d = 1, 0, 0, 1
        for i in range(start, stop):
            t = 4 * i + 6
            a, b, c, d = t * a + c, t * b + d, a, b
        return Matrix(Z(a), Z(b), Z(c), Z(d))
    mid = (start + stop) // 2
    return advance(mid, stop) @ advance(start, mid)


@dataclass(frozen=True)
class Target:
    rank: int
    k: int
    digest: str

    def verify(self) -> None:
        sizes = multiplicities(self.k // 2)
        within = self.rank - sizes.earlier
        if self.k % 2 or not 1 <= within <= sizes.last:
            raise ArithmeticError(sizes)
        g = 2 * within - 1
        print("index, column k, multiplier", self.rank, self.k, g, flush=True)
        top = advance(0, self.k)
        q = top.a + top.b
        if q % 2 != 1:
            raise ArithmeticError(self.k)
        digits = str((q * g + 1) // 2)
        digest = sha256(digits.encode("ascii")).hexdigest()
        if digest != self.digest:
            raise ArithmeticError(digest)
        print("verified", len(digits), digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    Target(
        10**6,
        35816,
        "c74f04d25550feb162607fe51baf27c4fa821125279321a9f37c1de59fb22ae9",
    ).verify()
    if args.full:
        Target(
            10**10,
            16_624_956,
            "f7998143d7bfd0560916e6e5b433a4e2258ac6c71c0854a94da47e2453e4a1cf",
        ).verify()
