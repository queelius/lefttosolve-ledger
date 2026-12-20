"""Reconstruct a proposed witness using exact arithmetic independently of the filter."""

import csv
import sys
from dataclasses import dataclass
from math import isqrt
from pathlib import Path


@dataclass(frozen=True, order=True)
class Witness:
    value: int
    primes: tuple[int, ...]
    rank: int

    @property
    def covers_zero(self) -> bool:
        return self.value % 4 == 1


def reconstruct(rank: int, score: int, factors: tuple[int, ...]) -> Witness:
    n, period = 1, 2
    for k, p in enumerate(factors, 1):
        if p < 3 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            raise ValueError((k, p))
        q = p * p
        if period % q:
            n += period * (((2**k - n) * pow(period, -1, q)) % q)
            period *= q
        if (n - 2**k) % q:
            raise ValueError((n, k, p))
    if (
        not n % 2
        or n <= 2 ** len(factors)
        or not 0 <= score - (n << 64) // period <= len(factors)
    ):
        raise ValueError((n, score, period))
    return Witness(n, factors, rank)


def read(path: Path) -> list[Witness]:
    out = []
    with path.open(newline="") as fh:
        for row in csv.reader(fh):
            rank, score, *ps = map(int, row)
            if score == 2**64 - 1 and not any(ps):
                continue
            out.append(reconstruct(rank, score, tuple(ps)))
    return out


if __name__ == "__main__":
    rows = sorted(w for name in sys.argv[1:] for w in read(Path(name)))
    print("Verified", len(rows), "candidate certificates.")
    for candidate in rows[:3]:
        print(candidate)
    print("Best with 4 dividing n-1:", next((w for w in rows if w.covers_zero), None))
