"""Check two shrinking harmonic windows up to 10^(10^depth).

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
Requires python-flint 0.9.0. See near.md for all analytic reductions.
"""

from __future__ import annotations

import argparse
from array import array
from collections.abc import Iterator
from dataclasses import dataclass
from math import isqrt

from flint import arb, ctx

from fraction_chain import Chain, certified, product, series

FIRST_K = 64
FIRST_CF = 120
SCALE = 10**14


@dataclass(frozen=True, order=True)
class Point:
    n: int
    m: int


def small_parameters(chain: Chain) -> set[tuple[int, int]]:
    """Possible (column scale X, odd multiplier), first 120 convergent cells."""
    lower, den = series(0, 300)
    lower, den = int(lower), int(den) * 6
    answers: set[tuple[int, int]] = set()
    p, r, q, s = 1, 0, 0, 1
    for i in range(FIRST_CF):
        digit = chain.digits[i]
        p, r, q, s = digit * p + r, p, digit * q + s, q
        first = chain.digits[i + 1]
        for b in range(-8, 9):
            if b == 0:
                options = range(1, isqrt(7 * (first + 2)) + 1)
            elif b == 1:
                options = (*range(-22, 23), *range(first - 14, first + 1))
            else:
                options = range(-22, 23)
            for a in options:
                X = a * q + b * s
                if not q <= X < first * q + s or X < 4 * FIRST_K + 6 or X % 8 != 6:
                    continue
                y = a * p + b * r
                if y <= 0 or y % 8 != 1 or isqrt(y) ** 2 != y:
                    continue
                # Intersect [X*y-c*(X^2+2)] with [-7,7].
                if den * (X * y - 7) < (lower + 1) * (X * X + 2) and den * (
                    X * y + 7
                ) > lower * (X * X + 2):
                    answers.add((X, isqrt(y)))
    return answers


def inverse(digit: int, lo: int, hi: int) -> tuple[int, int]:
    """Outward enclosure for 1/(digit+z) in integer units 1/SCALE."""
    return (
        SCALE * SCALE // (digit * SCALE + hi),
        -((-SCALE * SCALE) // (digit * SCALE + lo)),
    )


def large_parameters(chain: Chain) -> Iterator[tuple[int, int, int]]:
    """All possible (index, multiplier, partial quotient) at i>=FIRST_CF."""
    num, den = series(0, 40)
    low = int((num * SCALE) // (3 * den))
    high = int(((num + 1) * SCALE) // (3 * den)) + 1
    ds = chain.digits
    # tail[i] = interval for [0; a_(i+2), a_(i+3), ...].
    tails = array("Q", [0]) * (2 * len(ds))
    lo, hi = 0, SCALE
    for k in range(len(ds) - 1, FIRST_CF + 1, -1):
        lo, hi = inverse(ds[k], lo, hi)
        tails[2 * k - 4] = lo
        tails[2 * k - 3] = hi
    bottom, top = 0, 0
    p, r, q, s = 0, 1, 1, 0  # index zero
    for i in range(1, chain.depth):
        digit = ds[i]
        p, r, q, s = (digit * p + r) % 8, p, (digit * q + s) % 8, q
        bottom, top = inverse(digit, bottom, top)
        if i < FIRST_CF or i % 2 == 0 or q % 4 != 2 or p % 2 == 0:
            continue
        # log(X) >= .34*(i-1), X^2 >= 2^(i-1).
        err = 960000 * SCALE // ((34 * (i - 1) - 200) ** 2) + 2
        a = ds[i + 1]
        lower = (low - err) * (a * SCALE + bottom + tails[2 * i])
        upper = (high + err) * (a * SCALE + top + tails[2 * i + 1])
        d = isqrt(lower) // SCALE
        if (d * SCALE) ** 2 < lower:
            d += 1
        while (d * SCALE) ** 2 <= upper:
            if (d * p) % 8 == 1 and (d * q) % 8 == 6:
                yield i, d, a
            d += 1


def finite_points() -> Iterator[tuple[Point, arb]]:
    """Return a superset of hits together with interval bounds on n^2*|E|."""
    # The integral from n to 4n+1 and direct evaluation for n=2
    # exclude all m >= 4n. The tests below also check the upper endpoint.
    cutoff = 1000
    sums = [arb(0)]
    for i in range(1, 4 * cutoff):
        sums.append(sums[-1] + arb(1) / i)
    for n in range(2, cutoff):
        bound = max_radius(n)

        def error(m: int, n: int = n) -> arb:
            return (sums[m] - sums[n - 1] - 1) * (n * n)

        left, right = n - 1, 4 * n
        if not error(right) > bound:
            raise ArithmeticError(n)
        while right - left > 1:
            mid = (left + right) // 2
            if error(mid) < -bound:
                left = mid
            else:
                right = mid
        while right <= 4 * n and not error(right) > bound:
            yield Point(n, right), abs(error(right))
            right += 1
    p, r, q, s = 3, 1, 1, 1
    for k in range(FIRST_K):
        if k >= 2 and k % 2 == 0:
            for i in range((isqrt(4 * k + 1) + 1) // 2):
                g = 2 * i + 1
                n, m = (g * q + 1) // 2, (g * p - 1) // 2
                if n >= cutoff:
                    # psi(m+1)-psi(n) equals the harmonic block.
                    yield (
                        Point(n, m),
                        abs(arb(m + 1).digamma() - arb(n).digamma() - 1) * (n * n),
                    )
        p, r, q, s = (4 * k + 6) * p + r, p, (4 * k + 6) * q + s, q


def max_radius(n: int) -> arb:
    return 1 / arb(n).log() ** 2 + 1 / arb(n).sqrt()


def contains(error: arb, radius: arb) -> bool:
    if error <= radius:
        return True
    if error > radius:
        return False
    raise ArithmeticError("inconclusive ball comparison")


def run(depth: int) -> None:
    ctx.prec = 1536
    chain = certified(depth)
    print(
        "decimal depth",
        depth,
        "partial quotients",
        len(chain.digits),
        "largest",
        max(chain.digits),
        "guard index",
        chain.depth,
        flush=True,
    )
    print("digits SHA-256", chain.digest(), flush=True)
    early = small_parameters(chain)
    if early:
        raise ArithmeticError(early)
    for i, d, a in large_parameters(chain):
        col = product(chain.digits, 0, i + 1)
        y = d * col.p
        if y.is_square():
            raise ArithmeticError((i, d, a))
        print("excluded nonsquare", i, d, a, y.bit_length(), "bits, mod 3", y % 3)
    print("no large-column candidates")
    logs, roots = [], []
    total = 0
    for point, err in finite_points():
        total += 1
        n = arb(point.n)
        if contains(err, 1 / n.log() ** 2):
            logs.append(point)
        if contains(err, 1 / n.sqrt()):
            roots.append(point)
    print("finite comparisons", total)
    for label, points in [("log^(-2)", logs), ("n^(-1/2)", roots)]:
        print(label, len(points))
        for z in points:
            print(z.n, z.m)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--depth", type=int, default=1000)
    run(ap.parse_args().depth)
