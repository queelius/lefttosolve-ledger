"""Small cutoffs and the overlap with the prime-band proof in crossing.md."""

from __future__ import annotations

from fractions import Fraction
from math import isqrt


def representable(target: Fraction, start: int, length: int) -> bool:
    """Exact search with a decreasing bound from the largest remaining sum."""
    if length == 1:
        return target.numerator == 1 and target.denominator >= start
    bound = sum((Fraction(1, n) for n in range(start, start + length)), Fraction(0))
    while bound >= target:
        unit = Fraction(1, start)
        if unit < target and representable(target - unit, start + 1, length - 1):
            return True
        bound += Fraction(1, start + length) - unit
        start += 1
    return False


def prime_flags(maximum: int) -> bytearray:
    flags = bytearray([1]) * (maximum + 1)
    flags[0:2] = b"\0\0"
    for p in range(2, isqrt(maximum) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((maximum - p * p) // p + 1)
    return flags


def loss_allows(n: int, m: int, total: Fraction, flags: bytearray) -> bool:
    maximum = 1 // (1 - total + Fraction(1, m))
    primes = [p for p in range(m // 2 + 1, m + 1) if flags[p]]
    count, product = 0, 1
    for p in primes:
        product *= p
        if product > maximum:
            break
        count += 1
    cap = max(1, count)
    lower = Fraction(0)
    for p in primes:
        assert n <= p
        cost = Fraction(m, p) - 1
        if 2 * p <= maximum:
            cost = min(cost, (1 - Fraction(m, 2 * p)) / cap)
        lower += cost
    return lower <= m * (total - 1)


def main() -> None:
    end = 10**6
    flags = prime_flags(end)
    kept = []
    equality = []
    for n in range(2, 108):
        m = n - 1
        total = Fraction(0)
        while total < 1:
            m += 1
            total += Fraction(1, m)
        assert total > 1
        if loss_allows(n, m, total, flags):
            kept.append(n)
            if representable(Fraction(1), n, m - n + 1):
                equality.append(n)
    if equality != [2, 3]:
        raise ArithmeticError(equality)
    print("searched exactly after the prime bound", kept)
    print("attained", equality)
    # Number of primes in [3m/5,17m/20], inclusive.
    prefix = [0]
    for bit in flags[1:]:
        prefix.append(prefix[-1] + bit)
    minimum = min(
        (prefix[(17 * m) // 20] - prefix[(3 * m - 1) // 5], m) for m in range(280, end)
    )
    if minimum[0] < 12:
        raise ArithmeticError(minimum)
    print("least count and first endpoint", minimum)


if __name__ == "__main__":
    main()
