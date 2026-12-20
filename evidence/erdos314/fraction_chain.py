"""Certified simple continued fraction of sinh(1)/6 by binary splitting.

Requires python-flint 0.9.0. The arithmetic is entirely integral.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
"""

from collections.abc import Sequence
from dataclasses import dataclass
from hashlib import sha256

from flint import fmpz as Z


def series(start: int, stop: int) -> tuple[Z, Z]:
    """On [0,k) returns (D * sum_{i<k} 1/(2i+1)!, D=(2k-1)!)."""
    if stop - start <= 24:
        total, product = 0, 1
        for i in range(start, stop):
            factor = (2 * i) * (2 * i + 1) if i else 1
            total = total * factor + 1
            product *= factor
        return Z(total), Z(product)
    mid = (start + stop) // 2
    a, b = series(start, mid)
    c, d = series(mid, stop)
    return a * d + c, b * d


@dataclass(frozen=True)
class Matrix:
    p: Z
    r: Z
    q: Z
    s: Z

    def __matmul__(self, other: "Matrix") -> "Matrix":
        return Matrix(
            self.p * other.p + self.r * other.q,
            self.p * other.r + self.r * other.s,
            self.q * other.p + self.s * other.q,
            self.q * other.r + self.s * other.s,
        )

    def pullback(self, a: Z, b: Z) -> tuple[Z, Z]:
        x, y = self.s * a - self.r * b, self.p * b - self.q * a
        if y < 0:
            x, y = -x, -y
        if not x > y > 0:
            raise ArithmeticError("not in the open continued-fraction cylinder")
        return x, y


def prefix(a: Z, b: Z, target: int, digits: list[int]) -> Matrix:
    """Propose a prefix with denominator at least 2**target."""
    shift = max(0, b.bit_length() - 2 * target - 192)
    a, b = a >> shift, b >> shift
    if target < 512:
        u, v = int(a), int(b)
        p, r, q, s = 1, 0, 0, 1
        while q.bit_length() <= target:
            k, rem = divmod(u, v)
            u, v = v, rem
            digits.append(k)
            p, r, q, s = p * k + r, p, q * k + s, q
        return Matrix(Z(p), Z(r), Z(q), Z(s))
    left = prefix(a, b, target // 2, digits)
    remain = target - left.q.bit_length() + 1
    if remain <= 0:
        return left
    x, y = left.pullback(a, b)
    return left @ prefix(x, y, remain, digits)


def product(ds: Sequence[int], lo: int, hi: int) -> Matrix:
    """Recheck the digit stream from the right in independent blocks."""
    if hi - lo <= 96:
        p, r, q, s = 1, 0, 0, 1
        for pos in range(hi - 1, lo - 1, -1):
            k = ds[pos]
            p, r, q, s = k * p + q, k * r + s, p, r
        return Matrix(Z(p), Z(r), Z(q), Z(s))
    mid = (lo + hi) // 2
    return product(ds, lo, mid) @ product(ds, mid, hi)


@dataclass(frozen=True)
class Chain:
    digits: list[int]
    depth: int

    def digest(self) -> str:
        h = sha256()
        for k in self.digits:
            h.update(f"{k}\n".encode("ascii"))
        return h.hexdigest()


def certified(depth: int) -> Chain:
    """Check a prefix for all convergents with denominator <=10**(depth+2)."""
    if not 20 <= depth <= 10**9:
        raise ValueError(depth)
    bound = Z(10) ** (depth + 2)
    target = bound.bit_length() + 256
    scale = max(1, target.bit_length() - target.bit_length().bit_length() - 2)
    terms = (target + 512) // scale + 1
    num, den = series(0, terms)
    if den.bit_length() < 2 * target + 192:
        raise ArithmeticError("insufficient factorial length")
    den *= 6
    digits: list[int] = []
    prefix(num, den, target, digits)
    if digits[0] != 0 or any(k < 1 for k in digits[1:]):
        raise ArithmeticError("invalid partial quotient")
    # No approximation from prefix() is trusted. Check both exact endpoints.
    matrix = product(digits, 0, len(digits))
    matrix.pullback(num, den)
    matrix.pullback(num + 1, den)
    spare = 32
    guard = product(digits, 0, len(digits) - spare)
    if not guard.q > bound:
        raise ArithmeticError("insufficient prefix")
    return Chain(digits, len(digits) - spare - 1)
