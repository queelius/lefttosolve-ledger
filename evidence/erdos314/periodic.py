"""Prime-period transfer and two-order rank checks for the harmonic gap.

Python 3.11+. Run with python-flint 0.9.0. All tests are exact.
"""
from dataclasses import dataclass

from flint import fmpz, nmod_mat, nmod_poly

from allpowers import moments


@dataclass(frozen=True)
class Transfer:
    prime: int
    numerator: nmod_poly
    gap: nmod_poly
    discriminant: nmod_poly

    @classmethod
    def at(cls, p: int) -> "Transfer":
        if p < 3 or not fmpz(p).is_prime():
            raise ValueError(p)
        x = nmod_poly([0, 1], p)
        z = nmod_poly([0, 1], p)
        a, b, c, d = x, x**0, x**0, x*0
        for i in range(1, p):
            a, b, c, d = a*(x-4*i)+b, a, c*(x-4*i)+d, c
        if a+d != x**p-x or a*d-b*c != -x**0:
            raise ArithmeticError(("transfer", p))
        h = (p-1)//2
        num = nmod_poly([int(c[2*h-2*j]) for j in range(h+1)], p)
        if c.degree() != 2*h or any(c[2*j+1] for j in range(h)):
            raise ArithmeticError(("parity", p))
        gap = 1-z**h
        return cls(p, num, gap, gap**2 + 4*z**p)

    def verify(self, r: nmod_poly, accuracy: int) -> tuple[int, int]:
        err = r*r*self.discriminant-self.numerator**2
        if r[0] != 1 or err.truncate(accuracy):
            raise ArithmeticError(("series", self.prime))
        return ((self.numerator**2).gcd(self.discriminant).degree(),
                self.numerator.gcd(self.gap).degree())


def matrix(r: nmod_poly, p: int, M: int, L: int, s: int) -> nmod_mat:
    # Coefficient map in the order A, B, G, D. The second component
    # is the w derivative, before evaluation at z = 1/x^2.
    rr = r*r
    rows: list[list[int]] = []
    for power, size in enumerate([L+M, L]):
        for j in range(size):
            one = [int(i == j) for i in range(s)]
            zero = [0]*s
            b = [int(r[j-i]) if i <= j else 0 for i in range(s)]
            g = [int(rr[j-i]) if i <= j else 0 for i in range(s)]
            if power:
                rows.append(zero + [2*v for v in b] + [4*v for v in g] + one)
            else:
                rows.append(one + b + g + zero)
    return nmod_mat(rows, p)


def main() -> None:
    primes = [p for p in range(3, 230, 2) if fmpz(p).is_prime()]
    real = moments(3*max(primes))
    degrees: list[tuple[int, int]] = []
    ranks = 0
    for p in primes:
        r = nmod_poly([int(real[j] % p) for j in range(3*p+1)], p)
        transfer = Transfer.at(p)
        g, a = transfer.verify(r, 3*p+1)
        degrees.append((g, a))
        if p < 43:
            continue
        M = (100*p+85)//86
        L = 96*M//100
        for s in [92*M//100, 94*M//100]:
            if not (p+g < s and M+L-s+g-p < (p-1)//2-a
                    and p < s < L < M < 2*p < M+L):
                continue
            mat = matrix(r, p, M, L, s)
            if mat.rank() != M+2*L:
                raise ArithmeticError((p, M, L, s))
            ranks += 1
    print(len(primes), "prime periods verified through", primes[-1])
    print("maximum gcd degrees:", *map(max, zip(*degrees)))
    print(ranks, "full row ranks")
    if ranks < 30:
        raise ArithmeticError("too few eligible matrices")


if __name__ == "__main__":
    main()
