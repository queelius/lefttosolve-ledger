"""Exact comparisons for the fixed-window harmonic count."""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, isqrt


@dataclass(frozen=True)
class Threshold:
    bound: Fraction
    sign: int

    def offset(self) -> int:
        return 6 if self.sign == 1 else 10

    def cutoff(self, j: int) -> int:
        return isqrt(int(self.bound*(8*j+self.offset())))

    def by_columns(self, jmax: int) -> int:
        return sum((self.cutoff(j)+1)//2 for j in range(jmax))

    def by_rounding(self, jmax: int) -> int:
        m = (self.cutoff(jmax)+1)//2
        a, u = self.offset(), self.bound
        smooth = (jmax+Fraction(a, 8))*m - Fraction(m*(4*m*m-1), 24)/u
        drops = Fraction()
        initial = 0
        for d in range(1, 2*m, 2):
            x = d*d/(8*u)-Fraction(a, 8)
            drops += ceil(x)-x
            initial += min(ceil(x), 0)
        n = smooth-drops+initial
        if n.denominator != 1:
            raise ArithmeticError(n)
        return int(n)


def coefficients() -> None:
    # Count contributions by explicit signed coefficients, including
    # equality to an endpoint from either side of its 1/X correction.
    for h in range(-150, 151):
        if h == 0:
            continue
        above, below = 0, 0
        for a in range(1, abs(h)+1):
            for sign in (1, -1):
                b = -sign*h//a
                if -sign*a*b != h or (a+b)%2 == 0:
                    continue
                if sign*(a*a-b*b) > 0:
                    above += 1
                else:
                    below += 1
        odd = sum(h%d == 0 for d in range(1, abs(h)+1, 2))
        expected = 2*odd if h%2 == 0 else 0
        if above != expected or below != expected:
            raise ArithmeticError((h, above, below))


def rational_ties() -> None:
    # U=1/2, X=8j+10. All odd d>=3 give d²=X/2 on that row.
    # The first correction puts these values strictly on the inner side.
    u = Threshold(Fraction(1, 2), -1)
    for d in range(3, 302, 2):
        j = (2*d*d-10)//8
        x = 8*j+10
        if u.cutoff(j) != d or not Fraction(d*d*x, x*x+2) < u.bound:
            raise ArithmeticError((d, j, x))


if __name__ == "__main__":
    coefficients()
    rational_ties()
    for v in (1, 2, 3, 8, Fraction(1, 2), Fraction(1, 6), Fraction(7, 13), Fraction(1, 128)):
        for parity in (1, -1):
            bound = Threshold(Fraction(v), parity)
            for k in (1, 2, 5, 13, 207, 5147):
                if bound.by_columns(k) != bound.by_rounding(k):
                    raise ArithmeticError((k, bound))
    print("96 rational windows, 150 ties and 300 signed products passed")
