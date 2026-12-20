"""Compute inverse coefficients two ways. The asymptotic ratios are diagnostics."""
from __future__ import annotations

from fractions import Fraction as Q
from math import comb, factorial, pi, sinh, sqrt

Series = tuple[Q, ...]


def difference(a2: Q, order: int) -> Series:
    """Solve the centered finite difference successively in powers of z^-2."""
    g = [Q(0)]
    for n in range(1,order+1):
        known = Q(1, (2*n+1)*4**n)
        for k in range(1,n):
            known -= g[k]*Q(comb(2*n,2*k-1),4**(n-k))
        g.append((known-(-a2)**n/(2*n+1))/(2*n))
    return tuple(g)


def transform(a2: Q, order: int) -> Series:
    """Divide sin(aw)/(aw) by sinh(w/2)/(w/2), then undo the transform."""
    p = [Q(1)]
    for n in range(1,order+1):
        value = (-a2)**n/factorial(2*n+1)
        for j in range(1,n+1):
            value -= p[n-j]/(4**j*factorial(2*j+1))
        p.append(value)
    return (Q(0),)+tuple(-p[k]*factorial(2*k-1) for k in range(1,order+1))


def exponential(g: Series, multiplier: int, order: int) -> Series:
    """Return exp(multiplier*g) using the formal chain rule."""
    result = [Q(1)]
    for n in range(1,order+1):
        result.append(multiplier*sum(k*g[k]*result[n-k] for k in range(1,n+1))/n)
    return tuple(result)


def invert(g: Series) -> Series:
    """Forward reversion of F(u exp(-G(u))) = exp(-G(u)), then Lagrange."""
    order = len(g)-1
    target = exponential(g,-1,order)
    reversion = list(target)
    for n in range(1,order+1):
        tail = exponential(g,-2*n,order-n)
        for k in range(1,len(tail)):
            reversion[n+k] -= reversion[n]*tail[k]
    lagrange = (Q(1),)+tuple(exponential(g,2*k-1,k)[k]/(1-2*k)
                              for k in range(1,order+1))
    if tuple(reversion)!=lagrange:
        raise ArithmeticError("inversion",g[1])
    return lagrange


def main() -> None:
    for a2 in (Q(0),Q(1,4),Q(1)):
        g = difference(a2,32)
        if g!=transform(a2,32):
            raise ArithmeticError("phase",a2)
        f = invert(g)
        if a2==1 and f[1:5]!=(Q(-5,24),Q(13,384),Q(-16385,580608),Q(359393,7962624)):
            raise ArithmeticError("fixed order",f[1:5])
        w = 2*pi*sqrt(a2)
        factor = 2*sinh(w)/w if w else 2
        for n in (16,32,64):
            scale = factor*(-1)**(n//2)*factorial(n-1)/(2*pi)**n
            print(f"a^2={str(a2):3s} n={n:2d}  -g/leading={-float(g[n//2])/scale:.9f}"
                  f"  f/(-g)={float(-f[n//2]/g[n//2]):.9f}")


if __name__=="__main__":
    main()
