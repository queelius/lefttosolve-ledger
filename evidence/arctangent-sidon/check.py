"""Exact checks for the inverse phase and the four-label obstruction.

Run with Python 3.13 and SymPy 1.14.0. No input data are required.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import comb
from sympy import Expr, Rational as Q, Symbol, expand, symbols


def inverse_phase() -> tuple[Expr, ...]:
    """Match the central difference, then revert by direct substitution."""
    h = Symbol("h")
    phase = (Q(5,24), -Q(19,192), Q(755,8064), -Q(2537,18432))
    # Coefficients of h^(2*j+1) in the exact midpoint difference.
    for j in range(5):
        lhs = Q(1, (2*j+1)*4**j)
        for k in range(1, j+1):
            lhs -= phase[k-1]*Q(comb(2*j, 2*k-1),4**(j-k))
        assert lhs == Q((-1)**j, 2*j+1)
    # h=1/t^2 and the sought series is z/t.
    scale = 1+h*(-Q(5,24)+h*(Q(13,384)+h*(-Q(16385,580608)+h*Q(359393,7962624))))
    # Use a finite log series to avoid heuristics for algebraic numbers.
    series = sum((-1)**(j+1)*(scale-1)**j/j for j in range(1,5))
    for k, value in enumerate(phase,1):
        series += value*h**k*sum(comb(2*k+j-1,j)*(1-scale)**j for j in range(5-k))
    assert all(expand(series).coeff(h,j)==0 for j in range(5))
    return tuple(expand(scale).coeff(h,j) for j in range(5))


@dataclass(frozen=True)
class Pair:
    product: Expr
    sum_squares: Expr
    shifted_product: Expr


def main() -> None:
    one,a,b,c,d = inverse_phase()
    g = a*a+2*b
    h = 2*c+2*a*b
    k = 2*d+2*a*c+b*b
    assert (one,g,h,k) == (1,Q(1,9),-Q(40,567),Q(13,126))
    u,v,w = symbols("u v w")
    # w=1/M. p, q and r are truncated exactly as in the proof.
    # Obtain p from a Laurent convolution with reciprocal arguments.
    def pair(s:Expr) -> Pair:
        power = (2,s,s*s-2,s**3-3*s,s**4-4*s**2+2)
        coeff = (one,a,b,c,d)
        p = sum(sum(coeff[i]*coeff[j-i]*power[j-2*i]/(2 if 2*i==j else 1)
                    for i in range(j//2+1))*w**(j-1) for j in range(5))
        q = s/w+4*a+g*s*w+h*power[2]*w**2
        r = expand(p*p-2*a*q+4*a*a)
        assert r.coeff(w,-2)==1 and r.coeff(w,-1)==0
        assert expand(r.coeff(w,0)-g*power[2])==0
        assert expand(r.coeff(w,1)-h*power[3])==0
        assert expand(r.coeff(w,2)-g*g-k*power[4])==0
        return Pair(expand(p),expand(q),sum(r.coeff(w,j)*w**j for j in range(3)))

    left,right = pair((v+u)/2),pair((v-u)/2)
    delta = (left.product-right.product)/a
    eta = (left.shifted_product-right.shifted_product)/g
    mean_p = (left.product+right.product)/2
    mean_q = (left.sum_squares+right.sum_squares)/2
    obstruction = expand(delta**2*mean_q-delta*eta*mean_p/2
                          -Q(117,560)*eta**2-Q(5,63)*delta**4+Q(25,14)*delta**2)
    assert obstruction.coeff(w,-1)==obstruction.coeff(w,0)==0
    first = -13*u**2*v*(53275*u**2+19692*v**2-385200)/5644800
    assert expand(obstruction.coeff(w,1)-first)==0
    print("Phase, inverse series and rectangle coefficients agree.")


if __name__ == "__main__":
    main()
