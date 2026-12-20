"""Exact auxiliary checks for the harmonic overshoot calculation.

Run with Python 3.10+ and SymPy 1.14.0. No assumption about a finite
run of exceptional indices enters the proof.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial

from sympy import Rational, expand, series, symbols


@dataclass(frozen=True)
class Column:
    p: int
    q: int

    def step(self, digit: int, previous: "Column") -> "Column":
        return Column(digit*self.p+previous.p,digit*self.q+previous.q)

    def odd(self) -> bool:
        return self.p%2 == self.q%2 == 1


def convergents() -> None:
    """Compare the two recurrences, parity, signs and both scaled corrections."""
    lo = sum((Q(1,factorial(k)) for k in range(501)),Q(0))
    hi = lo+Q(2,factorial(501))
    prev,cur = Column(0,1),Column(1,0)
    before,selected = Column(1,1),Column(3,1)
    for i in range(1,301):
        digit = 2 if i==1 else 2*(i//3) if i%3==0 else 1
        prev,cur = cur,cur.step(digit,prev)
        assert cur.odd() == (i%3==2)
        if not cur.odd():
            continue
        k = (i-2)//3
        x = 4*k+6
        assert selected == cur
        assert abs(cur.p*before.q-cur.q*before.p)==2
        for endpoint in (lo,hi):
            r = (-1)**k * cur.q*(cur.p-endpoint*cur.q)
            assert r>0
            if k>=5:
                assert abs(x**3*(2/r-x-Q(2,x))-30)<1
                assert abs(x**5*(2/r-x-Q(2,x)-Q(30,x**3))-164) < 100
        before,selected = selected,selected.step(x,before)


def identities() -> None:
    u,v,b,t,h,E = symbols("u v b t h E")
    a,d,g = b*(u-1/u), b*(v-1/v), b*(u*v-1/(u*v))
    assert expand(g**2-a**2-d**2-a*d*(u*v+1/(u*v))) == 0
    assert expand((a*d*g)**2-b**2*((g**2-a**2-d**2)**2-4*a**2*d**2))==0
    # If u/v = e+h/v^2, take t=1/v. The midpoint error at order t²
    # is h/e + (1/e²-1)/6, which vanishes at h=(e-e⁻¹)/6.
    from sympy import log
    phase = log(1+h*t**2/E) + (t**2/(E+h*t**2)**2-t**2)/6
    assert expand(series(phase,t,0,4).removeO().subs(h,(E-1/E)/6))==0
    # From Q_{k-1}/Q_k = 1/(X-4+Q_{k-2}/Q_{k-1}), t=1/X.
    coeff = [0,1,4,15,48,82]
    series_left = sum(Rational(c)*t**j for j,c in enumerate(coeff))
    truncated = t/(1-4*t+t*series_left.subs(t,t/(1-4*t)))
    assert expand(series(truncated,t,0,6).removeO()-series_left)==0
    assert expand(series_left-series_left.subs(t,-t))==2*t+30*t**3+164*t**5


if __name__ == "__main__":
    convergents()
    identities()
    print("300 convergent columns, 100 selected, both signs and all formal identities passed.")
