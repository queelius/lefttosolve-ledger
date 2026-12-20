"""Rigorous densities for simultaneous nonsquarefree power remainders.

Python 3.10+ with no third-party requirements. See README.md for the
identities, error bounds, and a description of the CSV contract.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext
from math import comb, isqrt, prod
from pathlib import Path
from typing import Iterator, Sequence

from orders import EXCEPTIONAL, LAST, check

# Use enough precision even for the alternating binomial sum at j=110.
BITS = 2304
SCALE = 1 << BITS
CUTOFF = 2048
TERMS = 90


class EnclosureError(ArithmeticError):
    pass


def ceil_div(x: int,y: int) -> int:
    return -((-x)//y)


@dataclass(frozen=True)
class Interval:
    """Closed interval [lo,hi] in units of 2**(-BITS)."""
    lo: int
    hi: int

    def __post_init__(self) -> None:
        if self.hi<self.lo:
            raise EnclosureError((self.lo,self.hi))

    def product(self,other: Interval) -> Interval:
        if min(self.lo,other.lo)<0:
            raise EnclosureError((self,other))
        return Interval(self.lo*other.lo>>BITS,ceil_div(self.hi*other.hi,SCALE))

    def power(self,e: int) -> Interval:
        if e<0 or self.lo<0:
            raise EnclosureError((self,e))
        # All intermediates are nonnegative. Round outward at every multiply.
        lo=hi=SCALE
        x,y=self.lo,self.hi
        while e:
            if e&1:
                lo=lo*x>>BITS
                hi=(hi*y+SCALE-1)>>BITS
            e>>=1
            if e:
                x=x*x>>BITS
                y=(y*y+SCALE-1)>>BITS
        return Interval(lo,hi)

    def ratio(self,n:int,d:int) -> Interval:
        if n<0 or d<=0:
            raise EnclosureError((n,d))
        return Interval(self.lo*n//d,ceil_div(self.hi*n,d))

    def minus(self,other: Interval) -> Interval:
        return Interval(self.lo-other.hi,self.hi-other.lo)

    def reciprocal(self) -> Interval:
        if self.lo<=0:
            raise EnclosureError(self)
        return Interval((SCALE*SCALE)//self.hi,ceil_div(SCALE*SCALE,self.lo))

    def require_positive(self,digits:int=24) -> Interval:
        if self.lo<=0 or (self.hi-self.lo)*10**digits>=self.lo:
            raise EnclosureError((self,digits))
        return self

    def rounded(self, digits:int=18) -> str:
        # Formatting only. Both endpoints must round identically.
        with localcontext() as ctx:
            ctx.prec=digits+12
            def display(v:int) -> str:
                return format(Decimal(v)/Decimal(SCALE),f'.{digits-1}E')
            a,b=display(self.lo),display(self.hi)
        if a!=b:
            raise EnclosureError((a,b))
        return a


UNIT = Interval(SCALE,SCALE)


def weighted(terms: Iterator[tuple[int,Interval]],denominator:int=1) -> Interval:
    lo=hi=0
    if denominator<=0:
        raise EnclosureError(denominator)
    for weight,interval in terms:
        a,b=interval.lo,interval.hi
        if weight<0:
            a,b=b,a
        lo+=weight*a
        hi+=weight*b
    return Interval(lo//denominator,ceil_div(hi,denominator))


def eta_weights() -> tuple[int,...]:
    """Signed binomial tails for the Euler-transformed eta series."""
    weight=SCALE
    coefficient=1
    values=[]
    for j in range(BITS):
        weight-=coefficient
        values.append(-weight if j%2 else weight)
        coefficient=coefficient*(BITS-j)//(j+1)
    if weight!=1:
        raise EnclosureError(weight)
    return tuple(values)


def zeta(s:int,weights:Sequence[int]) -> Interval:
    # The scaled eta tail is in [0,1]. Each floor loses less than one
    # additional unit, including the terms with a negative sign.
    total=sum(w//(k**s) for k,w in enumerate(weights,start=1))
    factor=1<<(s-1)
    return Interval(total,total+len(weights)+1).ratio(factor,factor-1)


def primes_through(limit:int) -> list[int]:
    return [n for n in range(2,limit+1) if all(n%d for d in range(2,isqrt(n)+1))]


def tail_factors(primes:Sequence[int]) -> list[Interval]:
    """Index m>=1 gives product over p>CUTOFF of (1 - p**(-2*m))."""
    weights=eta_weights()
    tail=[UNIT]
    for m in range(1,TERMS+1):
        result=zeta(2*m,weights).reciprocal()
        for p in primes:
            d=p**(2*m)
            result=result.ratio(d,d-1)
        if not 0<result.lo<=result.hi<=SCALE:
            raise EnclosureError((m,result))
        tail.append(result)
    return tail


def necklaces(i:int) -> Iterator[tuple[int,int]]:
    """Number of primitive necklaces on i symbols of length m."""
    primitive=[0]*(TERMS+1)
    for m in range(1,TERMS+1):
        primitive[m]=i**m-sum(primitive[d] for d in range(1,m) if m%d==0)
        n,r=divmod(primitive[m],m)
        if n<0 or r:
            raise EnclosureError((i,m))
        yield m,n


def no_hit(i:int,primes:Sequence[int],factors:Sequence[Interval]) -> Interval:
    """No p >= 11 covers any of i fixed, distinct exponents."""
    if not 0<=i<=LAST:
        raise ValueError(i)
    if i==0:
        return UNIT
    finite=UNIT
    for p in primes:
        if p>=11:
            finite=finite.ratio(p*p-i,p*p)
    for m,e in necklaces(i):
        if e:
            finite=finite.product(factors[m].power(e))
    # Bernoulli bounds the loss from all factors with m > TERMS by
    # Q * (i/Q²)^(TERMS+1) / (1-i/Q²).
    numerator=CUTOFF*i**(TERMS+1)
    denominator=CUTOFF**(2*TERMS)*(CUTOFF*CUTOFF-i)
    err=ceil_div(SCALE*numerator,denominator)
    return Interval(finite.lo-err,finite.hi).require_positive()


def covered(maximum:int=LAST) -> list[Interval]:
    """First j+1 entries give coverage of any set of 0..j positions by p>=11."""
    primes=primes_through(CUTOFF)
    factors=tail_factors(primes)
    none=[]
    values=[]
    for j in range(maximum+1):
        none.append(no_hit(j,primes,factors))
        all_hit=weighted(((-1)**i*comb(j,i),v) for i,v in enumerate(none))
        values.append(all_hit.require_positive())
    return values


def masks(p:int,r:int) -> Counter[int]:
    classes=[0]*(p*p)
    for k in range(1,r+1):
        classes[pow(2,k,p*p)] |= 1<<(k-1)
    return Counter(classes)


def residual(r:int) -> Counter[int]:
    """Number of residues modulo (3*5*7)² leaving j positions uncovered."""
    joint=Counter({0:1})
    for p in EXCEPTIONAL:
        expanded: Counter[int]=Counter()
        local=masks(p,r)
        for left,a in joint.items():
            for right,b in local.items():
                expanded[left|right]+=a*b
        joint=expanded
    counts: Counter[int]=Counter()
    for mask,weight in joint.items():
        counts[r-mask.bit_count()]+=weight
    if counts.total()!=prod(EXCEPTIONAL)**2:
        raise EnclosureError(counts)
    return counts


def density(r:int,coverage:Sequence[Interval]) -> Interval:
    counts=residual(r)
    return weighted(((weight,coverage[j]) for j,weight in counts.items()),
                    counts.total()).require_positive()


@dataclass(frozen=True)
class Row:
    length:int
    failure:Interval
    first:Interval
    include_zero:Interval

    def exact(self) -> tuple[int,...]:
        return (self.length,self.failure.lo,self.failure.hi,self.first.lo,self.first.hi,
                self.include_zero.lo,self.include_zero.hi)

    def display(self) -> tuple[int,str,str,str]:
        return (self.length,self.failure.rounded(),self.first.rounded(),self.include_zero.rounded())


def compute(coverage:Sequence[Interval]) -> Iterator[Row]:
    previous=UNIT
    for r in range(1,len(coverage)):
        current=density(r,coverage)
        first=previous.minus(current).require_positive()
        zero=weighted(iter([(1,previous),(1,current)]),2).require_positive()
        yield Row(r,current,first,zero)
        previous=current


def save(folder:Path,rows:Sequence[Row]) -> None:
    folder.mkdir(exist_ok=True)
    with (folder/'intervals.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('length','failure_lo','failure_hi','first_lo','first_hi','zero_lo','zero_hi'))
        writer.writerows(row.exact() for row in rows)
    with (folder/'densities.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('length','failure_1_to_r','first_at_r','failure_0_to_r_minus_one'))
        writer.writerows(row.display() for row in rows)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    args=parser.parse_args()
    check()
    table=list(compute(covered()))
    save(args.folder,table)
    for r in (1,2,6,7,16,19,20,21,22,40,70,110):
        print(*table[r-1].display())
