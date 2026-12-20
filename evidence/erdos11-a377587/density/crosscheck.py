"""Independent positive recurrence and elementary prime tail bounds.

This intentionally uses different normalisation, prime generation, iteration,
and tail bounds from density.py. No zeta summation or necklace formula is used.
"""
from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass
from math import comb, isqrt
from pathlib import Path
from typing import Sequence

from orders import check

UNIT=10**420
LIMIT=65536
LENGTH=110
MODULUS=9*25*49


class AuditError(ValueError):
    pass


@dataclass(frozen=True)
class Bounds:
    lower:int
    upper:int

    def __post_init__(self) -> None:
        if self.lower>self.upper:
            raise AuditError(self)

    def encloses(self,a:int,b:int,scale:int) -> bool:
        return self.lower*scale <= a*UNIT <= b*UNIT <= self.upper*scale

    def relative_guarantee(self,digits:int) -> bool:
        return (self.upper-self.lower)*10**digits<self.lower


def up(a:int,b:int) -> int:
    return -(-a//b)


def atan(q:int) -> Bounds:
    # Alternating series for arctan(1/q). Each signed floor loses <1.
    a=b=j=0
    power=q
    while True:
        d=power*(2*j+1)
        if d>UNIT:
            return Bounds(a-1,b+1)
        num=-UNIT if j%2 else UNIT
        a+=num//d
        b+=up(num,d)
        j+=1
        power*=q*q


def pi_bounds() -> Bounds:
    x,y=atan(5),atan(239)
    return Bounds(16*x.lower-4*y.upper,16*x.upper-4*y.lower)


def sieve() -> list[int]:
    f=[True]*(LIMIT+1)
    for d in range(2,isqrt(LIMIT)+1):
        if f[d]:
            for n in range(d*d,LIMIT+1,d):
                f[n]=False
    return [x for x in range(2,LIMIT+1) if f[x]]


def initial(ps: Sequence[int]) -> tuple[list[int],list[int]]:
    # Before adding p, j places are covered with probability h[j].
    # Either p hits nothing among the j, or p fixes one of j named places.
    low=[UNIT]+[0]*LENGTH
    high=low.copy()
    for p in ps:
        if p<=7:
            continue
        d=p*p
        for j in range(LENGTH,0,-1):
            low[j]=((d-j)*low[j]+j*low[j-1])//d
            high[j]=up((d-j)*high[j]+j*high[j-1],d)
    return low,high


def tail_one(ps: Sequence[int]) -> Bounds:
    # The probability of a tail hit at one named position is
    # 1 - (6/pi²) / product_{p<=LIMIT} (1-1/p²).
    pi=pi_bounds()
    a=6*UNIT**3//(pi.upper*pi.upper)
    b=up(6*UNIT**3,pi.lower*pi.lower)
    for p in ps:
        d=p*p
        a=a*d//(d-1)
        b=up(b*d,d-1)
    return Bounds(UNIT-b,UNIT-a)


def tail_all(one:Bounds) -> list[Bounds]:
    # If S=sum p^{-2} over the tail, one <= S <= one/(1-one).
    # Ordered distinct assignments give an upper bound via S^k.
    # For the lower bound forbid all other hits on those k positions.
    maximum=up(UNIT*one.upper,UNIT-one.upper)
    single=up(UNIT,(LIMIT+1)**2)
    lo=hi=UNIT
    values=[Bounds(UNIT,UNIT),one]
    for j in range(1,LENGTH+1):
        lo=lo*max(0,one.lower-(j-1)*single)//UNIT
        hi=up(hi*maximum,UNIT)
        if j>1:
            values.append(Bounds(lo*max(0,UNIT-j*maximum)//UNIT,hi))
    return values


def glue(ps:Sequence[int]) -> list[Bounds]:
    low,high=initial(ps)
    tail=tail_all(tail_one(ps))
    values=[]
    for j in range(LENGTH+1):
        left=right=0
        for k in range(j+1):
            # Exactly k specified positions are missed by the finite sieve.
            a=b=0
            for i in range(k+1):
                w=(-1)**i*comb(k,i)
                u,v=low[j-k+i],high[j-k+i]
                a+=w*(v if w<0 else u)
                b+=w*(u if w<0 else v)
            if a>b or b<0:
                raise AuditError((j,k,a,b))
            ways=comb(j,k)
            left+=ways*max(0,a)*tail[k].lower
            right+=ways*b*tail[k].upper
        values.append(Bounds(left//UNIT,up(right,UNIT)))
    return values


def mixtures() -> list[list[int]]:
    counts=[[0]*(LENGTH+1) for _ in range(LENGTH+1)]
    # Each integer modulo 9*25*49 substitutes for its three small residues.
    for n in range(MODULUS):
        missing=0
        for r in range(1,LENGTH+1):
            x=n-2**r
            if x%9 and x%25 and x%49:
                missing+=1
            counts[r][missing]+=1
    return counts


def verify(path:Path) -> None:
    check()
    weights=mixtures()
    values=glue(sieve())
    with path.open(newline='') as f:
        rows=csv.reader(f)
        next(rows)
        for r,row in zip(range(1,LENGTH+1),rows,strict=True):
            k,a,b,first_a,first_b,z_a,z_b=map(int,row)
            lower=sum(w*v.lower for w,v in zip(weights[r],values,strict=True))
            upper=sum(w*v.upper for w,v in zip(weights[r],values,strict=True))
            d=Bounds(lower//MODULUS,up(upper,MODULUS))
            scale=1<<2304
            if r==1:
                prior_a=prior_b=scale
            if (r!=k or not d.encloses(a,b,scale) or
                    (prior_a-b,prior_b-a)!=(first_a,first_b) or
                    ((prior_a+a)//2,up(prior_b+b,2))!=(z_a,z_b)):
                raise AuditError(r)
            if not d.relative_guarantee(7 if r<=20 else 4):
                raise AuditError((r,d))
            if r in (1,13,16,20,21,22,110):
                print(r,format(d.lower/UNIT,'.12e'),format(d.upper/UNIT,'.12e'))
            prior_a,prior_b=a,b
    print('All 110 dyadic enclosures fit within the independent estimates.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('intervals',type=Path)
    verify(parser.parse_args().intervals)
