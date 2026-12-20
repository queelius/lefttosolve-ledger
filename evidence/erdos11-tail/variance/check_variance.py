"""Check the finite order sum, bound all tails and write variance enclosures.

Python 3.10+. Place the density directory on PYTHONPATH. See README.md.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
"""
from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm, prod
from pathlib import Path
from typing import Iterator

from density import (CUTOFF, Interval, SCALE, ceil_div, no_hit, primes_through,
                     tail_factors, weighted)
from orders import EXCEPTIONAL, LAST, check


class AuditError(ValueError):
    """A check disagrees with the input or with an independent calculation."""


@dataclass(frozen=True)
class MomentSum:
    n: int
    cutoff: int
    odd_primes: int
    exceptions: tuple[int,...]
    scale: int
    terms: int
    floor_sum: int

    @classmethod
    def read(cls,path:Path) -> MomentSum:
        with path.open(newline='') as f:
            head,row=csv.reader(f)
        if head!=['n','cutoff','odd_primes','exceptions','scale','terms','floor_sum']:
            raise AuditError(head)
        return cls(*map(int,row[:3]),tuple(map(int,row[3].split())),*map(int,row[4:]))

    def second_moment(self,c:Interval) -> Interval:
        # For primes through cutoff, every nonexceptional p divides d_p.
        if (self.n,self.cutoff,self.exceptions,self.scale)!=(2**26,2**32,(1093,3511),2**112):
            raise AuditError(self)
        if not 0<self.terms<=self.n or not self.scale<self.floor_sum<2*self.scale:
            raise AuditError(self)
        if sum(mobius(n)*(self.n//(n*n) - self.n//(2*n*n))
                 for n in range(1,isqrt(self.n)+1,2)) != self.terms:
            raise AuditError(self.terms)
        if self.odd_primes!=prime_count(self.cutoff)-1:
            raise AuditError(self.odd_primes)
        if SCALE%self.scale:
            raise AuditError(self.scale)
        partial=c.product(Interval(self.floor_sum,self.floor_sum+self.terms)
                           .ratio(SCALE,self.scale))
        tail=sum(Fraction(1,2*(self.n-g)**2)
                 for g in divisors(self.exceptions))
        tail+=Fraction(4,32*2**48)
        return Interval(partial.lo,partial.hi+ceil_div(SCALE*tail.numerator,tail.denominator))


def prime_count(n:int) -> int:
    """Sieve the counts on distinct floor quotients, without listing primes."""
    root=isqrt(n)
    indices=sorted({n//i for i in range(1,root+1)} | set(range(1,root+1)),reverse=True)
    count={v:v-1 for v in indices}
    for p in range(2,root+1):
        before=count[p-1]
        if count[p]==before:
            continue
        for v in indices:
            if v<p*p:
                break
            count[v]-=count[v//p]-before
    return count[n]


def factors(n:int) -> Iterator[int]:
    p=2
    while p*p<=n:
        while n%p==0:
            yield p
            n//=p
        p+=1
    if n>1:
        yield n


def mobius(n:int) -> int:
    fs=list(factors(n))
    return 0 if len(fs)!=len(set(fs)) else (-1)**len(fs)


def divisors(primes:tuple[int,...]) -> Iterator[int]:
    for k in range(len(primes)+1):
        for sub in combinations(primes,k):
            yield prod(sub)


def short_reference() -> MomentSum:
    n,cutoff,scale=2**16,2**20,2**112
    sieve=bytearray([1])*(cutoff+1)
    for p in range(2,isqrt(cutoff)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((cutoff-p*p)//p+1)
    primes=[p for p in range(3,cutoff+1,2) if sieve[p]]
    exceptions=tuple(p for p in primes if pow(2,p-1,p*p)==1)
    count,total=0,0
    for d in range(1,n+1,2):
        ps=list(factors(d))
        if len(set(ps))!=len(ps):
            continue
        # Compute ord modulo the entire d^2 without lifting local orders.
        phi=prod(p*(p-1) for p in ps)
        order=phi
        for q in factors(phi):
            if order%q:
                raise AuditError((d,q))
            if pow(2,order//q,d*d)==1:
                order//=q
        count+=1
        total+=scale//(order*prod(p*p-2 for p in ps))
    return MomentSum(n,cutoff,len(primes),exceptions,scale,count,total)


def small_model() -> None:
    """Compare the pair identity to every tuple of residues at 3,5,7."""
    cycle=lcm(6,20,21)
    size=prod(p*p for p in EXCEPTIONAL)
    widths=(1,6,20,22,110,cycle-1,cycle,cycle+7)
    hits=[0]*size
    for k in range(cycle):
        for p in EXCEPTIONAL:
            for i in range(pow(2,k+1,p*p),size,p*p):
                hits[i]|=1<<k
    c=prod(Fraction(p*p-2,p*p) for p in EXCEPTIONAL)
    for r in widths:
        b=r%cycle
        tally=sum((cycle*(mask & ((1<<b)-1)).bit_count()-b*mask.bit_count())**2
                  for mask in hits)
        literal=Fraction(tally,size*cycle**2)
        predicted=Fraction(0)
        for d in divisors(EXCEPTIONAL):
            period=1 if d==1 else next(k for k in range(1,cycle+1) if pow(2,k,d*d)==1)
            rem=r%period
            predicted+=c*Fraction(rem*(period-rem),period*prod(p*p-2 for p in factors(d)))
        if literal!=predicted:
            raise AuditError((r,literal,predicted))


def product_constants() -> tuple[Interval,Interval]:
    primes=primes_through(CUTOFF)
    factors=tail_factors(primes)
    def product_at(i:int) -> Interval:
        c=no_hit(i,primes,factors)
        for p in EXCEPTIONAL:
            c=c.ratio(p*p-i,p*p)
        return c
    return product_at(1),product_at(2)


def fluctuations(r:int,a:Interval,c:Interval,z2:Interval) -> Interval:
    def terms() -> Iterator[tuple[int,Interval]]:
        yield r,a
        for h in range(1,r):
            p2=c
            for p in EXCEPTIONAL:
                if pow(2,h,p*p)==1:
                    p2=p2.ratio(p*p-1,p*p-2)
            yield 2*(r-h),p2
        yield -r*r,z2
    return weighted(terms()).require_positive(9)


def endpoints(interval:Interval,digits:int=18) -> tuple[int,int]:
    return interval.lo*10**digits//SCALE,ceil_div(interval.hi*10**digits,SCALE)


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    path=args.directory
    check()
    small_model()
    short=MomentSum.read(path/'short.csv')
    if short!=short_reference():
        raise AuditError(short)
    a,c=product_constants()
    raw=MomentSum.read(path/'sum.csv')
    z2=raw.second_moment(c)
    var=z2.minus(a.power(2)).require_positive(12)
    with (path/'moments.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['quantity','lower_times_10^18','upper_times_10^18'])
        for name,v in (('mean',a),('C',c),('EZ2',z2),('variance_Z',var)):
            out.writerow([name,*endpoints(v)])
    with (path/'fluctuations.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['r','lower_times_10^18','upper_times_10^18'])
        for r in range(1,LAST+1):
            out.writerow([r,*endpoints(fluctuations(r,a,c,z2))])


if __name__=='__main__':
    main()
