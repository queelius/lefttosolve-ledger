"""Verify the finite list of possible collisions through 110 positive powers.

Replay with the standard library. Regenerating the small certificates also
uses SymPy. Only a checked integer identity and Lucas's criterion are trusted.
"""
from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass
from math import gcd, prod
from pathlib import Path
from typing import Iterator

LAST = 110
EXCEPTIONAL = (3,5,7)
FOLDER = Path(__file__).resolve().parent


class CertificateError(ValueError):
    pass


@dataclass(frozen=True)
class Certificate:
    p: int
    a: int
    factors: tuple[int,...]


def mersennes() -> Iterator[tuple[int,int]]:
    # Every d below LAST has a multiple in this interval.
    for d in range(LAST//2,LAST):
        n=2**d-1
        for p in EXCEPTIONAL:
            while n%p==0:
                n//=p
        yield d,n


def generate() -> None:
    from sympy import factorint, primitive_root
    pending: set[int]=set()
    with (FOLDER/'orders.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        for d,n in mersennes():
            ps=sorted(map(int,factorint(n)))
            if prod(ps)!=n:
                raise CertificateError(d)
            writer.writerow((d,*ps))
            pending.update(ps)
    known={2}
    certs: list[Certificate]=[]
    while pending:
        p=pending.pop()
        if p in known:
            continue
        known.add(p)
        factors=tuple(sorted(int(q) for q,e in factorint(p-1).items() for _ in range(e)))
        certs.append(Certificate(p,int(primitive_root(p)),factors))
        pending.update(q for q in factors if q not in known)
    with (FOLDER/'primes.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        for c in sorted(certs,key=lambda c:c.p):
            writer.writerow((c.p,c.a,*c.factors))


def check() -> None:
    known={2}
    with (FOLDER/'primes.csv').open(newline='') as f:
        for row in csv.reader(f):
            p,a,*factors=map(int,row)
            if not (p>2 and 0<a<p and p not in known and set(factors)<=known and
                    prod(factors)==p-1 and pow(a,p-1,p)==1 and all(
                        gcd(p,pow(a,(p-1)//q,p)-1)==1 for q in set(factors))):
                raise CertificateError(p)
            known.add(p)
    with (FOLDER/'orders.csv').open(newline='') as f:
        for row,(d,n) in zip(csv.reader(f),mersennes(),strict=True):
            k,*ps=map(int,row)
            if k!=d or not set(ps)<=known or len(ps)!=len(set(ps)) or prod(ps)!=n:
                raise CertificateError(d)
    for d in range(1,LAST):
        if not any(e%d==0 for e,_ in mersennes()):
            raise CertificateError(d)
    if [next(k for k in range(1,LAST) if pow(2,k,p*p)==1) for p in EXCEPTIONAL]!=[6,20,21]:
        raise CertificateError(EXCEPTIONAL)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    if parser.parse_args().generate:
        generate()
    check()
    print('Verified the collision primes for gaps 1 through',LAST-1)
