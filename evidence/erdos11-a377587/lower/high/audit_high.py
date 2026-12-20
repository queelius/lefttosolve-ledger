"""Check the H ledger without generating the individual events."""
from dataclasses import dataclass
from math import isqrt
import csv
from typing import Iterator
from pathlib import Path
import sys

SPLIT=1<<24
MOD=1<<64


def primes(n: int) -> Iterator[int]:
    bits=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if bits[p]:
            bits[p*p::p]=bytes((n-p*p)//p+1)
    return (p for p in range(3,n+1,2) if bits[p])


def odd_squares(k: int) -> int:
    return k*(4*k*k-1)//3


@dataclass(frozen=True)
class Moments:
    total: int
    first: int


def expected(lo: int, hi: int, z: int) -> Moments:
    count=twice=0
    for p in primes(min(SPLIT,isqrt(2*hi-1))):
        if p<=z:
            continue
        d=p*p
        a=((2*lo-1)//d+1)//2
        b=((2*hi-1)//d+1)//2
        count+=b-a
        twice+=d*(b*b-a*a)-(b-a)
    for c in range(1,(2*hi-1)//((SPLIT+1)**2)+1,2):
        a=max(SPLIT//2,(isqrt((2*lo-1)//c)+1)//2)
        b=(isqrt((2*hi-1)//c)+1)//2
        count+=b-a
        twice+=c*(odd_squares(b)-odd_squares(a))-(b-a)
    if twice%2:
        raise ArithmeticError(twice)
    return Moments(count,(twice//2)%MOD)


@dataclass(frozen=True)
class Record:
    lo: int
    hi: int
    z: int
    k: int
    events: int
    first: int
    pairs: int
    hits: int
    values: tuple[int,...]

    @classmethod
    def parse(cls, fields: list[str]) -> "Record":
        if len(fields)!=9:
            raise ValueError(fields)
        row=cls(*map(int,fields[:-1]),tuple(map(int,fields[-1].split())))
        if not 32768<=row.lo<row.hi<=1<<63 or row.hits!=len(row.values):
            raise ValueError(row)
        if any(not (v%2 and row.lo<=v//2<row.hi) for v in row.values):
            raise ValueError(row)
        return row


def rows(paths: list[Path]) -> Iterator[Record]:
    for path in paths:
        with path.open(newline="") as f:
            reader=csv.reader(f)
            if next(reader)!=['lo','hi','z','k','events','sum','pairs','hits','values']:
                raise ValueError(path)
            yield from map(Record.parse,reader)


def audit(paths: list[Path]) -> Record:
    it=rows(paths)
    start=next(it)
    end=start.hi
    count=start.events
    first=start.first
    pairs=start.pairs
    witnesses=list(start.values)
    for r in it:
        if (r.lo,r.z,r.k)!=(end,start.z,start.k):
            raise ValueError((end,r))
        count+=r.events
        first+=r.first
        pairs+=r.pairs
        end=r.hi
        witnesses.extend(r.values)
    totals=Moments(count,first%MOD)
    check=expected(start.lo,end,start.z)
    if totals!=check:
        raise ValueError((totals,check))
    return Record(start.lo,end,start.z,start.k,totals.total,totals.first,pairs,
                  len(witnesses),tuple(witnesses))


if __name__=="__main__":
    print(audit(list(map(Path,sys.argv[1:]))))
