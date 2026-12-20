"""Verify the recorded intervals, compared families, masks, and sorted tails.

This does not repeat the full bit-vector traversal. It independently checks
the parameters and every polynomial residue used to construct its masks.
Run with python3 audit.py next to the two JSONL records and crystals.py.
"""
from __future__ import annotations
import json
from dataclasses import dataclass
from pathlib import Path

from crystals import Comparison, Family, MODULI, Pair


def square_pair(index: int, k: int) -> Pair:
    """Evaluate via the squares of rescaled Chebyshev polynomials."""
    q, n = (4, k) if index == 0 else (k, index)
    f, g = 0, 1
    for i in range(1,n+1):
        f, g = g, (1 if i % 2 else q)*g-f
    u = f*f*(1 if n % 2 else q)
    v = g*g*(q if n % 2 else 1)
    return Pair(2*u-1,2*v-1)


@dataclass(frozen=True)
class Interval:
    index: int
    first: int
    last: int

    def guard(self, lo:int, hi:int)->None:
        for k,bound in ((self.first-1,lo),(self.last,hi)):
            if k<4 or (k>=5 and square_pair(self.index,k).product()>bound):
                raise ValueError((self,k,bound))
            if square_pair(self.index,k+1).product()<=bound:
                raise ValueError((self,k+1,bound))

    def size(self)->int:
        return self.last-self.first+1


def audit_record(file: Path, lo:int, hi:int)->int:
    header,*body,summary=(json.loads(line) for line in file.read_text().splitlines())
    ends=header['last_parameters']
    starts=header.get('first_parameters',[5]*len(ends))
    if lo and 'first_parameters' not in header: raise ValueError(file)
    intervals=[Interval(i,a,b) for i,(a,b) in enumerate(zip(starts,ends,strict=True),3)]
    if square_pair(len(intervals)+3,5).product()<=hi: raise ValueError('missing row')
    count=sum(it.size() for it in intervals)
    for record in (header,summary):
        if (record.get('above',0),record['limit'],record['sparse_pairs'])!=(lo,hi,count):
            raise ValueError(file)
    if summary['complete'] is not True: raise ValueError(file)
    large=[0,2]
    products=set()
    expected=set()
    for row in intervals:
        row.guard(lo,hi)
        if row.first>row.last+1: raise ValueError(row)
        for j in large:
            expected.add(Comparison(row.index,j,row.first,row.last,0))
        if row.last>=100000:
            large.append(row.index)
        else:
            for k in range(row.first,row.last+1):
                x=square_pair(row.index,k)
                if not x.valid() or x.product() in products: raise ValueError(x)
                products.add(x.product())
    # Both runs reported zero sieve survivors. A nonzero survivor count
    # would need a separate exact-inverse audit.
    actual=[Comparison(**r) for r in body]
    if len(actual)!=len(expected) or set(actual)!=expected:
        raise ValueError('comparison coverage or survivor count')
    if len(products)!=summary['sorted_tail']: raise ValueError('tail length')
    print(file.name,count,'sparse pairs,',len(actual),'comparisons,',len(products),'tail pairs')
    return intervals[-1].index


def audit_masks(last:int)->None:
    # At each k use one forward sweep for all rows, avoiding a dependence
    # on the product recurrence or the cached table when constructing f.
    checked=0
    for m in MODULI:
        tables={i:Family(i).residues(m) for i in [0,*range(2,last+1)]}
        for k in range(m):
            if tables[0][k]!=square_pair(0,k).product()%m: raise ValueError((m,k,0))
            f,g=0,1
            for i in range(1,last+1):
                f,g=g,((1 if i%2 else k)*g-f)%m
                if i<2:continue
                u=f*f*(1 if i%2 else k)
                v=g*g*(k if i%2 else 1)
                if tables[i][k]!=(2*u-1)*(2*v-1)%m: raise ValueError((m,k,i))
            checked+=len(tables)
    print(checked,'residues matched over',len(MODULI),'moduli')


if __name__=='__main__':
    directory=Path(__file__).resolve().parent
    audit_record(directory/'scan60.jsonl',0,10**60)
    last=audit_record(directory/'scan70.jsonl',10**60,10**70)
    audit_masks(last)
