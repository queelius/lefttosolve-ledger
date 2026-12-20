"""Verify the recorded intervals, compared families, masks, and sorted tails.

This does not repeat the full bit-vector traversal. It independently checks
the parameters and every polynomial residue used to construct its masks.
Run with python3 audit.py next to the three JSONL records, survivors80.json, crystals.py and exact.py.
"""
from __future__ import annotations
import json
from dataclasses import dataclass
from pathlib import Path

from crystals import Comparison, Family, MODULI, Pair
from exact import Bracket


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


def brackets(file: Path) -> tuple[Bracket, ...]:
    rows = tuple(Bracket(**row) for row in json.loads(file.read_text()))
    if len(rows)!=2 or len({b.source_parameter for b in rows})!=len(rows):
        raise ValueError(file)
    for b in rows:
        if any(type(x)!=int for x in (b.source_parameter,b.lower_parameter,b.lower,b.source,b.upper)):
            raise TypeError(b)
    return rows


def audit_brackets(row: Interval, checks: tuple[Bracket, ...]) -> None:
    """Independently check membership in every modular image and a strict cubic bracket."""
    def cubic(t: int) -> int:
        return (2*t-1)*(2*(t-1)**2-1)
    for b in checks:
        k = b.source_parameter
        t = b.lower_parameter
        if not row.first<=k<=row.last or t<4:
            raise ValueError(b)
        source = (2*(k-1)**2-1)*(2*k*(k-2)**2-1)
        if b != Bracket(k,t,cubic(t),source,cubic(t+1)):
            raise ValueError(b)
        if not b.lower < source < b.upper:
            raise ArithmeticError(b)
        for m in MODULI:
            if not any(cubic(j)%m == source%m for j in range(m)):
                raise ArithmeticError((b,m))


def audit_record(file: Path, lo:int, hi:int, checks: tuple[Bracket, ...] = ())->int:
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
        if row.index==3 and checks:
            audit_brackets(row,checks)
        for j in large:
            count_here=len(checks) if (row.index,j)==(3,2) else 0
            expected.add(Comparison(row.index,j,row.first,row.last,count_here))
        if row.last>=100000:
            large.append(row.index)
        else:
            for k in range(row.first,row.last+1):
                x=square_pair(row.index,k)
                if not x.valid() or x.product() in products: raise ValueError(x)
                products.add(x.product())
    # Only the bracketed survivors in the specified comparison are allowed.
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
    audit_record(directory/'scan70.jsonl',10**60,10**70)
    witnesses=brackets(directory/'survivors80.json')
    last=audit_record(directory/'scan80.jsonl',10**70,10**80,witnesses)
    print(len(witnesses),'survivors matched all modular images and strict brackets')
    audit_masks(last)
