"""Search all sparse biharmonic crystal families up to a product bound.

Reference: Abrate, Barbero, Cerruti and Murru, arXiv:1601.03081, section 3.
A search of the remaining R3.H3 case, not a proof of the unbounded claim.
The two dense rows intersect only at the same pair (7,17) by R3.cross
and R3.H2. The exceptional crystal 35 is smaller than every sparse pair.

Build with g++ -O3 -march=native -std=c++20 -fopenmp row_sieve.cpp -o row_sieve
Run with OMP_NUM_THREADS=8 python3 crystals.py 1000000000000000000000000000000
"""
from __future__ import annotations

import argparse
import json
import subprocess
from dataclasses import asdict, dataclass
from functools import lru_cache
from math import isqrt
from pathlib import Path
from time import monotonic
from collections.abc import Iterator

SIEVE = Path(__file__).resolve().with_name('row_sieve')
# 2^k, odd small prime powers and primes provide independent projections.
MODULI = (256, 243, 125, 343, 121, 169, 289, 361) + tuple(
    p for p in range(23, 480) if all(p % d for d in range(2, isqrt(p)+1))
)

@dataclass(frozen=True, order=True)
class Pair:
    a: int
    b: int

    def product(self) -> int:
        return self.a * self.b

    def valid(self) -> bool:
        return (1 < self.a <= self.b and self.product() % 2 == 1 and
                ((self.a + self.b)**2 + (self.product() + 1)**2) %
                (2*(self.a+1)*(self.b+1)) == 0)

@dataclass(frozen=True)
class Family:
    # 0 denotes q=4 with variable sequence index j. Otherwise vary q
    # at a fixed index, starting with the cubic row (i=2).
    index: int

    def __post_init__(self) -> None:
        if self.index < 0 or self.index == 1:
            raise ValueError(self.index)

    @property
    def first(self) -> int:
        return 2 if self.index == 0 else 4 if self.index == 2 else 5

    def pair(self, k: int) -> Pair:
        if self.index == 0:
            return Pair(2*k*k-1, 2*(k+1)**2-1)
        u, v = 0, 1
        for _ in range(self.index):
            u, v = v, (k-2)*v + 2 - u
        return Pair(2*u-1, 2*v-1)

    def upper(self, limit: int) -> int:
        """Last in-range parameter, or first-1 if empty. Strict monotonicity
        follows from d(i+1)=d(i)+(q-4)*u(i)+2 for d(i)=u(i)-u(i-1)."""
        lo, hi = self.first-1, self.first
        while self.pair(hi).product() <= limit:
            lo, hi = hi, hi*2
        while lo+1 < hi:
            mid = (lo+hi)//2
            if self.pair(mid).product() <= limit:
                lo = mid
            else:
                hi = mid
        return lo

    @lru_cache(maxsize=None)
    def residues(self, m: int) -> tuple[int, ...]:
        return tuple(self.pair(k).product() % m for k in range(m))

@dataclass(frozen=True)
class Comparison:
    source: int
    target: int
    first: int
    last: int
    exact_tests: int

def filters(source: Family, target: Family) -> list[bytes]:
    tests = []
    for m in MODULI:
        possible = set(target.residues(m))
        bits = bytes(49 if x in possible else 48 for x in source.residues(m))
        if b'0' in bits:
            tests.append(bits)
    tests.sort(key=lambda s: s.count(b'1') / len(s))
    return tests

def candidates(source: Family, target: Family, lo: int, hi: int) -> list[int]:
    if hi < lo: return []
    if hi >= 2**64: raise OverflowError(hi)
    tests = filters(source, target)
    if not tests: raise ValueError('no separating modulus')
    result = subprocess.run([SIEVE, str(lo), str(hi)], input=b'\n'.join(tests)+b'\n',
                            stdout=subprocess.PIPE, check=True)
    return [int(s) for s in result.stdout.splitlines()]

def compare(source: Family, target: Family, lo: int, hi: int) -> Comparison:
    values = candidates(source, target, lo, hi)
    for k in values:
        x = source.pair(k)
        j = target.upper(x.product())
        if j < target.first: continue
        y = target.pair(j)
        if x.product() == y.product() and x != y:
            if not x.valid() or not y.valid(): raise ArithmeticError((x,y))
            raise ArithmeticError(('collision', source.index, k, target.index, j, x, y))
    return Comparison(source.index, target.index, lo, hi, len(values))

def sparse_rows(limit: int) -> Iterator[tuple[Family, int]]:
    i = 3
    while True:
        family = Family(i)
        last = family.upper(limit)
        if last < family.first: return
        yield family, last
        i += 1

def search(limit: int, above: int = 0) -> None:
    start = monotonic()
    rows = list(sparse_rows(limit))
    intervals = [(row, row.upper(above)+1, last) for row,last in rows]
    count = sum(last-lo+1 for _,lo,last in intervals)
    print(json.dumps({'limit':limit,'above':above,'sparse_pairs':count,
                      'first_parameters':[x for _,x,_ in intervals],
                      'last_parameters':[x for _,x in rows]}), flush=True)
    # Compare large rows by residue sieve. Sort the union of all short rows,
    # so that even a collision between two late rows is detected.
    dense = [Family(2), Family(0)]
    tail: list[tuple[int, int, int]] = []
    for row,lo,last in intervals:
        if not (row.pair(last).product() <= limit < row.pair(last+1).product()):
            raise ArithmeticError(row)
        if not (lo == row.first or row.pair(lo-1).product() <= above):
            raise ArithmeticError(row)
        if row.pair(lo).product() <= above:
            raise ArithmeticError(row)
        for prior in dense:
            rec = compare(row, prior, lo, last)
            print(json.dumps(asdict(rec)), flush=True)
        if last >= 100000:
            dense.append(row)
        else:
            tail.extend((row.pair(q).product(), row.index, q) for q in range(lo,last+1))
    tail.sort()
    for i in range(1,len(tail)):
        if tail[i-1][0] == tail[i][0]:
            raise ArithmeticError(('collision', tail[i-1], tail[i]))
    print(json.dumps({'complete': True, 'limit':limit, 'above':above, 'sparse_pairs':count,
                      'sorted_tail':len(tail),'elapsed_s':round(monotonic()-start,3)}),flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int)
    parser.add_argument('--above', type=int, default=0, help='exclusive lower bound on ab')
    args = parser.parse_args()
    if not 0 <= args.above < args.limit: parser.error('expected 0 <= above < limit')
    search(args.limit, args.above)
