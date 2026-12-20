"""Compare the public finite-search report to a direct oracle through order 5."""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations, permutations, product
from csv import DictReader
from pathlib import Path
import sys

Vertices = frozenset[int]
Edges = frozenset[Vertices]

def connected(v: Vertices, e: Edges) -> bool:
    seen = {min(v)}
    while True:
        reach = seen.union(*(edge for edge in e if edge & seen))
        if reach == seen:
            return reach == v
        seen = reach

def features(v: Vertices, e: Edges) -> tuple[int, int, int, int]:
    # Concatenate a path cover. Conversely split any order on its nonedges.
    p = min(1 + sum(frozenset(pair) not in e for pair in zip(q, q[1:]))
            for q in permutations(v))
    b = f = m = 0
    subsets = [frozenset(s) for k in range(1, len(v)+1) for s in combinations(v,k)]
    cyclic: list[Vertices] = []
    for s in subsets:
        internal = frozenset(edge for edge in e if edge <= s)
        if len(internal) >= len(s):
            cyclic.append(s)
        if not any(c <= s for c in cyclic):
            f = len(s)
        if not any(all(len(edge & left)==1 for edge in internal)
                   for left in subsets if left <= s):
            continue
        b = len(s)
        if len(s)%2==0 and any(all(frozenset(pair) in e for pair in zip(q[::2],q[1::2]))
                               for q in permutations(s)):
            m = len(s)//2
    return p, b, f, m

@dataclass
class Counts:
    n: int
    connected: int=0
    tight: int=0
    tight_multipath: int=0
    stronger_tight_multipath: int=0
    gain: int=0
    failures: int=0

def counts(n: int) -> Counts:
    c = Counts(n)
    v = frozenset(range(n))
    pool = tuple(map(frozenset, combinations(v,2)))
    for flags in product((False,True),repeat=len(pool)):
        edges = frozenset(edge for edge, present in zip(pool,flags,strict=True) if present)
        if not connected(v,edges):
            continue
        p,b,f,m = features(v,edges)
        c.connected += 1
        c.tight += int(2*f == p+b+1)
        c.tight_multipath += int(2*f == p+b+1 and p>1)
        c.stronger_tight_multipath += int(f == p+m and p>1)
        c.gain += int(f+m > b+1)
        c.failures += int(f+m < b+1 or f < p+m)
    return c

if __name__ == "__main__":
    with Path(sys.argv[1]).open(newline="") as src:
        reported = [Counts(**{k: int(v) for k,v in row.items()}) for row in DictReader(src)]
    for n in range(2,6):
        expected = counts(n)
        if reported[n-2] != expected:
            raise ValueError((expected,reported[n-2]))
        print(expected)
