"""Look for nontraceable balanced two-sided double-Hall graphs.

The edges of a minimum cycle cover are fixed in each case. The clauses
are necessary conditions for a smallest, edge-maximal counterexample.
The no-chain model is a relaxation. A SAT model alone proves nothing.
"""
from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import asdict, dataclass
from itertools import combinations, product, permutations
from functools import cached_property
from time import monotonic
from typing import TypeAlias
import argparse
import json
import os
from concurrent.futures import ProcessPoolExecutor

from pysat.formula import IDPool
from pysat.solvers import Cadical195

Edge: TypeAlias = tuple[int,int]   # (A, B)
Parts: TypeAlias = tuple[int,...] # half cycle lengths
Matrix: TypeAlias = tuple[tuple[int,...],...]

def partitions(n: int, minimum: int = 2) -> Iterator[Parts]:
    if n == 0: yield ()
    for p in range(minimum,n+1):
        for more in partitions(n-p,p):
            yield (p,) + more

@dataclass(frozen=True)
class Cover:
    parts: Parts

    @cached_property
    def n(self) -> int:
        return sum(self.parts)

    @cached_property
    def blocks(self) -> tuple[range,...]:
        boundaries = [0]
        for m in self.parts: boundaries.append(boundaries[-1]+m)
        return tuple(range(u,v) for u,v in zip(boundaries,boundaries[1:]))

    @cached_property
    def which(self) -> tuple[int,...]:
        return tuple(i for i,block in enumerate(self.blocks) for _ in block)

    @cached_property
    def cycle_edges(self) -> tuple[tuple[Edge,...],...]:
        return tuple(tuple((x,v[j]) for j in range(len(v)) for x in (v[j],v[(j+1)%len(v)]))
                     for v in self.blocks)

    @cached_property
    def fixed(self) -> frozenset[Edge]:
        return frozenset(e for cycle in self.cycle_edges for e in cycle)

    @cached_property
    def mates(self) -> tuple[tuple[int,...],...]:
        return tuple(tuple(x for x,y in self.cycle_edges[self.which[b]] if y==b)
                     for b in range(self.n))

    def edge(self,x: int,y: int) -> int:
        return 1+x*self.n+y

    @cached_property
    def rows(self) -> Matrix:
        return tuple(tuple(self.edge(x,y) for y in range(self.n)) for x in range(self.n))

class Generator:
    """Definitional CNF. Edges have IDs 1..n² in row-major order."""
    def __init__(self,cover: Cover):
        self.cover=cover
        self.ids=IDPool(start_from=1+cover.n**2)
        self.cnf: list[list[int]]=[]
        self.true=self.ids.id()
        self.cnf.append([self.true])

    def thresholds(self,lines: Sequence[int]) -> list[int]:
        """Output j is forced true if at least j literals are true."""
        counts=[self.true]
        for x in lines:
            nxt=[self.true]+[self.ids.id() for _ in counts]
            for j,t in enumerate(counts):
                self.cnf.append([-t,-x,nxt[j+1]])
                if j: self.cnf.append([-t,nxt[j]])
            counts=nxt
        return counts

    def codegrees(self,rows: Matrix) -> None:
        # Each pair on one side must have two distinct common neighbors.
        for r,s in combinations(rows,2):
            common=[self.ids.id() for _ in r]
            for a,b,v in zip(r,s,common):
                self.cnf.extend(([-v,a],[-v,b]))
            for j in range(len(common)):
                self.cnf.append(common[:j]+common[j+1:])

    def degrees(self) -> None:
        c = self.cover
        rows=c.rows
        cols=tuple(zip(*rows))
        for lines in rows,cols:
            self.codegrees(lines)
            for i,line in enumerate(lines):
                # Two fixed edges per vertex. Order-minimality excludes degree two.
                self.cnf.append([a for j,a in enumerate(line)
                                 if ((i,j) if lines is rows else (j,i)) not in c.fixed])
        # An edge-maximal nontraceable graph satisfies d(x)+d(y)<=n at every nonedge xy.
        left=[self.thresholds(line) for line in rows]
        right=[self.thresholds(line) for line in cols]
        for x,y in product(range(c.n),repeat=2):
            if (x,y) in c.fixed: continue
            for d in range(1,c.n+1):
                self.cnf.append([c.edge(x,y),-left[x][d],-right[y][c.n+1-d]])

    def transitions(self) -> Matrix:
        """Entry in B and exit in A via a spanning path inside one block.

        Start at y, walk either way round its cycle and optionally rotate
        the free end through one edge. A non-fixed transition is an
        implication, never assumed possible just because xy is an edge.
        """
        c=self.cover
        t=tuple(tuple(self.true if (x,y) in c.fixed else self.ids.id()
                      for y in range(c.n)) for x in range(c.n))
        for block in c.blocks:
            for y in block:
                for step in (1,-1):
                    # y=b_i. Increasing walk is b_i,a_{i+1},b_{i+1},...
                    # and the decreasing walk is b_i,a_i,b_{i-1},...
                    last=block[(y-block.start + (0 if step==1 else -1))%len(block)]
                    for mid in block:
                        end=block[(mid-block.start + (1 if step==1 else 0))%len(block)]
                        if (end,y) not in c.fixed:
                            self.cnf.append([-c.edge(last,mid),t[end][y]])
        return t

    def lex_at_least(self,a:Sequence[int],b:Sequence[int])->None:
        prefix=self.true
        for x,y in zip(a,b):
            self.cnf.append([-prefix,x,-y])
            nxt=self.ids.id()
            self.cnf.extend(([-prefix,-x,-y,nxt],[-prefix,x,y,nxt]))
            prefix=nxt

    def label(self) -> None:
        c=self.cover
        count=c.parts.count(2)
        if count:
            # Between four-cycles any directed cycle of contacts joins
            # those blocks. Number them topologically. In the first block
            # both B vertices need input from outside the four-cycles.
            for i in range(count):
                for x in c.blocks[i]:
                    for y in range(2*i):
                        self.cnf.append([-c.edge(x,y)])
                a,b=c.blocks[i]
                self.lex_at_least(c.rows[a],c.rows[b])
                self.lex_at_least([r[a] for r in c.rows],[r[b] for r in c.rows])
            # Rotate a larger block sending one edge to this first block.
            # Maximize the full row-major matrix over the remaining local
            # row/column swaps to obtain both lex orders simultaneously.
            reps=[v.start for i,v in enumerate(c.blocks) if i>=count and
                  (i==count or len(v)!=len(c.blocks[i-1]))]
            self.cnf.append([c.edge(x,y) for x in reps for y in c.blocks[0]])
        else:
            reps=[v.start for i,v in enumerate(c.blocks) if i and
                  (i==1 or len(v)!=len(c.blocks[i-1]))]
            self.cnf.append([c.edge(0,y) for y in reps])

    def splice(self,t:Matrix) -> None:
        """Any Hamilton path of a block using two non-cycle edges arises
        by joining three contiguous segments in some order and direction."""
        c=self.cover
        for block in c.blocks:
            if len(block)<4: continue
            ring=tuple(z for i in block for z in (i,i+c.n))
            def edge(a:int,b:int)->Edge:
                return min(a,b),max(a,b)-c.n
            cuts=set()
            for i,j,k in combinations(range(len(ring)),3):
                segs=((ring[i],ring[j-1]),(ring[j],ring[k-1]),(ring[k],ring[i-1]))
                for a,b,d in permutations(segs):
                    for (x,u),(v,w),(z,y) in product((a,a[::-1]),(b,b[::-1]),(d,d[::-1])):
                        if x>=c.n or y<c.n or (x,y-c.n) in c.fixed: continue
                        if (u<c.n)==(v<c.n) or (w<c.n)==(z<c.n): continue
                        h,r=edge(u,v),edge(w,z)
                        if h in c.fixed or r in c.fixed: continue
                        p,q=sorted((c.edge(*h),c.edge(*r)))
                        cuts.add((-p,-q,t[x][y-c.n]))
            self.cnf.extend(list(cl) for cl in sorted(cuts))

    def exchange(self,t:Matrix) -> None:
        # Subject to a minimum number of cycles, minimize sum(parts^2).
        # Give a path segment of t0 pairs from a large cycle to a
        # smaller one. One chord closes the unused complementary segment.
        c=self.cover
        for left,right in combinations(c.blocks,2):
            m,p=len(left),len(right)
            for length in range(1,p-m):
                for i,y in enumerate(right):
                    for x,u,v in ((right[(i+length)%p],right[i],right[(i+length)%p]),
                                  (right[(i-length+1)%p],right[(i+1)%p],right[(i-length)%p])):
                        for a,b in product(left,repeat=2):
                            self.cnf.append([-t[a][b],-c.edge(a,y),-c.edge(x,b),-c.edge(u,v)])
        # Three blocks can be combined into a cycle by breaking one
        # edge per block. Exclude each orientation of this exchange.
        for a,b,d in combinations(c.cycle_edges,3):
            for (x,y),(j,k),(u,v) in product(a,b,d):
                self.cnf.extend(([-c.edge(x,k),-c.edge(j,v),-c.edge(u,y)],
                                 [-c.edge(x,v),-c.edge(u,k),-c.edge(j,y)]))

    def joins(self) -> None:
        c=self.cover
        t=self.transitions()
        k=len(c.parts)
        # If two blocks can be routed in a directed cycle through two
        # cross edges, the assumed minimum cycle count decreases.
        for p,q in combinations(c.blocks,2):
            for x,y,a,b in product(p,p,q,q):
                self.cnf.append([-t[x][y],-t[a][b],-c.edge(x,b),-c.edge(a,y)])
        self.label()
        self.exchange(t)
        self.splice(t)
        # Directed chain through all blocks. A path need not close up.
        # R(S,x) = some chain visiting S in some order and ending at x.
        full=(1<<k)-1
        def reach(mask:int,x:int)->int:
            if mask.bit_count()==1: return self.true
            return self.ids.id((mask,x))
        for mask in range(1,full):
            tails=[x for i,vs in enumerate(c.blocks) if (mask>>i)&1 for x in vs]
            for j,ws in enumerate(c.blocks):
                if (mask>>j)&1: continue
                new=mask|(1<<j)
                for y in ws:
                    arrival=-self.true if new==full else self.ids.id()
                    for x in tails:
                        self.cnf.append([-reach(mask,x),-c.edge(x,y),arrival])
                    if new!=full:
                        for u in ws:
                            self.cnf.append([-arrival,-t[u][y],reach(new,u)])

    def build(self) -> list[list[int]]:
        self.cnf.extend([self.cover.edge(x,y)] for x,y in self.cover.fixed)
        self.degrees()
        self.joins()
        return self.cnf

@dataclass(frozen=True)
class Result:
    parts: Parts
    status: str
    seconds: float
    conflicts: int
    model: tuple[int,...]|None
    rounds: int

def solve(case: tuple[Parts,int]) -> Result:
    parts,limit=case
    c=Cover(parts)
    start=monotonic()
    from refine import refine,Graph
    g=Generator(c)
    base=Graph(tuple(sum(1<<y for y in range(c.n) if (x,y) in c.fixed) for x in range(c.n)))
    with Cadical195(bootstrap_with=g.build()) as sat:
        rounds=0
        while True:
            model=None
            if limit:
                left=limit-sat.accum_stats()['conflicts']
                if left<=0 or rounds>=3000:
                    status='unknown'
                    break
                sat.conf_budget(left)
            value=sat.solve_limited() if limit else sat.solve()
            if not value:
                status='unknown' if value is None else 'unsat'
                break
            m=sat.get_model()
            model=tuple(sum(1<<j for j,e in enumerate(row) if m[e-1]>0) for row in c.rows)
            rounds+=1
            start_idx=len(g.cnf)
            status=refine(g,Graph(model),base)
            if status!='cut': break
            sat.append_formula(g.cnf[start_idx:])
        return Result(parts,status,round(monotonic()-start,4),sat.accum_stats()['conflicts'],model,rounds)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower',type=int)
    parser.add_argument('upper',type=int)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--conflicts',type=int,default=0)
    args=parser.parse_args()
    tasks=[(parts,args.conflicts) for n in range(args.lower,args.upper+1)
           for parts in partitions(n) if len(parts)>=3]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in pool.map(solve,tasks):
            print(json.dumps(asdict(result)),flush=True)
