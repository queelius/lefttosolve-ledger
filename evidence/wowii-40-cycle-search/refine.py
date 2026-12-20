"""Lazy double Hall, Hamilton path and cycle constraints."""
from __future__ import annotations

import ctypes as ct
from enum import Enum
from functools import cached_property, lru_cache
from pathlib import Path
from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from trace import Cover,Generator,Matrix

Word=ct.c_uint64
Byte=ct.c_ubyte
lib=ct.CDLL(str(Path(__file__).resolve().with_name('witness.so')))
lib.routes.argtypes=[ct.c_int,ct.POINTER(Word),ct.POINTER(Word),Word,ct.c_int,ct.c_int,ct.c_int,ct.POINTER(Byte)]
lib.routes.restype=ct.c_int
lib.hall.argtypes=[ct.c_int,ct.POINTER(Word)]
lib.hall.restype=Word

class Mode(Enum):
    PATH=0
    CYCLE=1

@dataclass(frozen=True)
class Graph:
    masks: tuple[int,...]

    @cached_property
    def n(self)->int:
        return len(self.masks)

    @cached_property
    def words(self):
        return (Word*self.n)(*self.masks)

    @cached_property
    def transpose(self)->Graph:
        return Graph(tuple(sum(1<<i for i,row in enumerate(self.masks) if (row>>j)&1)
                           for j in range(self.n)))

    @cached_property
    def deficiency(self)->tuple[int,...]:
        s=lib.hall(self.n,self.words)
        return tuple(i for i in range(self.n) if (s>>i)&1)

    def paths(self,fixed:Graph,subset:int,mode:Mode,cap:int,budget:int)->tuple[list[tuple[int,...]],bool]:
        m=subset.bit_count()*2
        out=(Byte*(m*cap))()
        total=lib.routes(self.n,self.words,fixed.words,subset,mode.value,budget,cap,out)
        if total==-2: raise ValueError((self.n,subset))
        return [tuple(out[i*m:(i+1)*m]) for i in range(total)],total<0

    def cut(self,c:Cover,subset:int,mode:Mode,path:tuple[int,...])->tuple[int,...]:
        desired=set(i for i in range(2*c.n) if ((subset>>(i%c.n))&1))
        if set(path)!=desired or len(path)!=len(desired): raise ValueError(path)
        edges=set()
        extended=path+(path[:1] if mode==Mode.CYCLE else ())
        for a,b in zip(extended,extended[1:]):
            x,y=min(a,b),max(a,b)-c.n
            if not 0<=x<c.n or not 0<=y<c.n or not ((self.masks[x]>>y)&1):
                raise ValueError(path)
            if (x,y) not in c.fixed: edges.add(-c.edge(x,y))
        return tuple(sorted(edges))

def enforce(g:Generator, s:tuple[int,...], rows:Matrix) -> None:
    """Each active y needs two supporting incidences. Force ≥ |s| actives."""
    inactive=[]
    for j in range(g.cover.n):
        active=g.ids.id()
        inactive.append(-active)
        for i in s: g.cnf.append([-active]+[rows[h][j] for h in s if h!=i])
    limit=g.cover.n-len(s)+1
    g.cnf.append([-g.thresholds(inactive)[limit]])

@lru_cache(maxsize=8)
def schedule(c:Cover)->tuple[tuple[Mode,int,int,int],...]:
    """A witness on a union of blocks can replace those blocks by one cycle."""
    blocks=[sum(1<<i for i in v) for v in c.blocks]
    k=len(blocks)
    return tuple([(Mode.PATH,(1<<c.n)-1,16,7000)]+[
        (Mode.CYCLE,sum(b for i,b in enumerate(blocks) if (mask>>i)&1),4,800)
        for mask in range(1,1<<k) if 2<=mask.bit_count()<=3])

def refine(g:Generator,m:Graph,base:Graph)->str:
    c=g.cover
    start=len(g.cnf)
    for a,rows in ((m,c.rows),(m.transpose,tuple(zip(*c.rows)))):
        if a.deficiency: enforce(g,a.deficiency,rows)
    cuts=set()
    for mode,subset,cap,budget in schedule(c):
        found,_=m.paths(base,subset,mode,cap,budget)
        for path in found:
            cuts.add(m.cut(c,subset,mode,path))
    g.cnf.extend(list(cut) for cut in sorted(cuts))
    if len(g.cnf)>start:return 'cut'
    whole=(1<<c.n)-1
    found,interrupted=m.paths(base,whole,Mode.PATH,1,2000000)
    if found:
        g.cnf.append(list(m.cut(c,whole,Mode.PATH,found[0])))
        return 'cut'
    return 'unknown' if interrupted else 'candidate'
