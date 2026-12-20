"""Re-encode the R(3,13) certificate using short greedy edge covers.

Input is the certificate committed upstream by fidel-perez at f0475ffc3625.
The generated proof tests all choices again in the Lean kernel.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
"""
from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from hashlib import sha256
import argparse

src: str
rows: list[int]


def checked(path:Path,digest:str)->str:
    data=path.read_bytes()
    if sha256(data).hexdigest()!=digest: raise ValueError(path)
    return data.decode("utf-8")


def main()->None:
    global src,rows
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("proof",type=Path)
    cli.add_argument("--output",type=Path)
    args=cli.parse_args()
    src=checked(args.source,"c356ea8dccf1498f40dc5782b24db5e91443bedd9e295a4b39b9c7a3907f402c")
    proof=checked(args.proof,"6fcfbf5f7f2eefaa1034089f55cd1e83918cb3d7c26b8750e5a36c699d7089e4")
    matrix=int(next(line for line in src.splitlines() if line.startswith('def big : Nat := ')).split()[-1],16)
    rows=[matrix>>(60*j)&((1<<60)-1) for j in range(60)]

    stream=repack()
    end=proof.index("theorem P_root")
    start=proof.index("def w",proof.index("theorem packed_P"))
    if proof[start:end]!=stream: raise ValueError("certificate mismatch")
    if args.output is not None:
        with args.output.open("x",encoding="utf-8") as output: output.write(stream)
    print(len(stream.encode()),sha256(stream.encode()).hexdigest())


@dataclass(frozen=True)
class Word:
    bits:int
    size:int

    def __post_init__(self) -> None:
        if not 0<=self.bits<(1<<self.size):
            raise ValueError(self.size)

    def then(self,other:Word)->Word:
        return Word(self.bits | other.bits<<self.size,self.size+other.size)


@dataclass(frozen=True)
class Leaf:
    count:int
    cover:int


@dataclass(frozen=True)
class Fork:
    vertex:int
    left:Node
    right:Node


Node=Leaf|Fork


@dataclass
class Reader:
    words:list[str]
    cursor:int=0

    def next(self)->str:
        item=self.words[self.cursor]
        self.cursor+=1
        return item

    def branch(self)->Node:
        token=self.next()
        if token=='(':
            tree=self.branch()
            if self.next()!=')':
                raise ValueError(self.cursor)
            return tree
        if token=='l':
            return Leaf(int(self.next()),int(self.next(),0))
        if token=='n':
            return Fork(int(self.next()),self.branch(),self.branch())
        raise ValueError(token)

    @staticmethod
    def parse(line:str)->Node:
        r=Reader(line.replace('(',' ( ').replace(')',' ) ').split())
        root=r.branch()
        if r.cursor!=len(r.words):
            raise ValueError(r.cursor)
        return root


def greedy(a:int,m:int)->int:
    choices=m & rows[a]
    return choices.bit_length()-1 if choices else a


def cover(m:int,f:int,old:Leaf)->Word:
    # Check the old witness first. Fill redundant places by arbitrary singletons.
    if old.count>f: raise ValueError(old)
    where:list[int|None]=[None]*60
    x=m
    for j in range(old.count):
        pair=old.cover>>(12*j)
        a=pair&63
        b=(pair>>6)&63
        if a!=b and not (rows[a]>>b)&1: raise ValueError((a,b))
        if (x>>a)&1 and (x>>b)&1:
            where[a],where[b]=b,a
        elif (x>>a)&1:
            where[a]=a
        elif (x>>b)&1:
            where[b]=b
        x &= ~((1<<a)|(1<<b))
    if x: raise ValueError(x)

    # A minimum-size correction string for largest-vertex-first matching.
    def opt(x:int,left:int,limit:int)->Word|None:
        if not x: return Word(0,0)
        if x.bit_count()>2*left or limit<1: return None
        a=x.bit_length()-1
        b=greedy(a,x)
        tail=opt(x&~((1<<a)|(1<<b)),left-1,limit-1)
        best=Word(0,1).then(tail) if tail is not None else None
        if best is not None and best.size<7+(x.bit_count()-1)//2: return best
        r=(x&rows[a])|(1<<a)
        r&=~(1<<b)
        while r:
            y=r.bit_length()-1
            r^=1<<y
            budget=limit if best is None else best.size-1
            if budget<7+(x.bit_count()-1)//2: break
            z=opt(x&~((1<<a)|(1<<y)),left-1,budget-7)
            if z is not None: best=Word(1+2*y,7).then(z)
        return best

    # The original cover gives a short upper bound on the required bits.
    raw=Word(0,0)
    x=m
    while x:
        a=x.bit_length()-1
        b=where[a]
        if b is None: raise ValueError(a)
        raw=raw.then(Word(0,1) if b==greedy(a,x) else Word(1+2*b,7))
        x&=~((1<<a)|(1<<b))
    return opt(m,f,raw.size-1) or raw


@dataclass(frozen=True)
class Packed:
    word:Word
    depth:int
    leaves:int


def encode(tree:Node,m:int,k:int)->Packed:
    if isinstance(tree,Leaf):
        return Packed(Word(1,1).then(cover(m,k-1,tree)),1,1)
    v=tree.vertex
    if not(m>>v&1): raise ValueError(v)
    drop=m^(1<<v)
    a=encode(tree.left,drop&~rows[v],k-1)
    b=encode(tree.right,drop,k)
    word=Word(2*v,7).then(Word(a.word.size,14)).then(a.word).then(b.word)
    return Packed(word,1+max(a.depth,b.depth),a.leaves+b.leaves)


def repack()->str:
    lines=src[src.index('open Cert')+len('open Cert'):src.index('theorem P_root')].splitlines()
    out:list[str]=[]
    parts:list[Packed]=[]
    trees:dict[int,Node]={}
    for i,line in enumerate(lines):
        m=re.fullmatch(r'def d(\d+) : Cert :=',line)
        if m:
            trees[int(m[1])]=Reader.parse(lines[i+1])
            continue
        if not line.startswith('theorem c'):continue
        g=re.fullmatch(r'theorem c(\d+) : P (\d+) (\d+) := chk_P d(\d+) (\d+) (\d+) \(by decide \+kernel\)',line)
        if g:
            label,mask,k,c,u,v=map(int,g.groups())
            if (label,mask,k)!=(c,u,v):raise ValueError(line)
            a=encode(trees[c],mask,k)
            parts.append(a)
            out.extend([f'def w{c} : Nat := {a.word.bits:#x}',f'theorem c{c} : P {mask} {k} := packed_P {a.depth} w{c} _ _ (by decide +kernel)',''])
        elif line.endswith(':=') and lines[i+1].startswith('  P_step '):
            out.extend([line,lines[i+1],''])
        else: raise ValueError(line)
    if not parts or len(parts)!=len(trees): raise ValueError('missing blocks')
    print(len(parts),sum(x.leaves for x in parts),sum(x.word.size for x in parts),
          max(x.word.size for x in parts),file=sys.stderr)
    return '\n'.join(out)


if __name__=="__main__":
    main()
