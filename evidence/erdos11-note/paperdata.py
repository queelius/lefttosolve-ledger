"""Typeset the numerical tables directly from the two studies and check the witnesses."""
from __future__ import annotations

import csv
from dataclasses import dataclass, fields
from decimal import Decimal
from math import prod
from pathlib import Path
from typing import Iterable

from audit import Part, Tally, tiny
from audit_high import Record, rows
from statistics_check import UNIT, decimals, moments, records


@dataclass(frozen=True)
class Witness:
    letter: str
    value: int
    start: int
    divisors: tuple[int, ...]
    factors: tuple[int, ...]

    def check(self) -> None:
        for k, p in enumerate(self.divisors, self.start):
            if p < 2 or (self.value - (1 << k)) % (p*p):
                raise ValueError((self.letter, k))
        if len(set(self.factors)) != len(self.factors) or min(self.factors) < 2:
            raise ValueError(self.factors)
        if prod(self.factors) != self.value - (1 << self.first):
            raise ValueError(self)

    @property
    def first(self) -> int:
        return self.start + len(self.divisors)

    def line(self) -> str:
        label = self.letter if self.letter in ('N', 'W') else self.letter + '_*'
        factors = r'\cdot'.join(map(str, self.factors))
        return line(f'${label}$', self.start, self.first, f'${factors}$')


N = Witness('N', 5570800711667488571843, 1,
            (3,53,11,7,61,19,3,31,43,13,67,17,3,37,5,23,47),
            (31,2473,13681,5311460661733))
Z = Witness('Z', 69745347826230911880161, 0,
            (2,3,43,17,47,7,13,3,31,11,37,19,29,3,23,53,5),
            (3,7,3321207039344329130909))
W = Witness('W', 515708506729544668942859993, 0,
            (2,3,23,11,13,31,61,3,7,83,59,29,37,3,19,5,47,127,17,3),
            (7,31,2376536897371173589593601))
P = Witness('P', 44112810128733740988756157, 0,
            (2,23,3,89,31,5,59,53,3,11,7,43,19,29,3,13,47,17),
            (3,530807,10158719,2726891642887))


def line(*cells: str | int) -> str:
    return ' & '.join(map(str, cells)) + r'\\'


def save(name: str, body: Iterable[str]) -> None:
    Path('rows-' + name + '.tex').write_text(''.join(row+'\n' for row in body))


def witnesses() -> None:
    all_rows = (N, Witness('N', N.value, 0, (), (2,2785400355833744285921)), Z, W, P)
    for w in all_rows:
        w.check()
    save('factors', (w.line() for w in all_rows))
    save('constants', (rf'\newcommand{{\{w.letter}val}}{{{w.value}}}'
                       for w in (N,W,Z,P)))
    save('divisors', (r',\ '.join(map(str, W.divisors)),))


def scientific(x: Decimal) -> str:
    power = x.adjusted()
    mantissa = x.scaleb(-power)
    return rf'$\ex{{{mantissa:f}}}{{{power}}}$'


def probabilities(density: Path) -> None:
    checked = [UNIT] + [r.failure for r in records(density)]
    capped = [moments(checked, k) for k in (21,111)]
    save('caps', (line(c.cap, decimals(c.mean,32), decimals(c.deviation,32))
                  for c in capped))
    selected = (1,12,13,14,16,19)
    with (density/'densities.csv').open(newline='') as f:
        table = csv.reader(f)
        next(table)
        pairs = {int(i): (Decimal(x),Decimal(y)) for i,x,y,_ in table}
    save('probabilities', (line(k, *(scientific(v) for v in pairs[k])) for k in selected))


def counted(label: int | str, *values: int) -> str:
    return line(label, *(f'{n:,}' for n in values))


def large_row(label: int | str, blocks: list[Record]) -> str:
    return counted(label, sum(r.events for r in blocks),
                   sum(r.pairs for r in blocks), sum(r.hits for r in blocks))


def high(path: Path) -> None:
    stripes = list(rows([path/'checks'/'stripes.csv']))
    if len(stripes)!=256:
        raise ValueError(len(stripes))
    totals = []
    for i in range(4):
        group = stripes[64*i:64*(i+1)]
        lo = max(i << 61, 32768)
        for r in group:
            if (r.lo,r.z,r.k)!=(lo,160000,16):
                raise ValueError(r)
            lo = r.hi
        if lo != (i+1) << 61:
            raise ValueError(group[-1])
        totals.append(large_row(i,group))
    save('high', (*totals,r'\midrule',large_row('All',stripes)))


@dataclass(frozen=True)
class Candidate:
    n: int
    success: int

    @classmethod
    def read(cls, row: list[str]) -> Candidate:
        n,k,factors,squares,*counts=row
        x=cls(int(n),int(k))
        ps=tuple(map(int,factors.split()))
        ds=tuple(map(int,squares.split()))
        if not (len(ds)==16 and 1<=x.success<=16 and len(counts)==len(Part)):
            raise ValueError(x)
        if prod(ps)!=x.n-(1<<x.success) or len(set(ps))!=len(ps):
            raise ValueError(x)
        for j,d in enumerate(ds,1):
            if j==x.success:
                if d!=0:
                    raise ValueError((x,j))
            elif d<2 or (x.n-(1<<j))%(d*d):
                raise ValueError((x,j))
        return x


def small(path: Path) -> None:
    counts=tiny()
    if set(counts)!=set(range(1,6)):
        raise ValueError(counts)
    save('initial', (counted(r'\textsf{Count}',*(counts[k] for k in range(1,6))),))
    summaries=[]
    with (path/'checks'/'totals.csv').open(newline='') as f:
        table=csv.reader(f)
        if next(table)!=['part',*(v.name for v in fields(Tally)),'distinct']:
            raise ValueError('branch schema')
        for part, row in zip(Part,table,strict=True):
            if Part(row[0])!=part:
                raise ValueError(part)
            t=Tally.parse(row[1:-1])
            summaries.append(counted(part.value,t.tuples,t.assignments,t.positions,
                                     t.emitted,int(row[-1])))
    save('small',summaries)
    with (path/'candidates.csv').open(newline='') as f:
        table=csv.reader(f)
        if next(table)!=['n','k','prime_factors_of_remainder','square_divisors_by_position',
                         *(p.value for p in Part)]:
            raise ValueError('candidate schema')
        hits=list(map(Candidate.read,table))
    if len(hits)!=10 or len({h.n for h in hits})!=len(hits):
        raise ValueError(hits)
    save('candidates',(line(a.n,a.success,b.n,b.success)
                       for a,b in zip(hits[:5],hits[5:],strict=True)))


if __name__=='__main__':
    import sys
    study=Path(sys.argv[1])
    witnesses()
    probabilities(study/'density')
    high(study/'lower'/'high')
    small(study/'lower'/'small')
