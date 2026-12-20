"""Independent coverage checks for the five small-square branches.

This program reads their per-shard ledgers. To check the progression moments
against a second enumeration, supply the output from crt_audit.cpp.
"""
from __future__ import annotations

import argparse
import csv
import math
from collections import Counter
from dataclasses import dataclass, fields
from enum import Enum
from pathlib import Path
from typing import Sequence


class Part(Enum):
    PAIR = 'A'
    TRIPLE = 'D'
    MIDDLE = 'B'
    FOUR = 'C4'
    FIVE = 'C5'

    @property
    def shards(self) -> int:
        return {Part.PAIR:64, Part.TRIPLE:16, Part.MIDDLE:16, Part.FOUR:8, Part.FIVE:16}[self]

    @property
    def depth(self) -> int:
        return {Part.PAIR:2, Part.TRIPLE:2, Part.MIDDLE:3, Part.FOUR:4, Part.FIVE:5}[self]


class CoverageError(ValueError):
    """Inconsistent domain, moment or witness."""


LO, HI, POWERS = 2**15, 2**63, 16
W, Y, X, Z = 41, 113, 1800, 160000
MASK = 2**64 - 1


def primes(bound: int) -> list[int]:
    # Independent full array, beginning with the multiples of two.
    flags = bytearray([1]) * (bound+1)
    flags[:2] = b'\0\0'
    for p in range(2, math.isqrt(bound)+1):
        if flags[p]:
            flags[p*p::p] = bytes((bound-p*p)//p+1)
    return [p for p, value in enumerate(flags) if value]


PRIMES = primes(Z)
NW, NY, NX, NZ = (sum(5 <= p <= bound for p in PRIMES) for bound in (W,Y,X,Z))


def number_of_rows(part: Part) -> int:
    if part in (Part.PAIR, Part.TRIPLE):
        return NZ
    return NX if part == Part.MIDDLE else NY


def supports(part: Part, i: int) -> int:
    """Count eligible sets of anchor primes whose largest prime has index i."""
    if part == Part.PAIR:
        return max(0, i-NX)
    if part == Part.TRIPLE:
        # An anchor pair in one class must leave one smaller class member.
        return max(0, (i-NX)//3 - 1)
    if part == Part.MIDDLE:
        return math.comb(max(0, i-NY), 2)
    if part == Part.FOUR:
        return math.comb(max(0, i-NW), 3)
    # Five anchors start after four omitted primes. At least two of them,
    # including the fourth largest, come from the NW primes up to W.
    return sum(math.comb(min(NW-4,i-4), j) * math.comb(max(0,i-NW), 4-j)
               for j in range(2,5)) if i>=4 else 0


@dataclass(frozen=True, order=True)
class Candidate:
    n: int
    mask: int

    @classmethod
    def parse(cls, entry: str) -> Candidate:
        n, mask = map(int, entry.split('/'))
        if not (n % 2 and LO <= n//2 < HI and 0 <= mask < 2**POWERS and mask.bit_count()>=15):
            raise CoverageError((n,mask))
        return cls(n,mask)

    def missing(self) -> int | None:
        return (self.mask ^ (2**POWERS-1)).bit_length() or None

    def check(self) -> None:
        actual = sum(1 << k for k in range(POWERS) if any(
            (self.n-(2 << k))%(p*p)==0 for p in PRIMES[1:]
        ))
        if self.mask != actual:
            raise CoverageError((self,actual))


@dataclass(frozen=True)
class Tally:
    tuples: int
    assignments: int
    nonempty: int
    positions: int
    sumfirst: int
    direct: int
    roots: int
    flagged: int
    checked: int
    emitted: int

    @classmethod
    def total(cls, entries: Sequence[Tally]) -> Tally:
        sums = [sum(getattr(t, f.name) for t in entries) for f in fields(cls)]
        sums[4] &= MASK
        return cls(*sums)

    @classmethod
    def parse(cls, entries: Sequence[str]) -> Tally:
        values = tuple(map(int, entries))
        if not all(0 <= x <= MASK for x in values):
            raise CoverageError(values)
        t = cls(*values)
        if not (t.tuples <= t.assignments and t.nonempty <= min(t.assignments,t.positions)
                and t.emitted <= t.checked <= t.flagged <= t.positions and t.direct <= t.positions):
            raise CoverageError(t)
        return t

    def moments(self) -> tuple[int,...]:
        return (self.tuples,self.assignments,self.nonempty,self.positions,self.sumfirst,self.direct)


@dataclass(frozen=True)
class Sample:
    part: Part
    shard: int
    maximum: int
    tally: Tally
    hits: Counter[Candidate]


def sample_rows(path: Path) -> list[Sample]:
    result: list[Sample] = []
    with path.open(newline='') as stream:
        data=csv.reader(stream)
        if next(data) != ['part','shard','maximum',*(f.name for f in fields(Tally)),'values']:
            raise CoverageError(path)
        for row in data:
            if len(row)!=14:
                raise CoverageError(row)
            part=Part(row[0])
            shard,maximum=map(int,row[1:3])
            if not 0<=shard<part.shards or not 0<=maximum<number_of_rows(part):
                raise CoverageError(row)
            t=Tally.parse(row[3:13])
            hits=Counter(map(Candidate.parse,row[13].split()))
            if hits.total()!=t.emitted or not t.positions:
                raise CoverageError(row)
            result.append(Sample(part,shard,maximum,t,hits))
    if len(result)!=len({(s.part,s.shard,s.maximum) for s in result}):
        raise CoverageError(path)
    return result


@dataclass(frozen=True)
class Report:
    tallies: tuple[Tally,...]
    hits: Counter[Candidate]
    shards: tuple[Tally,...] = ()


def read(path: Path, size: int, samples: Sequence[Sample]) -> Report:
    expected = {s.maximum:s for s in samples}
    rows: list[Tally] = []
    candidates: Counter[Candidate] = Counter()
    with path.open(newline='') as stream:
        data = csv.reader(stream)
        if next(data) != ['maximum', *(f.name for f in fields(Tally)), 'values']:
            raise CoverageError(path)
        for i,row in enumerate(data):
            if len(row) != 12 or int(row[0])!=i or i>size:
                raise CoverageError((path,i))
            t = Tally.parse(row[1:11])
            hits = Counter(map(Candidate.parse,row[11].split()))
            if hits.total()!=t.emitted:
                raise CoverageError((path,i,t))
            if i in expected and (hits!=expected[i].hits or t!=expected[i].tally):
                raise CoverageError((path,i,expected[i],t,hits))
            if i<size:
                candidates.update(hits)
            elif (hits!=candidates or t!=Tally.total(rows)):
                raise CoverageError((path,'sum'))
            rows.append(t)
    if len(rows)!=size+1:
        raise CoverageError((path,len(rows)))
    return Report(tuple(rows),candidates)


def audit(folder: Path, part: Part, second: Path | None = None,
          samples: Sequence[Sample] = ()) -> Report:
    size = number_of_rows(part)
    paths = [folder / f'{part.value}-{index}.csv' for index in range(part.shards)]
    if set(paths) != set(folder.glob(f'{part.value}-*.csv')):
        raise CoverageError((part, 'shards'))
    inputs = [read(p,size,[s for s in samples if s.shard==i]) for i,p in enumerate(paths)]
    counts = tuple(Tally.total([r.tallies[i] for r in inputs]) for i in range(size+1))
    for i,c in enumerate(counts[:-1]):
        expected = supports(part,i)
        if c.tuples!=expected or c.assignments!=math.perm(POWERS,part.depth)*expected:
            raise CoverageError((part,i,c,expected))
    if Tally.total(counts[:-1])!=counts[-1]:
        raise CoverageError(part)
    hits = sum((r.hits for r in inputs),Counter())
    for candidate in hits:
        candidate.check()
    if second:
        with second.open(newline='') as stream:
            data = csv.reader(stream)
            if next(data)!=['maximum','tuples','assignments','nonempty','positions','sumfirst','direct']:
                raise CoverageError(second)
            for i,(row,t) in enumerate(zip(data,counts,strict=True)):
                if tuple(map(int,row))!=(i,*t.moments()):
                    raise CoverageError((second,i,row,t))
    return Report(counts,hits,tuple(r.tallies[-1] for r in inputs))


def verify_repetition_bound() -> None:
    # Repeating p >= 5 forces p^2 | 2^d-1 for d=1,...,15.
    for d in range(1,POWERS):
        odd = (1<<d)-1
        for p in PRIMES[2:]:
            if p*p>odd:
                break
            if odd%(p*p)==0:
                raise CoverageError((p,d))
    hist = Counter(pow(2,d,9) for d in range(1,POWERS+1))
    if max(hist.values())!=3:
        raise CoverageError(hist)


def tiny() -> Counter[int]:
    """All odd n from 3 through 65535. Require a positive remainder."""
    sf = bytearray([1])*(2*LO)
    for q in range(2, math.isqrt(2*LO-1)+1):
        sf[::q*q] = bytes((len(sf)-1)//(q*q)+1)
    found: Counter[int] = Counter()
    for n in range(3,2*LO,2):
        for k in range(1,POWERS+1):
            r = n - (1<<k)
            if r>0 and sf[r]:
                found[k] += 1
                break
        else:
            raise CoverageError(n)
    if found.total()!=LO-1:
        raise CoverageError(found)
    return found


def summarize(path:Path, reports:dict[Part,Report], samples:list[Sample]) -> None:
    path.mkdir(parents=True,exist_ok=True)
    names=[f.name for f in fields(Tally)]
    def values(t:Tally) -> tuple[int,...]:
        return (t.tuples,t.assignments,t.nonempty,t.positions,t.sumfirst,t.direct,t.roots,
                t.flagged,t.checked,t.emitted)
    with (path/'shards.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['part','shard',*names])
        for part,r in reports.items():
            for i,t in enumerate(r.shards):
                out.writerow([part.value,i,*values(t)])
    with (path/'totals.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['part',*names,'distinct'])
        for part,r in reports.items():
            out.writerow([part.value,*values(r.tallies[-1]),len(r.hits)])
    with (path/'sample-totals.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['part','samples',*names])
        for part in reports:
            rows=[s.tally for s in samples if s.part==part]
            out.writerow([part.value,len(rows),*values(Tally.total(rows))])


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path,nargs='?')
    parser.add_argument('--part',type=Part,action='append')
    parser.add_argument('--moments',type=Path)
    parser.add_argument('--sample',type=Path)
    parser.add_argument('--summary',type=Path)
    parser.add_argument('--initial',action='store_true')
    args=parser.parse_args()
    verify_repetition_bound()
    print('Initial interval',sorted(tiny().items()))
    if args.initial:
        return
    if args.folder is None:
        parser.error('missing shard directory')
    reports:dict[Part,Report]={}
    samples=sample_rows(args.sample) if args.sample else []
    for part in args.part or list(Part):
        path=None if args.moments is None else args.moments/f'{part.value}.csv'
        selected=[s for s in samples if s.part==part]
        if args.sample and not selected:
            raise CoverageError(part)
        r=audit(args.folder,part,path,selected)
        reports[part]=r
        print(part.value,r.tallies[-1],flush=True)
        for c in sorted(r.hits):
            print(c.n,c.mask,c.missing(),r.hits[c])
    if args.summary:
        summarize(args.summary,reports,samples)


if __name__=='__main__':
    main()
