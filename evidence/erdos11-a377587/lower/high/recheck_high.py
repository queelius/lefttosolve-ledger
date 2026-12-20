"""Recompute high-case moments on stripes and select blocks for a second sieve."""
import csv
import gzip
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys
from typing import Iterator, TextIO
from audit_high import MOD, Moments, Record, expected, rows

SPAN = 1 << 61
BLOCK = 1 << 43
STRIPE = 4096
PER = SPAN // BLOCK // STRIPE
RADIUS = 1 << 15
CUTOFF = 160000
HEADER = ['lo','hi','z','k','events','sum','pairs','hits','values']


@dataclass(frozen=True)
class Stripe:
    total: Record
    sample: Record


def sample_index(quarter: int, index: int) -> int:
    if index == 0:
        return 0
    if index == PER-1:
        return STRIPE-1
    digest=sha256(f"power-remainders H {quarter} {index}".encode()).digest()
    return int.from_bytes(digest[:4], 'big') % STRIPE


def stripe(source: Iterator[Record], quarter: int, index: int) -> Stripe:
    first = quarter*SPAN + RADIUS*(quarter == 0) + index*BLOCK*STRIPE
    stop = (quarter+1)*SPAN
    pos = first
    events = moment = pairs = 0
    draw = sample_index(quarter,index)
    for i in range(STRIPE):
        r=next(source)
        hi=min(pos+BLOCK,stop)
        if ((r.lo,r.hi,r.z,r.k,r.hits)!=(pos,hi,CUTOFF,16,0)
                or r.events<=0 or r.pairs<0 or not 0<=r.first<MOD):
            raise ValueError(r)
        events+=r.events
        moment+=r.first
        pairs+=r.pairs
        pos=hi
        if i==draw:
            sample=r
    check=expected(first,pos,CUTOFF)
    if Moments(events,moment%MOD)!=check:
        raise ValueError((quarter,index,events,moment%MOD,check))
    return Stripe(Record(first,pos,CUTOFF,16,events,moment%MOD,pairs,0,()),sample)


def encode(r: Record) -> list[int|str]:
    return [r.lo,r.hi,r.z,r.k,r.events,r.first,r.pairs,r.hits," ".join(map(str,r.values))]


def read(source: TextIO) -> Iterator[Record]:
    reader=csv.reader(source)
    if next(reader)!=HEADER:
        raise ValueError('unexpected columns')
    return map(Record.parse,reader)


def main(folder: Path, controls: Path) -> None:
    with (open('stripes.csv','w',newline='') as t,open('sample.csv','w',newline='') as s,
          open('hashes.txt','w') as h):
        a=csv.writer(t,lineterminator='\n')
        b=csv.writer(s,lineterminator='\n')
        a.writerow(HEADER)
        b.writerow(HEADER)
        for c in rows([controls/'h14.csv',controls/'h15.csv']):
            if c.hits!=1:
                raise ValueError(c)
            b.writerow(encode(c))
        for q in range(4):
            path=folder/f'high-{q}.csv.gz'
            compressed=path.read_bytes()
            raw=gzip.decompress(compressed)
            print(sha256(compressed).hexdigest(),path.name,sep='  ',file=h)
            print(sha256(raw).hexdigest(),path.stem,sep='  ',file=h)
            source=read(StringIO(raw.decode('ascii'),newline=''))
            for i in range(PER):
                x=stripe(source,q,i)
                a.writerow(encode(x.total))
                b.writerow(encode(x.sample))
            if x.total.hi!=(q+1)*SPAN or next(source,None) is not None:
                raise ValueError(path)
            print(f'quarter {q} passed {PER} independent moment comparisons',flush=True)


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
