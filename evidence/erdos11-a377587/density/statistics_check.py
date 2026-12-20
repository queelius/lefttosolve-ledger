"""Check displayed decimal roundings and give rigorous capped moments."""
from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import Iterator

from density import SCALE, LAST, Interval, UNIT, Row, weighted


class TableError(ValueError):
    pass


def nearest(text:str,value:Interval) -> bool:
    """Both endpoints lie strictly between the adjacent rounding midpoints."""
    number=Decimal(text)
    if not number.is_finite() or number<=0 or len(number.as_tuple().digits)!=18:
        return False
    center=Fraction(number)
    radius=Fraction(10)**(number.adjusted()-17)/2
    return ((center-radius)*SCALE < value.lo <= value.hi < (center+radius)*SCALE)


def records(folder:Path) -> Iterator[Row]:
    with (folder/'intervals.csv').open(newline='') as f,(folder/'densities.csv').open(newline='') as g:
        data,rounded=csv.reader(f),csv.reader(g)
        next(data)
        next(rounded)
        previous=UNIT
        for i,raw,shown in zip(range(1,LAST+1),data,rounded,strict=True):
            r,a,b,c,d,e,h=map(int,raw)
            row=Row(r,Interval(a,b),Interval(c,d),Interval(e,h))
            values=(row.failure,row.first,row.include_zero)
            if not (r==i==int(shown[0]) and all(nearest(s,w.require_positive())
                    for s,w in zip(shown[1:],values,strict=True)) and
                    row.first==previous.minus(row.failure) and
                    row.include_zero==weighted(iter([(1,previous),(1,row.failure)]),2)):
                raise TableError(r)
            yield row
            previous=row.failure


@dataclass(frozen=True)
class Moments:
    cap:int
    mean:Interval
    variance:Interval
    deviation:Interval


def moments(failures:list[Interval],cap:int) -> Moments:
    if not 1<=cap<=len(failures):
        raise ValueError(cap)
    mean=weighted((1,x) for x in failures[:cap])
    second=weighted((2*i+1,x) for i,x in enumerate(failures[:cap]))
    variance=second.minus(mean.product(mean))
    deviation=Interval(isqrt(variance.lo*SCALE),isqrt(variance.hi*SCALE)+1)
    return Moments(cap,mean,variance,deviation)


def decimals(v:Interval,digits:int=40) -> str:
    """Decimal truncation shared by both endpoints, using integer arithmetic."""
    numerator=10**digits
    if (v.lo*numerator)//SCALE!=(v.hi*numerator)//SCALE:
        raise TableError(v)
    n,f=divmod((v.lo*numerator)//SCALE,numerator)
    return f'{n}.{f:0{digits}d}'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    args=parser.parse_args()
    failures=[UNIT]+[row.failure for row in records(args.folder)]
    for k in (21,111):
        block=moments(failures,k)
        print(k,decimals(block.mean),decimals(block.variance),decimals(block.deviation))
