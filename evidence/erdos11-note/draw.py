"""Verified data and vector graphics for Waiting for a squarefree remainder."""
from __future__ import annotations

import csv
from dataclasses import dataclass
from decimal import Decimal
from enum import Enum
from itertools import pairwise
from math import log10
from pathlib import Path
from typing import Sequence

from reportlab.lib.colors import Color, HexColor, white
from reportlab.pdfgen.canvas import Canvas

from paperdata import N

W = 438
INK = HexColor('#172E44')
BLUE = HexColor('#2444A4')
RUST = HexColor('#A23F1B')
GRAY = HexColor('#516478')
FAINT = HexColor('#CFD7E1')
PALE = HexColor('#E6EEFB')
OCHRE = HexColor('#FFE6CF')


class Alignment(Enum):
    LEFT = 1
    MID = 2
    RIGHT = 3


def page(name: str, height: int) -> Canvas:
    Path('figures').mkdir(exist_ok=True)
    c = Canvas(f'figures/{name}.pdf', pagesize=(W, height), invariant=1, pageCompression=1)
    c.setAuthor('Alexander Richard Towell')
    c.setTitle(name.capitalize())
    c.setLineJoin(1)
    c.setLineCap(1)
    return c


def text(c: Canvas, x: float, y: float, label: str, color: Color = INK,
         size: float = 9, bold: bool = False, align: Alignment = Alignment.MID) -> None:
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    c.setFillColor(color)
    methods = {Alignment.LEFT:c.drawString, Alignment.MID:c.drawCentredString,
               Alignment.RIGHT:c.drawRightString}
    methods[align](x, y, label)


def strip() -> None:
    N.check()
    divisors = N.divisors
    c = page('witness', 55)
    text(c, 0, 38, 'Exponent', GRAY, 8.5, True, Alignment.LEFT)
    text(c, 0, 14, 'Prime', GRAY, 8.5, True, Alignment.LEFT)
    width = (W-49) / 18
    for i, p in enumerate((*divisors, None)):
        x = 49 + width*i
        text(c, x+width/2, 38, str(i+1), INK, 9)
        c.setFillColor(BLUE if p is None else OCHRE if p==3 else PALE)
        c.roundRect(x+0.8, 6, width-1.6, 23, 2, fill=1, stroke=0)
        if p is None:
            text(c, x+width/2, 14, 'SF', white, 8, True)
        else:
            text(c, x+width/2, 14, str(p), RUST if p==3 else INK, 9, True)
    c.save()


@dataclass(frozen=True)
class Point:
    x: int
    y: float


def data() -> tuple[list[Point], list[Point], list[Point]]:
    depths, increments, fluctuations = [], [], []
    with Path('densities.csv').open(newline='') as f:
        rows = csv.reader(f)
        if next(rows)!=['length','failure_1_to_r','first_at_r','failure_0_to_r_minus_one']:
            raise ValueError('density columns')
        last = 1.0
        for i, (length, fail, first, zero) in enumerate(rows, 1):
            v = float(Decimal(fail))
            if int(length)!=i or not v < last or min(Decimal(first), Decimal(zero))<=0:
                raise ValueError(i)
            depths.append(Point(i, -log10(v)))
            increments.append(Point(i, log10(last/v)))
            last = v
    with Path('fluctuations.csv').open(newline='') as f:
        rows = csv.reader(f)
        if next(rows)!=['r','lower_times_10^18','upper_times_10^18']:
            raise ValueError('variance columns')
        for i, (index, lower, upper) in enumerate(rows, 1):
            if i != int(index) or not 0 <= int(upper)-int(lower) <= 12_000_000:
                raise ValueError(i)
            fluctuations.append(Point(i,(int(lower)+int(upper))/(2*10**18)))
    if len(depths)!=110 or len(fluctuations)!=110:
        raise ValueError('table length')
    return depths, increments, fluctuations


@dataclass(frozen=True)
class Plot:
    title: str
    series: Sequence[Point]
    maximum: float
    ticks: Sequence[float]
    guides: Sequence[int] = ()

    def draw(self, c: Canvas, base: float, height: float) -> None:
        def x(i: int) -> float:
            return 26 + 401*(i-1)/109

        def y(v: float) -> float:
            return base + height*v/self.maximum

        text(c, 0, y(self.maximum)+11, self.title, INK, 9.4, True, Alignment.LEFT)
        for v in self.ticks:
            c.setStrokeColor(FAINT)
            c.setLineWidth(0.5)
            c.line(x(1), y(v), x(110), y(v))
            text(c, 21, y(v)-2.8, f'{v:g}', GRAY, 8.3, False, Alignment.RIGHT)
        for i in (1,10,20,30,40,50,60,70,80,90,100,110):
            text(c, x(i), base-13, str(i), GRAY, 8.2)
        for i in self.guides:
            c.setStrokeColor(OCHRE)
            c.setLineWidth(3.3)
            c.line(x(i), y(0), x(i), y(self.maximum))
        c.setLineWidth(1.45)
        c.setStrokeColor(BLUE)
        for a,b in pairwise(self.series):
            if max(a.y,b.y) > self.maximum:
                raise ValueError((self.title, a, b))
            c.line(x(a.x), y(a.y), x(b.x), y(b.y))
        for a in self.series:
            if a.x in self.guides:
                c.setFillColor(RUST)
                c.circle(x(a.x), y(a.y), 2.5, stroke=0, fill=1)


def plots() -> None:
    d, v, f = data()
    c = page('frequencies', 251)
    Plot('Decimal orders of magnitude of the reciprocal failure probability',
         d, 210, (0, 50, 100, 150, 200)).draw(c, 145, 83)
    Plot('Additional decimal orders gained at each step',
         v, 3.5, (0, 1, 2, 3), (7, 13, 19, 25, 31, 37)).draw(c, 18, 83)
    c.save()
    c = page('deviations', 150)
    Plot('Mean squared deviation of the count from its limiting trend',
         f, 1.8, (0, .4, .8, 1.2, 1.6), tuple(range(6,111,6))).draw(c, 18, 106)
    c.save()


if __name__=='__main__':
    strip()
    plots()
