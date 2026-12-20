"""Exact triangular hits and normalized rounding effects in harmonic blocks."""
from __future__ import annotations

from math import isqrt, sqrt
from pathlib import Path
from typing import NamedTuple

from reportlab.lib.colors import Color, HexColor
from reportlab.pdfgen.canvas import Canvas

W = 438
INK = HexColor("#152B3A")
TEAL = HexColor("#166054")
RUST = HexColor("#9A381B")
GRAY = HexColor("#465F77")
EDGE = HexColor("#C0D0DA")
PALE = HexColor("#E1F1EC")
PEACH = HexColor("#F8E7DA")


class Point(NamedTuple):
    x: float
    y: float


def sheet(name: str, height: int) -> Canvas:
    folder=Path("figures")
    folder.mkdir(exist_ok=True)
    canvas=Canvas(str(folder/(name+".pdf")),pagesize=(W,height), invariant=True, pageCompression=1)
    canvas.setAuthor("Alexander Richard Towell")
    canvas.setLineCap(1)
    return canvas


def label(c: Canvas, x: float, y: float, msg: str, color: Color=GRAY,
          *, size: float=9, bold: bool=False, centered: bool=False) -> None:
    c.setFillColor(color)
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    draw=c.drawCentredString if centered else c.drawString
    draw(x,y,msg)


def line(c: Canvas, p: Point, q: Point, color: Color, width: float=0.5) -> None:
    c.setLineWidth(width)
    c.setStrokeColor(color)
    c.line(p.x,p.y,q.x,q.y)


def seed() -> None:
    c=sheet("columns",144)
    def pt(j: int, i: int) -> Point:
        return Point(37+14.25*(j-1),24+12.4*i)
    label(c,1,131,"Odd multiplier",INK,bold=True)
    label(c,165,131,"First appearance",RUST,size=8.8,bold=True)
    label(c,292,131,"Admitted again",TEAL,size=8.8,bold=True)
    for x,color in [(157,RUST),(284,TEAL)]:
        c.setFillColor(color)
        c.circle(x,134,3.2,fill=1,stroke=0)
    for i in range(8):
        x,y=pt(1,i)
        line(c,Point(x-6,y),Point(429,y),EDGE,.42)
        label(c,14,y-3,str(2*i+1),GRAY,centered=True)
        for j in range(max(1,i*(i+1)//2),29):
            x,y=pt(j,i)
            new=j==max(1,i*(i+1)//2)
            c.setFillColor(RUST if new else TEAL)
            c.circle(x,y,3.4 if new else 2.35,fill=1,stroke=0)
    for j in (1,3,6,10,15,21,28):
        x,_=pt(j,0)
        label(c,x,5,str(j),RUST,centered=True,bold=True)
    label(c,372,5,"Column j",GRAY,centered=True)
    c.showPage()
    c.save()


def size(j: int) -> int:
    return (1+isqrt(8*j+1))//2


def rounding() -> None:
    c=sheet("rounding",170)
    lo,hi=1000,1160
    def pt(k: int, r: float) -> Point:
        return Point(33+393*(k-lo)/(hi-lo),23+106*r)
    label(c,0,157,"Normalized remainder",INK,bold=True)
    label(c,164,157,"even K, first to last hit",TEAL,bold=True,size=8.7)
    label(c,317,157,"odd K, constant",RUST,bold=True,size=8.7)
    for y,txt in ((0,"0"),(1/24,"1/24"),(.5,"1/2"),(1.,"1"),(7/6,"7/6")):
        color=EDGE if y in (0,.5,1) else GRAY
        line(c,pt(lo,y),pt(hi,y),color)
        if y:
            label(c,11,pt(lo,y).y-3,txt,GRAY,size=8.6,centered=True)
    for k in range(lo,hi+1,40):
        label(c,pt(k,0).x,7,str(k),centered=True)
    total=sum(size(j) for j in range(1,lo//2))
    for k in range(lo,hi+1):
        def value(hits: int) -> float:
            return hits/sqrt(k)-k/3
        if k%2:
            c.setFillColor(RUST)
            c.circle(*pt(k,value(total)),1.62,fill=1,stroke=0)
        else:
            low=value(total+1)
            total+=size(k//2)
            high=value(total)
            line(c,pt(k,low),pt(k,high),TEAL,1.13)
    c.showPage()
    c.save()


def exponents() -> None:
    c=sheet("exponents",174)
    def pt(a: float, v: float) -> Point:
        return Point(37+184*a,25+75*v)
    label(c,0,161,"Exponent of log N",INK,bold=True)
    label(c,137,161,"Fixed center 0",TEAL,bold=True)
    label(c,258,161,"Almost every center",RUST,bold=True)
    for v in (0.,.25,.5,1.,1.5):
        line(c,pt(0,v),pt(2,v),GRAY if not v else EDGE,.6)
        label(c,13,pt(0,v).y-3,f"{v:g}",centered=True)
    for a in (0.,.5,1.,1.25,1.5,2.):
        x=pt(a,0).x
        if a in (1.25,1.5):
            c.setDash(2,2)
            line(c,pt(a,0),pt(a,1.5),GRAY,.5)
            c.setDash()
        label(c,x,8,f"{a:g}",centered=True)
    label(c,421,8,"A",INK,bold=True)
    line(c,pt(0,1.5),pt(1.25,.25),TEAL,2.5)
    line(c,pt(1.25,.25),pt(1.5,0),RUST,1.9)
    c.setDash(3,2)
    line(c,pt(1.25,.25),pt(1.5,.25),TEAL,1.7)
    line(c,pt(1.5,.25),pt(2.,0),TEAL,1.7)
    c.setDash()
    label(c,42,74,"Same exponent",GRAY,size=8.8)
    label(c,175,114,"Asymptotic",TEAL,bold=True,size=8.8)
    label(c,332,61,"Upper bound",TEAL,bold=True,size=8.8)
    label(c,156,31,"A = 5/4",INK,size=8.2)
    line(c,Point(194,34),Point(pt(1.25,0).x-3,34),GRAY)
    c.showPage()
    c.save()


if __name__ == "__main__":
    seed()
    rounding()
    exponents()
