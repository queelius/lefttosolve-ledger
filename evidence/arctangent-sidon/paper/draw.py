"""Vector figures for the arctangent paper, using only the defining sums."""
from __future__ import annotations

from itertools import accumulate, pairwise
from math import atan, log, pi
from pathlib import Path
from typing import NamedTuple

from reportlab.lib.colors import Color, HexColor
from reportlab.pdfgen.canvas import Canvas

W = 438
INK = HexColor("#142C42")
TEAL = HexColor("#00665D")
RUST = HexColor("#A13B19")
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


def poles() -> None:
    c=sheet("phase",134)
    nmax=512
    def pos(n: int, y: float) -> Point:
        return Point(20+397*log(n)/log(nmax),17+22.5*y)
    label(c,1,122,"Reciprocal angle in units of 90 degrees",INK,bold=True)
    label(c,307,122,"Index on a log scale",GRAY,size=8.6)
    for j in range(1,5):
        line(c,pos(1,j),pos(nmax,j),EDGE,0.55)
        label(c,5,pos(1,j).y-3,str(j),RUST,bold=True)
    line(c,pos(1,0),pos(nmax,0),GRAY)
    for n in (1,2,4,8,16,32,64,128,256,512):
        x=pos(n,0).x
        line(c,Point(x,17),Point(x,14),GRAY)
        label(c,x,2,str(n),centered=True)
    values=list(accumulate(2*atan(1/j)/pi for j in range(1,nmax+1)))
    for n,(x,y) in enumerate(pairwise(values),1):
        line(c,pos(n,x),pos(n+1,y),TEAL,1.35)
    for n,y in enumerate(values,1):
        if n<32:
            c.setFillColor(TEAL)
            c.circle(*pos(n,y),1.65 if n<=8 else 1.05,fill=1,stroke=0)
    for j in range(1,5):
        n=next((n for n,x in enumerate(values,1) if x>=j),None)
        if n is not None:
            c.setFillColor(RUST)
            c.circle(*pos(n,values[n-1]),2.55,fill=1,stroke=0)
            label(c,pos(n,j).x+4,pos(n,j).y-10,str(n),RUST,size=8.6,bold=True)
    c.showPage()
    c.save()


def triangle() -> None:
    c=sheet("residues",148)
    def pt(x: float, y: float) -> Point:
        return Point(26+180*x,22+97*y)
    for top in (0.,1.):
        p=c.beginPath()
        p.moveTo(*pt(0,top))
        p.lineTo(*pt(1,top))
        p.lineTo(*pt(.5,.5))
        p.close()
        c.setFillColor(PALE if top==0 else PEACH)
        c.drawPath(p,fill=1,stroke=0)
    for v in (0.,.5,1.):
        line(c,pt(0,v),pt(1,v),EDGE)
        line(c,pt(v,0),pt(v,1),EDGE)
        num={0.:"0",.5:"0.5",1.:"1"}[v]
        label(c,pt(v,0).x,8,num,size=8,centered=True)
        label(c,4,pt(0,v).y-3,num,size=8)
    line(c,pt(0,0),pt(1,1),INK,1)
    line(c,pt(0,1),pt(1,0),INK,1)
    line(c,pt(.28,.28),pt(.72,.28),TEAL,2.4)
    label(c,116,34,"neither",TEAL,bold=True,centered=True,size=8.5)
    label(c,116,103,"both",RUST,bold=True,centered=True,size=8.5)
    for u in (.12,.88):
        label(c,pt(u,.5).x,67,"one",GRAY,centered=True,size=8.5)
    label(c,24,131,"Final partial period",INK,bold=True,size=9.4)
    label(c,170,131,"s",INK,bold=True)
    line(c,Point(181,127),Point(181,140),INK)
    line(c,Point(181,140),Point(178,136),INK)
    line(c,Point(181,140),Point(184,136),INK)
    label(c,162,8,"root r/p",GRAY,size=8.3,centered=True)
    def curve(t: float) -> Point:
        return Point(248+173*t,22+97*abs(1-2*t))
    label(c,248,131,"Proportion lost at each s",INK,bold=True,size=9.4)
    for j in (0,.5,1):
        x=curve(j).x
        h=22+97*j
        line(c,Point(248,h),Point(421,h),EDGE)
        line(c,Point(x,22),Point(x,119),EDGE)
        label(c,x,8,str(j),centered=True,size=8)
        label(c,227,h-3,str(j),size=8)
    line(c,curve(0),curve(.5),TEAL,1.6)
    line(c,curve(.5),curve(1),RUST,1.6)
    c.setFillColor(TEAL)
    c.circle(*curve(.28),2.5,fill=1,stroke=0)
    label(c,curve(.28).x-15,curve(.28).y-12,"0.44",TEAL,centered=True,bold=True,size=8)
    label(c,383,8,"s",GRAY,size=9,centered=True)
    c.showPage()
    c.save()


if __name__=="__main__":
    poles()
    triangle()
