"""Vector figures for the pentagon note. Run with Python 3.10 and ReportLab 5."""
from math import cos, sin, pi, hypot
from pathlib import Path
from typing import NamedTuple
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

class Pt(NamedTuple):
    x: float
    y: float

NAVY = HexColor("#153043")
SEA = HexColor("#006662")
RUST = HexColor("#a64224")
FAINT = HexColor("#bdd2d2")
TINT = HexColor("#edf5f4")
MUTE = HexColor("#435F6D")
W = 438

def page(name: str, height: int) -> Canvas:
    Path("figures").mkdir(exist_ok=True)
    c = Canvas(f"figures/{name}.pdf", pagesize=(W,height), invariant=1, pageCompression=1)
    c.setLineCap(1)
    c.setAuthor("Alexander Richard Towell")
    c.setTitle(name.capitalize())
    return c

def dot(c: Canvas, p: Pt, color=SEA, r: float=3.8) -> None:
    c.setFillColor(color)
    c.circle(*p,r,fill=1,stroke=0)

def text(c: Canvas, p: Pt, s: str, color=NAVY, size: float=9, bold: bool=False):
    c.setFillColor(color)
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    c.drawCentredString(*p,s)

def edge(c: Canvas, a: Pt, b: Pt, color=NAVY, lw: float=1.2, arrow: bool=False):
    c.setStrokeColor(color)
    c.setLineWidth(lw)
    c.line(*a,*b)
    if arrow:
        dx,dy=b.x-a.x,b.y-a.y
        d=hypot(dx,dy)
        dx,dy=dx/d,dy/d
        fraction = .37 if d > 150 else .58
        v,w=a.x+fraction*(b.x-a.x),a.y+fraction*(b.y-a.y)
        for s in (-1,1):
            c.line(v,w,v-5*dx+s*2.4*dy,w-5*dy-s*2.4*dx)

def case() -> None:
    c=page("components",138)
    for x1,x2 in [(0,145),(153,W)]:
        c.setFillColor(TINT)
        c.roundRect(x1,4,x2-x1,129,7,fill=1,stroke=0)
    text(c,Pt(72,116),"S",SEA,10,True)
    text(c,Pt(295,116),"T",SEA,10,True)
    a,b,d,e=centers=[Pt(x,60) for x in (111,189,263,337)]
    for i,(s,t) in enumerate(zip(centers,centers[1:])):
        edge(c,s,t,RUST if i==0 else NAVY,1.55,True)
    for h,side,xs,ys,tag in [(a,0,(43,43,43),(37,60,83),"L(u)"),
                             (e,0,(123,123,123),(80,98,116),""),
                             (e,1,(401,401,401),(37,60,83),"R(x)")]:
        for x,y in zip(xs,ys):
            u, v = (h, Pt(x,y)) if side else (Pt(x,y),h)
            edge(c,u,v,SEA,.93,True)
            dot(c,Pt(x,y),SEA,3)
        if tag:
            text(c,Pt(xs[0],18),tag,SEA,9,True)
    text(c,Pt(219,112),"predecessors of x in S",SEA,8.4,True)
    for i,(p,tag) in enumerate(zip(centers,"uvwx")):
        dot(c,p,NAVY,5)
        text(c,Pt(p.x,p.y-19),tag,NAVY,10,True)
        text(c,Pt(p.x,p.y-32),f"color {i}",MUTE,8)
    c.save()

def covers() -> None:
    c=page("extremal",123)
    for off,occ,counts in [(0,(4,1,1,4),"100 ordinary choices"),(226,(3,2,1,4),"600 exceptional choices")]:
        text(c,Pt(off+106,111),counts,NAVY,9.8,True)
        pts=[[Pt(off+23+i*55,61+(j-(n-1)/2)*19) for j in range(n)] for i,n in enumerate(occ)]
        for i in range(3):
            for j,a in enumerate(pts[i]):
                for k,b in enumerate(pts[i+1]):
                    if off and ((i==0 and (j, k) in {(0, 1), (2, 0)}) or (i==1 and j==1)): continue
                    edge(c,a,b,SEA if i!=1 else RUST,1.3)
        for i,col in enumerate(pts):
            for p in col: dot(c,p,SEA if i in {0,3} else NAVY,3.7)
            text(c,Pt(col[0].x,9),str(occ[i]),NAVY,10,True)
    edge(c,Pt(219,4),Pt(219,119),FAINT,.7)
    c.save()

def star() -> None:
    c=page("orientation",118)
    def poly(j: int, r: float) -> Pt:
        return Pt(92+r*sin(j*2*pi/5),57+r*cos(j*2*pi/5))
    for j in range(5):
        edge(c,poly(j,38),poly((j+1)%5,38),RUST if j==0 else NAVY,1.4,True)
    for j in range(5):
        dot(c,poly(j,38),NAVY)
        p=poly(j,53)
        text(c,Pt(p.x,p.y-3),str(j),NAVY,9,True)
    text(c,Pt(92,54),"pentagon",SEA,9.5,True)
    edge(c,Pt(186,4),Pt(186,114),FAINT,.65)
    a,b=Pt(277,58),Pt(349,58)
    edge(c,a,b,RUST,1.5,True)
    for s,d,x,tag in [(a,-1,217,"L(u)"),(b,1,409,"R(v)")]:
        for y in (26,47,68,89):
            p=Pt(x,y)
            edge(c,*( (s,p) if d==1 else (p,s) ),SEA,1.1,True)
            dot(c,p,SEA)
        dot(c,s,NAVY,5)
        text(c,Pt(x,6),tag,SEA,9.5,True)
    for x,txt in zip((217,277,349,409),("4","0","1","2")):
        text(c,Pt(x,106),txt,MUTE,9,True)
    text(c,Pt(277,40),"u",NAVY,10,True)
    text(c,Pt(349,40),"v",NAVY,10,True)
    c.save()

if __name__=="__main__":
    star()
    case()
    covers()
