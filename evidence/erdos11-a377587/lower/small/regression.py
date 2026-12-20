"""End-to-end tests. The published term a(15) must be found by every branch
under suitable cutoff choices, with 15 of the 16 bits marked. The interval
endpoint and direct versus progression thresholds detect boundary mistakes.
"""
import csv
from dataclasses import dataclass
from enum import Enum
from io import StringIO
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys

M=2196376850869726373
X=M//2
Z=887
PRIMES=[p for p in range(5,Z+1) if all(p%q for q in range(2,isqrt(p)+1))]


class Part(Enum):
    PAIR="A"
    TRIPLE="D"
    MIDDLE="B"
    FOUR="C4"
    FIVE="C5"


@dataclass(frozen=True)
class Test:
    branch: Part
    x: int
    y: int
    w: int
    anchors: tuple[int,...]


def shard(anchors: tuple[int,...], parts: int) -> int:
    # Select one job partition containing the desired positive control.
    key=0
    mask=2**64-1
    for p in anchors:
        key=(65537*key+PRIMES.index(p)+1)&mask
    for shift,c in ((30,0xbf58476d1ce4e5b9),(27,0x94d049bb133111eb),(31,1)):
        key=((key^(key>>shift))*c)&mask
    return key&(parts-1)


def run(binary: Path,t: Test,lo: int,hi: int,cut: int) -> set[tuple[int,int]]:
    groups=1<<29
    g=shard(t.anchors,groups)
    args=[Z,t.x,t.y,t.w,1,groups,g,g+1,cut,lo,hi]
    out=subprocess.check_output([binary,t.branch.value,*map(str,args)],text=True)
    r=list(csv.DictReader(StringIO(out)))[-1]
    return {tuple(map(int,v.split('/'))) for v in r['values'].split()}


def test(binary: Path,t: Test) -> None:
    hit=(M,2**15-1)
    stride=prod(q*q for q in t.anchors)
    # Give most residue classes 5 or 6 centres. The two scans use different
    # algorithms but must both find the control as their final possible hit.
    lo=X-5*stride
    if not 32768<=lo<X:
        raise ValueError((lo,t))
    direct=run(binary,t,lo,X+1,16)
    marked=run(binary,t,lo,X+1,4)
    if not (direct==marked and hit in direct and hit not in run(binary,t,lo,X,4)):
        raise ValueError((t,marked,direct))
    print(t.branch.name, sorted(marked))


if __name__=="__main__":
    for example in (Test(Part.PAIR,41,31,19,(887,47)),
                    Test(Part.TRIPLE,19,17,13,(47,37)),
                    Test(Part.MIDDLE,887,31,19,(887,47,37)),
                    Test(Part.FOUR,53,41,17,(37,31,29,23)),
                    Test(Part.FIVE,53,41,37,(37,31,29,23,19))):
        test(Path(sys.argv[1]).resolve(),example)
