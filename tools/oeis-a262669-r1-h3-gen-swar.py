#!/usr/bin/env python3
"""Generate standalone BT_swar_all.lean (no Mathlib) benchmarking FULL [246, 9000) with W=36 SWAR sumPack!"""
import json
from pathlib import Path

BASE = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/a262669")
sched = json.load(open(BASE / "opt_sched_swar.json"))

header = """structure Vec10 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α

def Vec10.get {α : Type} (v : Vec10 α) (i : Nat) : α :=
  match i with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4
  | 5 => v.v5 | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | _ => v.v9

def SCALE : Nat := 1000000000

def findSpf (k : Nat) : Nat :=
  if k % 2 == 0 then 2 else if k % 3 == 0 then 3 else if k % 5 == 0 then 5
  else if k % 7 == 0 then 7 else if k % 11 == 0 then 11 else if k % 13 == 0 then 13
  else if k % 17 == 0 then 17 else if k % 19 == 0 then 19 else if k % 23 == 0 then 23
  else if k % 29 == 0 then 29 else if k % 31 == 0 then 31 else if k % 37 == 0 then 37
  else if k % 41 == 0 then 41 else if k % 43 == 0 then 43 else if k % 47 == 0 then 47
  else if k % 53 == 0 then 53 else if k % 59 == 0 then 59 else if k % 61 == 0 then 61
  else if k % 67 == 0 then 67 else if k % 71 == 0 then 71 else if k % 73 == 0 then 73
  else if k % 79 == 0 then 79 else if k % 83 == 0 then 83 else if k % 89 == 0 then 89
  else if k % 97 == 0 then 97 else k

def phiMuRec : Nat → Nat → Nat
  | _, 0 => 0
  | _, 1 => 5
  | 0, _ => 0
  | fuel + 1, k =>
    let p := findSpf k
    if p == k then (k - 1) * 4 + 2
    else
      let q := k / p
      let cq := phiMuRec fuel q
      let phq := cq / 4
      let tq := cq % 4
      if q % p == 0 then (p * phq) * 4
      else ((p - 1) * phq) * 4 + (if tq == 0 then 0 else 3 - tq)

def muOf (k : Nat) : Int :=
  let t := phiMuRec 14 k % 4
  if t == 1 then 1 else if t == 2 then -1 else 0

structure NRow where
  tot : Nat
  pcp : Nat
  pcm : Nat
  p2pLo : Nat
  p2pHi : Nat
  p2mLo : Nat
  p2mHi : Nat
  pspLo : Nat
  pspHi : Nat
  psmLo : Nat
  psmHi : Nat

def NRow.zero : NRow := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def NRow.add (a b : NRow) : NRow :=
  ⟨a.tot + b.tot, a.pcp + b.pcp, a.pcm + b.pcm,
   a.p2pLo + b.p2pLo, a.p2pHi + b.p2pHi,
   a.p2mLo + b.p2mLo, a.p2mHi + b.p2mHi,
   a.pspLo + b.pspLo, a.pspHi + b.pspHi,
   a.psmLo + b.psmLo, a.psmHi + b.psmHi⟩

def leafRow (k : Nat) : NRow :=
  if k == 0 then NRow.zero
  else
    let c := phiMuRec 14 k
    let ph := c / 4; let tag := c % 4
    if tag == 1 then
      let q2 := SCALE / (k * k); let r2 := SCALE % (k * k)
      let q1 := SCALE / k; let r1 := SCALE % k
      ⟨ph, 1, 0, q2, q2 + (if r2 == 0 then 0 else 1), 0, 0,
       q1, q1 + (if r1 == 0 then 0 else 1), 0, 0⟩
    else if tag == 2 then
      let q2 := SCALE / (k * k); let r2 := SCALE % (k * k)
      let q1 := SCALE / k; let r1 := SCALE % k
      ⟨ph, 0, 1, 0, 0, q2, q2 + (if r2 == 0 then 0 else 1),
       0, 0, q1, q1 + (if r1 == 0 then 0 else 1)⟩
    else ⟨ph, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

structure Node1 where
  p : Vec10 NRow

def makeNode1 (base : Nat) : Node1 :=
  let a0 := leafRow base; let a1 := a0.add (leafRow (base + 1))
  let a2 := a1.add (leafRow (base + 2)); let a3 := a2.add (leafRow (base + 3))
  let a4 := a3.add (leafRow (base + 4)); let a5 := a4.add (leafRow (base + 5))
  let a6 := a5.add (leafRow (base + 6)); let a7 := a6.add (leafRow (base + 7))
  let a8 := a7.add (leafRow (base + 8)); let a9 := a8.add (leafRow (base + 9))
  ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

structure Node2 where
  ch : Vec10 Node1
  p : Vec10 NRow

def makeNode2 (base : Nat) : Node2 :=
  let c0 := makeNode1 base; let c1 := makeNode1 (base + 10); let c2 := makeNode1 (base + 20)
  let c3 := makeNode1 (base + 30); let c4 := makeNode1 (base + 40); let c5 := makeNode1 (base + 50)
  let c6 := makeNode1 (base + 60); let c7 := makeNode1 (base + 70); let c8 := makeNode1 (base + 80)
  let c9 := makeNode1 (base + 90)
  let a0 := c0.p.v9; let a1 := a0.add c1.p.v9; let a2 := a1.add c2.p.v9
  let a3 := a2.add c3.p.v9; let a4 := a3.add c4.p.v9; let a5 := a4.add c5.p.v9
  let a6 := a5.add c6.p.v9; let a7 := a6.add c7.p.v9; let a8 := a7.add c8.p.v9
  let a9 := a8.add c9.p.v9
  ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

structure Node3 where
  ch : Vec10 Node2
  p : Vec10 NRow

def makeNode3 (base : Nat) : Node3 :=
  let c0 := makeNode2 base; let c1 := makeNode2 (base + 100); let c2 := makeNode2 (base + 200)
  let c3 := makeNode2 (base + 300); let c4 := makeNode2 (base + 400); let c5 := makeNode2 (base + 500)
  let c6 := makeNode2 (base + 600); let c7 := makeNode2 (base + 700); let c8 := makeNode2 (base + 800)
  let c9 := makeNode2 (base + 900)
  let a0 := c0.p.v9; let a1 := a0.add c1.p.v9; let a2 := a1.add c2.p.v9
  let a3 := a2.add c3.p.v9; let a4 := a3.add c4.p.v9; let a5 := a4.add c5.p.v9
  let a6 := a5.add c6.p.v9; let a7 := a6.add c7.p.v9; let a8 := a7.add c8.p.v9
  let a9 := a8.add c9.p.v9
  ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

structure Node4 where
  ch : Vec10 Node3
  p : Vec10 NRow

def makeNode4 : Node4 :=
  let c0 := makeNode3 0; let c1 := makeNode3 1000; let c2 := makeNode3 2000
  let c3 := makeNode3 3000; let c4 := makeNode3 4000; let c5 := makeNode3 5000
  let c6 := makeNode3 6000; let c7 := makeNode3 7000; let c8 := makeNode3 8000
  let a0 := c0.p.v9; let a1 := a0.add c1.p.v9; let a2 := a1.add c2.p.v9
  let a3 := a2.add c3.p.v9; let a4 := a3.add c4.p.v9; let a5 := a4.add c5.p.v9
  let a6 := a5.add c6.p.v9; let a7 := a6.add c7.p.v9; let a8 := a7.add c8.p.v9
  ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c0⟩, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a8⟩⟩

def Node4.prefixTot (t : Node4) (k : Nat) : Nat :=
  let d3 := k / 1000; let d2 := (k / 100) % 10; let d1 := (k / 10) % 10; let d0 := k % 10
  let n3 := Vec10.get t.ch d3; let n2 := Vec10.get n3.ch d2; let n1 := Vec10.get n2.ch d1
  (Vec10.get n1.p d0).tot +
  (if d1 == 0 then 0 else (Vec10.get n2.p (d1 - 1)).tot) +
  (if d2 == 0 then 0 else (Vec10.get n3.p (d2 - 1)).tot) +
  (if d3 == 0 then 0 else (Vec10.get t.p (d3 - 1)).tot)

def Node4.prefixPcp (t : Node4) (k : Nat) : Nat :=
  let d3 := k / 1000; let d2 := (k / 100) % 10; let d1 := (k / 10) % 10; let d0 := k % 10
  let n3 := Vec10.get t.ch d3; let n2 := Vec10.get n3.ch d2; let n1 := Vec10.get n2.ch d1
  (Vec10.get n1.p d0).pcp +
  (if d1 == 0 then 0 else (Vec10.get n2.p (d1 - 1)).pcp) +
  (if d2 == 0 then 0 else (Vec10.get n3.p (d2 - 1)).pcp) +
  (if d3 == 0 then 0 else (Vec10.get t.p (d3 - 1)).pcp)

def Node4.prefixPcm (t : Node4) (k : Nat) : Nat :=
  let d3 := k / 1000; let d2 := (k / 100) % 10; let d1 := (k / 10) % 10; let d0 := k % 10
  let n3 := Vec10.get t.ch d3; let n2 := Vec10.get n3.ch d2; let n1 := Vec10.get n2.ch d1
  (Vec10.get n1.p d0).pcm +
  (if d1 == 0 then 0 else (Vec10.get n2.p (d1 - 1)).pcm) +
  (if d2 == 0 then 0 else (Vec10.get n3.p (d2 - 1)).pcm) +
  (if d3 == 0 then 0 else (Vec10.get t.p (d3 - 1)).pcm)

def Node4.prefixMert (t : Node4) (k : Nat) : Int :=
  let d3 := k / 1000; let d2 := (k / 100) % 10; let d1 := (k / 10) % 10; let d0 := k % 10
  let n3 := Vec10.get t.ch d3; let n2 := Vec10.get n3.ch d2; let n1 := Vec10.get n2.ch d1
  let r0 := Vec10.get n1.p d0
  let cp := r0.pcp +
    (if d1 == 0 then 0 else (Vec10.get n2.p (d1 - 1)).pcp) +
    (if d2 == 0 then 0 else (Vec10.get n3.p (d2 - 1)).pcp) +
    (if d3 == 0 then 0 else (Vec10.get t.p (d3 - 1)).pcp)
  let cm := r0.pcm +
    (if d1 == 0 then 0 else (Vec10.get n2.p (d1 - 1)).pcm) +
    (if d2 == 0 then 0 else (Vec10.get n3.p (d2 - 1)).pcm) +
    (if d3 == 0 then 0 else (Vec10.get t.p (d3 - 1)).pcm)
  (cp : Int) - (cm : Int)

def Node4.prefixRow (t : Node4) (k : Nat) : NRow :=
  let d3 := k / 1000; let d2 := (k / 100) % 10; let d1 := (k / 10) % 10; let d0 := k % 10
  let n3 := Vec10.get t.ch d3; let n2 := Vec10.get n3.ch d2; let n1 := Vec10.get n2.ch d1
  let r0 := Vec10.get n1.p d0
  let r1 := if d1 == 0 then r0 else (Vec10.get n2.p (d1 - 1)).add r0
  let r2 := if d2 == 0 then r1 else (Vec10.get n3.p (d2 - 1)).add r1
  if d3 == 0 then r2 else (Vec10.get t.p (d3 - 1)).add r2

def segTable : Node4 := makeNode4

-- SWAR W=36, B=64 exact packed reciprocal table for x in 0..2500 (binary tree builder, depth 12)
def TWO36 : Nat := 68719476736
def TWO28 : Nat := 268435456
def TWO64 : Nat := 18446744073709551616

def packRecipRange : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, _, 0 => 0
  | _, a, 1 => if a == 0 then 0 else TWO36 / a + 1
  | fuel + 1, a, len =>
    let h := len / 2
    let lo := packRecipRange fuel a h
    let hi := packRecipRange fuel (a + h) (len - h)
    lo + hi * (1 <<< (64 * h))

def recipPack : Nat := packRecipRange 13 0 2500

def sumDivSwar (P C a k : Nat) : Nat :=
  if k == 0 then 0
  else if k == 1 then C / a
  else if k == 2 then C / a + C / (a + 1)
  else if k == 3 then C / a + C / (a + 1) + C / (a + 2)
  else if k == 4 then C / a + C / (a + 1) + C / (a + 2) + C / (a + 3)
  else
    let ones := ((1 <<< (64 * k)) - 1) / (TWO64 - 1)
    let Psub := (P >>> (64 * a)) % (1 <<< (64 * k))
    let M := C * Psub
    let H := Nat.land (M >>> 36) (ones * (TWO28 - 1))
    ((H * ones) >>> (64 * (k - 1))) % TWO28

def newtonStep (target x : Nat) : Nat :=
  if x == 0 then 0 else (x + target / x) / 2

def fastSqrt4 (target guess : Nat) : Nat :=
  if target == 0 then 0
  else
    let x0 := if guess == 0 then 1 else guess
    let x1 := newtonStep target x0
    let x2 := newtonStep target x1
    let x3 := newtonStep target x2
    let x4 := newtonStep target x3
    if x4 * x4 > target then x4 - 1
    else if (x4 + 1) * (x4 + 1) <= target then x4 + 1
    else x4

def fastSqrt2 (target guess : Nat) : Nat :=
  if target == 0 then 0
  else
    let x0 := if guess == 0 then 1 else guess
    let x1 := newtonStep target x0
    let x2 := newtonStep target x1
    if x2 * x2 > target then x2 - 1
    else if (x2 + 1) * (x2 + 1) <= target then x2 + 1
    else x2

def smallSqrt (C : Nat) : Nat :=
  if C < 16 then
    if C < 4 then if C == 0 then 0 else 1
    else if C < 9 then 2 else 3
  else if C < 64 then
    if C < 25 then 4 else if C < 36 then 5 else if C < 49 then 6 else 7
  else
    if C < 81 then 8 else if C < 100 then 9 else if C < 121 then 10
    else if C < 144 then 11 else if C < 169 then 12 else fastSqrt4 C 13

def D_swar (P m C : Nat) : Option Nat :=
  if m == 0 || C == 0 then some 0
  else if C > m * m || C > 6000000 then none
  else
    let s := if C < 169 then smallSqrt C else fastSqrt4 C (min C ((552 * m) / 1000 + 1))
    if s < 2500 && s * s <= C && C < (s + 1) * (s + 1) then
      let r := C / m
      some (2 * m * r + 2 * sumDivSwar P C (r + 1) (s - r) - s * s)
    else none

def exactLowLoop (P b Tb : Nat) : Nat → Int → Option Int
  | 0, acc => some acc
  | g + 1, acc =>
    let mg := muOf (g + 1)
    if mg == 0 then exactLowLoop P b Tb g acc
    else
      let m := b / (g + 1); let C := Tb / ((g + 1) * (g + 1))
      match D_swar P m C with
      | none => none
      | some d => exactLowLoop P b Tb g (acc + mg * ((m : Int) * m - 3 * (d : Int)))

def exactHighMLoop (t : Node4) (P b Tb m a g : Nat) : Nat → Int → Option Int
  | 0, acc => if g == a then some acc else none
  | fuel + 1, acc =>
    if g <= a then if g == a then some acc else none
    else
      let C := Tb / (g * g)
      let gp := max a (fastSqrt2 (Tb / (C + 1)) (g - g / (2 * C + 2)))
      if a <= gp && gp < g && C * g * g <= Tb && Tb < (C + 1) * (gp + 1) * (gp + 1) then
        match D_swar P m C with
        | none => none
        | some d =>
          let dm := t.prefixMert g - t.prefixMert gp
          exactHighMLoop t P b Tb m a gp fuel (acc + dm * ((m : Int) * m - 3 * (d : Int)))
      else none

def exactHighLoop (t : Node4) (P b Tb : Nat) : Nat → Int → Option Int
  | 0, acc => some acc
  | m + 1, acc =>
    let mm := m + 1
    match exactHighMLoop t P b Tb mm (b / (mm + 1)) (b / mm) 25 acc with
    | none => none
    | some acc' => exactHighLoop t P b Tb m acc'

def tailLbInt (t : Node4) (b Tb K g_hi : Nat) : Int :=
  if g_hi <= K then 0
  else
    let rHi := t.prefixRow g_hi
    let rK := if K == 0 then NRow.zero else t.prefixRow K
    let d2_hi : Int := ((rHi.p2pHi : Int) - rHi.p2mLo) - ((rK.p2pLo : Int) - rK.p2mHi)
    let M_lo : Int := 8800 * (b : Int) * b - 357222 * (Tb : Int)
    let M_hi : Int := 8801 * (b : Int) * b - 357216 * (Tb : Int)
    let prod : Int := if 0 <= d2_hi then M_lo * d2_hi else M_hi * d2_hi
    let t_M : Int := prod / (100000 * (SCALE : Int))
    let d_sp : Int := (rHi.pspLo : Int) - rK.pspHi
    let d_sm : Int := (rHi.psmHi : Int) - rK.psmLo
    let lin : Int := ((116 * d_sp - 284 * d_sm) * (b : Int)) / (100 * (SCALE : Int))
    let c25 := min g_hi (max K (b / 25))
    let c7 := min g_hi (max K (b / 7))
    let cp25 : Int := t.prefixPcp c25; let cm25 : Int := t.prefixPcm c25
    let cp7 : Int := t.prefixPcp c7; let cm7 : Int := t.prefixPcm c7
    let const_loss : Int :=
      9 * (cp25 - rK.pcp) + 32 * (cm25 - rK.pcm) +
      (cp7 - cp25) +
      2 * ((rHi.pcp : Int) - cp7) + 2 * ((rHi.pcm : Int) - cm7)
    t_M + lin - const_loss

def checkBlock (t : Node4) (P a b K m_cut : Nat) : Bool :=
  if !(1 <= a && a <= b && b <= 8999 && 1 <= m_cut) then false
  else
    let g_hi := b / m_cut
    if K > g_hi then false
    else
      let Ta := t.prefixTot a
      let Tb := if a == b then Ta else t.prefixTot b
      if !(b * b < 4 * Ta) then false
      else if K < g_hi && !(303 * b * b <= 1000 * Tb && 1000 * Tb <= 305 * b * b) then false
      else
        match exactLowLoop P b Tb K 0, exactHighLoop t P b Tb (m_cut - 1) 0 with
        | some exLow, some exHi =>
          let tl := if K < g_hi then tailLbInt t b Tb K g_hi else 0
          decide (3 + 4 * ((Tb : Int) - (Ta : Int)) <= 2 * (Tb : Int) + 1 + exLow + tl + exHi)
        | _, _ => false

def checkSchedV2 (t : Node4) (P : Nat) : Nat → List (Nat × Nat × Nat) → Nat → Bool
  | cur, [], target => cur == target
  | cur, (b, K, mc) :: rest, target =>
    cur <= b && checkBlock t P cur b K mc && checkSchedV2 t P (b + 1) rest target
"""

CHUNKS = 32
sz = (len(sched) + CHUNKS - 1) // CHUNKS
chunks = []
for i in range(CHUNKS):
    sub = sched[i*sz:(i+1)*sz]
    if sub:
        chunks.append((sub[0][0], sub[-1][1] + 1, [(b, K, mc) for a, b, K, mc in sub]))

body = [header]
for i, (s, e, triples) in enumerate(chunks):
    rows = [", ".join(f"({b},{k},{m})" for b, k, m in triples[j:j+10]) for j in range(0, len(triples), 10)]
    body.append(f"def sc{i} : List (Nat × Nat × Nat) := [\n  " + ",\n  ".join(rows) + "\n]\n")

conds = [f"checkSchedV2 segTable recipPack {s} sc{i} {e}" for i, (s, e, _) in enumerate(chunks)]
body.append(f"""
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem full_swar :
    ({" && ".join(conds)}) = true := by
  decide +kernel
""")
out = BASE / "work/proofs/BT_swar_all.lean"
out.write_text("\n".join(body))
print(f"Wrote {out} ({len(out.read_text())} bytes, {len(chunks)} chunks)")
