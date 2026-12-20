"""Verify Halldon's three 114-site cases on overlapping windows of 113 sites.

Alexander Richard Towell with Shannon (Codex, GPT-6).
Adapted from the Apache-2.0 Lean sources credited in the generated file.
Pass Green14.W_3_12.lean at ledger fe74fb8, a case index and a new filename.
"""

from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from hashlib import sha256
import argparse
from greedy_green import Case, render


@dataclass(frozen=True)
class Gap:
    step: int

    @property
    def first(self) -> int:
        if not 1 <= self.step <= 3:
            raise ValueError(self.step)
        return 2 * (self.step - 1)

    @property
    def point(self) -> int:
        return 55 - self.first

    @property
    def allowed(self) -> int:
        return sum(
            1 << (7 * i)
            for i in range(113)
            if i <= self.point or self.point + 2 * self.first < i
        )


def step_file(template: Path, c: Gap) -> str:
    name = "OMA.Gap" + str(c.step)
    prop = "OMA.R_Green14_W_3_11_R1.H" + str(c.step)
    full = render(template, Case(11, 113, 0, "", 5))
    engine = full[
        full.index("private def NoTriple") : full.index("private def emptyMarks")
    ]
    hi = c.first + 1
    p = c.point
    last = p + 2 * c.first
    prior = "-- Credit: @MrSeizy\n" if c.step == 1 else ""
    return (
        f"""import OMAReductions.R_Green14_W_3_11_R1

/-
Alexander Richard Towell (@queelius) with Shannon (Codex, GPT-6).
A shorter proof of Halldon's case H{c.step} in #1046. Earlier proofs by
MrSeizy (#1879) and Vincent T. Mossman (#1419 and #1192), Apache-2.0.
This adapts MrSeizy's 113-position window and the mask arguments from
our revision of PanPapag's 12-term proof (#3245, #325195).

Translate the two possible centers to the same position {p} in a window
of length 113. The shared gap has {2 * c.first} blue positions. A packed
convolution suggests an eleven-term progression with few red options.
The actual intersection certifies every forced move or contradiction.
The recursion checks both colors at any other split, with no stored trace.
-/

namespace {name}

"""
        + engine
        + f"""private def available : Nat := {hex(c.allowed)}
private def initial : State := ((mark {p}, available), 1 <<< (7*{p}))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 52 initial (by decide +kernel)

private def Mono (r : Fin 114 → Bool) := ∃ (b : Bool) (a d : Fin 114), 0 < d.val ∧
  a.val + (if b then 2 else 10) * d.val < 114 ∧
  ∀ t : Fin 11, t.val ≤ (if b then 2 else 10) →
    r (Fin.ofNat 114 (a.val+t.val*d.val)) = b

private def Red (r : Fin 114 → Bool) (o x : Nat) :=
  x < 113 ∧ r (Fin.ofNat 114 (o+x)) = true

private lemma triple_free {{r : Fin 114 → Bool}} {{o : Nat}} (ho : o ≤ 1)
    (hn : ¬ Mono r) : NoTriple (Red r o) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨hb,hc⟩ := h₂
  apply hn
  refine ⟨true, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+2*d<114; omega, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with he|he|he
  · simpa [he] using h₀.2
  · simpa [he, Nat.add_assoc] using h₁.2
  · simpa [he, Nat.add_assoc] using hc

private lemma base_bit : ∀ d : Fin 12, 0 < d.val → ∀ t : Fin 11,
    (base d.val).testBit (7*(t.val*d.val)) = true := by decide +kernel

private lemma hit_at {{r : Fin 114 → Bool}} {{o a d : Nat}} (ho : o ≤ 1) (hn : ¬ Mono r)
    (hd : 0 < d) (hb : a+10*d < 113) :
    ∃ t, ((base d) <<< (7*a)).testBit (7*t) = true ∧ Red r o t := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨o+a,by omega⟩, ⟨d,by omega⟩, hd, by change o+a+10*d<114; omega, ?_⟩
  intro t _
  have ht := Nat.mul_le_mul_right d (show t.val ≤ 10 by omega)
  have hm : ((base d) <<< (7*a)).testBit (7*(a+t.val*d)) = true := by
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using base_bit ⟨d,by omega⟩ hd t
  apply Bool.eq_false_iff.mpr
  intro hred
  exact bad _ hm ⟨by omega, by simpa [Nat.add_assoc] using hred⟩

private lemma hit_all {{r : Fin 114 → Bool}} {{o : Nat}} (ho : o ≤ 1) (hn : ¬ Mono r) :
    Hits (Red r o) := by
  intro i
  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < 11 by omega)
  have ha := Nat.mod_lt (i/11) (show 0 < 113-10*(i%11+1) by omega)
  apply hit_at ho hn <;> omega

private lemma from_center {{r : Fin 114 → Bool}} {{o : Nat}} (ho : o ≤ 1)
    (hr : r (Fin.ofNat 114 (o+{p})) = true)
    (gap : ∀ x : Nat, {p} < x → x ≤ {last} → r (Fin.ofNat 114 (o+x)) = false) : Mono r := by
  by_contra hn
  have hred : Red r o {p} := ⟨by decide, hr⟩
  have hb : ∀ x, Red r o x → x ≤ 112 := fun _ hx => Nat.le_of_lt_succ hx.1
  refine complete (Red r o) hb (triple_free ho hn) (hit_all ho hn) ?_ ?_
  · exact mark_good (triple_free ho hn) hred (by decide)
  · intro x hx
    have h : ∀ i : Fin 113, (i.val ≤ {p} ∨ {last} < i.val) →
        available.testBit (7*i.val) = true := by decide +kernel
    refine h ⟨x,hx.1⟩ ?_
    change x ≤ {p} ∨ {last} < x
    by_contra! inside
    have hfalse := gap x inside.1 inside.2
    exact Bool.noConfusion (hfalse.symm.trans hx.2)

end {name}

{prior}theorem OMA.solution : {prop} := by
  intro r j hl hu hr gap
  let o := {hi} - j.val
  apply {name}.from_center (r:=r) (o:=o) (by unfold o; omega)
  · rw [show o+{p} = 56-j.val by unfold o; omega]
    exact hr
  · intro x h₁ h₂
    have bound : o+x < 114 := by unfold o; omega
    have he : (Fin.ofNat 114 (o+x)).val = o+x := Nat.mod_eq_of_lt bound
    exact gap (Fin.ofNat 114 (o+x)) (by rw [he]; unfold o; omega)
      (by rw [he]; unfold o; omega)
"""
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template", type=Path)
    parser.add_argument("step", type=int, choices=range(1, 4))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    s = step_file(args.template, Gap(args.step))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8") as f:
        f.write(s)
    print(args.step, len(s.encode()), sha256(s.encode()).hexdigest())
