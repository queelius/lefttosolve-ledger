"""Rebuild the proof files for W(3,7), W(3,8), and W(3,9).

Alexander Richard Towell with Shannon (Codex, GPT-6). The templates below use
the Apache-2.0 Lean proof credited in Green14.W_3_12.lean (fe74fb8).
Only Lean checks the result. The search itself has no stored branch hints.
Python 3.11 or newer. Pass that Lean file, the target length and a new filename.
"""

from __future__ import annotations

import argparse
import re
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from verify_green_3_12 import lookup


@dataclass(frozen=True)
class Case:
    k: int
    n: int
    red: int
    credit: str
    threshold: int


cases = {
    7: Case(
        7,
        46,
        0x50B0230485,
        "#473, #18804 and #139557 (@Deldor14, @wtho704 and @liquidk)",
        4,
    ),
    8: Case(8, 58, 0x1214220C110A12, "#484 and #19158 (@Deldor14 and @wtho704)", 4),
    9: Case(9, 77, 0xC08A304020C510300, "#591 and #19729 (@Deldor14 and @wtho704)", 5),
}


def replace_nums(t: str, values: dict[int, int]) -> str:
    return re.sub(r"\b[0-9]+\b", lambda m: str(values.get(int(m[0]), int(m[0]))), t)


def mask(k: int, n: int) -> tuple[str, str]:
    top = (n - 1) // (k - 1)
    return hex(
        sum(
            1 << (7 * (n * (d - 1) + j * d))
            for d in range(1, top + 1)
            for j in range(k)
        )
    ), hex(
        sum(
            1 << (7 * (n * (d - 1) + i))
            for d in range(1, top + 1)
            for i in range((k - 1) * d, n)
        )
    )


def render(template: Path, c: Case) -> str:
    content = template.read_bytes()
    if (
        sha256(content).hexdigest()
        != "76a61fccb62262402829e2fbc52ee29c57268561b9953441fbbca2c674071f9f"
    ):
        raise ValueError("Unexpected 12-term reference file")
    proof = content.decode()

    def between(first: str, after: str, count: int = 0) -> str:
        start = proof.index(first, count)
        return proof[start : proof.index(after, start)]

    k, n = c.k, c.n
    dmax = (n - 1) // (k - 1)
    nslots = n * dmax
    name = f"OMA.Mixed{k}"
    header = f"""import FormalConjectures.GreensOpenProblems.«14»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Computing W(3,{k}) = {n} by a decision search in the Lean kernel

Alexander Richard Towell (@queelius), with Shannon (Codex, GPT-6).
The known values are in Ahmed, Kullmann and Snevily, Table 1,
https://arxiv.org/abs/1102.5433. This revision is licensed under Apache-2.0.

The lower coloring is from the earlier Green14 proofs of this value,
OMA {c.credit}.
The progression bridge follows the work of Dominic Dabish (@Deldor14),
Halldon and iskan-ai. The red masks, voting idea and soundness lemmas
are adapted from our revision of PanPapag's W(3,12) certificate
(OMA #3245 and #325195), following MrSeizy and Vincent T. Mossman.

This search needs no external decisions or stored refutation. A packed
convolution ranks progressions by remaining choices. After prioritizing
short lists we branch near the center. This heuristic is untrusted.
The recursion checks emptiness and singletons against a genuine
progression and otherwise checks both possible colors.
-/

namespace {name}

"""
    marks = replace_nums(
        between("private def NoTriple", "private def convolution"),
        {134: n - 1, 938: 7 * (n - 1)},
    ).replace("  deriving DecidableEq\n", "")
    conv, slots = mask(k, n)
    a = sum(1 << (7 * i) for i in range(n))
    rmask = a & ~((1 << (7 * (n // 2))) - 1)
    slotmap = {
        n * (d - 1) + end: (end - (k - 1) * d) * dmax + d - 1
        for d in range(1, dmax + 1)
        for end in range((k - 1) * d, n)
    }
    point = lookup(7, 0, n, max(7, (n - 1).bit_length()), {i: i for i in range(n)})
    slot = lookup(7, 6, nslots, (nslots - 1).bit_length(), slotmap)
    oracle = f"""-- Each block of the product counts progressions with a single difference.
private def convolution : Nat := {conv}
private def base (d : Nat) : Nat :=
  (convolution >>> ({n * 7} * (d-1))) % (1 <<< {n * 7})

private def pattern (i : Nat) : Nat :=
  let d := i%{dmax}+1
  (base d) <<< (7*((i/{dmax})%({n}-{k - 1}*d)))

private def Hits (R : Nat → Prop) := ∀ i, ∃ t, (pattern i).testBit (7*t) = true ∧ R t

-- The following tables recover the first set bit modulo an odd number
-- separating the possible powers of two. They supply suggestions only.
private def pointIndex (x : Nat) : Nat :=
{point}

private def slotIndex (x : Nat) : Nat :=
{slot}

private def slots : Nat := {slots}
private def high : Nat := slots <<< 6
private def fieldMask : Nat := slots * 127
"""
    erase = between("private def erase ", "private def forced ")
    thresholds = []
    for j in range(c.threshold + 1):
        top = "high" if not j else f"(high + {j} * slots)"
        thresholds += [
            f"  let z := Nat.land (Nat.sub {top} sums) high",
            "  bif !(Nat.beq z 0) then slotIndex z else",
        ]
    chooser = (
        """private def suggest (a red : Nat) : Nat :=
  let sums := Nat.land (Nat.mul (a + 5 * red) convolution) fieldMask
"""
        + "\n".join(thresholds)
        + f" {nslots}\n\n"
    )
    state = between("private abbrev State", "private def matchGate")
    algo = f"""-- Prefer an unset point in the second half when no short list is known.
private def choose (s : State) (slot rest : Nat) : Nat :=
  if slot < {nslots} then pointIndex rest else
    let free := s.1.2 ^^^ s.2
    let back := free &&& {hex(rmask)}
    pointIndex (if back = 0 then free else back)

private def visit : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    if rest = 0 then true else
      let p := choose s slot rest
      visit fuel (leftStep s p) &&
        (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))

private theorem visit_sound (fuel : Nat) (s : State) (hw : visit fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let slot := suggest s.1.2 s.2
    let rest := pattern slot &&& s.1.2
    let p := choose s slot rest
    obtain ⟨t,hbit,ht⟩ := hit slot
    have hr : rest.testBit (7*t) = true := by simp [rest, hbit, ha t ht]
    have nonempty : rest ≠ 0 := by intro h; simp [h] at hr
    change (if rest = 0 then true else visit fuel (leftStep s p) &&
      (decide (rest = 1 <<< (7*p)) || visit fuel (rightStep s p))) = true at hw
    rw [if_neg nonempty, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    by_cases hp : R p
    · exact ih _ hw.1 R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
    · rcases hw.2 with hsingle | hright
      · rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
        exact hp ((show t = p by have := of_decide_eq_true hr; omega) ▸ ht)
      · exact ih _ hright R bound hn hit hs (erase_safe ha hp)

private def emptyMarks : Marks := ⟨0,0,0,0⟩
private def full : Nat := {hex(a)}
private def initial : State := ((emptyMarks, full), 0)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  visit_sound {n} initial (by decide +kernel)

"""
    start = proof.index("private def Mono (", proof.index("namespace OMA.W312"))
    red = between("private def Mono (", "private theorem asymmetric", start)
    off = red.index("private lemma base_bit")
    red = (
        replace_nums(red[:off], {134: n, 11: k - 1})
        + replace_nums(
            red[off : red.index("private lemma hit_all")],
            {134: n, 11: k - 1, 12: k, 13: dmax + 1},
        )
        + replace_nums(
            red[red.index("private lemma hit_all") :], {134: n, 11: k - 1, 12: dmax}
        )
    )
    apply = f"""private theorem some_progression (r : Nat → Bool) : Mono r := by
  by_contra hn
  apply complete (Red r) (fun _ hx => by have := hx.1; omega) (triple_free hn) (hit_all hn)
  · intro p t _ _ _
    change (forbidden emptyMarks p).testBit (7*t) = false
    simp [forbidden, emptyMarks]
  · have h : ∀ x : Fin {n}, full.testBit (7*x.val) = true := by decide +kernel
    exact fun x hx => h ⟨x,hx.1⟩

"""
    bridge = between(
        "open Set Green14\nopen scoped Classical\n\ntheorem mixedMonoAPGuaranteeSet_upward",
        "end OMA.W312",
    )
    bridge = (
        replace_nums(bridge, {11: k - 1, 12: k, 134: n - 1, 135: n})
        .replace("0x100802450128800c0045202890040200", hex(c.red))
        .replace("Green14.W_3_12", f"Green14.W_3_{k}")
    )
    foot = f"""end {name}

theorem OMA.solution : type_of% @Green14.W_3_{k} := by
  exact {name}.exact_value
"""
    # The second and third checked files include two linter cleanups.
    if k != 7:
        header = header.replace("/-!", "/-")
        bridge = bridge.replace(
            "convert he using 2 <;> omega", "convert he using 2\n  omega"
        )
    return (
        header
        + marks
        + oracle
        + erase
        + chooser
        + state
        + algo
        + red
        + apply
        + bridge
        + foot
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template", type=Path)
    parser.add_argument("target", type=int, choices=cases)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    final = render(args.template, cases[args.target])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8") as output:
        output.write(final)
    print(args.target, len(final.encode()), sha256(final.encode()).hexdigest())
