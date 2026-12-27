#!/usr/bin/env python3
"""Assemble the 3-leaf reduction oeis-a282175.R1.H3.R1 and its proofs H2 and H3."""
from pathlib import Path
import re
import shutil
import subprocess
import json
import sys

SCRATCH = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/a282175")
WORK = SCRATCH / "work"
STAGE = SCRATCH / "stage3"


def strip_header(text: str, ns_line: str = "namespace OMAA282175H2") -> str:
    """Keep everything from `ns_line` onward."""
    idx = text.index(ns_line)
    return text[idx:]


def build_r1_3leaf() -> str:
    orig = (WORK / "reductions/oeis-a282175.R1.H3.R1.lean").read_text(encoding="utf-8")
    idx_h2 = orig.index("/-- GGPY (2009) Theorem 2")
    idx_main = orig.index("theorem main :")
    prefix = orig[:idx_h2]
    main_body = orig[idx_main:]

    new_h2_h3 = """open scoped Classical

/-- Prime Number Theorem, Mertens First Theorem, and Euler-product asymptotics for GGPY sieve weights. -/
def H2 : Prop :=
  let L := Real.log
  let φ := Nat.totient
  Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * L X / X) Filter.atTop (nhds 1) ∧
  (∃ C > (0 : ℝ), ∀ N ≥ 1, |∑ p ∈ (Icc 1 N).filter Nat.Prime, L p / p - L N| ≤ C) ∧
  ∀ A ≥ 1, 6 ∣ A →
    let c1 := (φ A : ℝ) / A
    let sf (n : ℕ) := Squarefree n ∧ n.Coprime A
    let g (k : ℝ) (n : ℕ) : ℝ := if sf n then ∏ p ∈ n.primeFactors, k / ((p : ℝ) - 3) else 0
    ∃ c2 c3 C : ℝ, 0 < C ∧ c3 = c1 * c2 ∧ c1 ^ 3 ≤ c3 ∧
    (∀ N ≥ 1, |∑ n ∈ Icc 1 N, g 2 n - c2 * (L N) ^ 2 / 2| ≤ C * (1 + L N)) ∧
    (∀ N ≥ 1, |∑ n ∈ Icc 1 N, g 3 n - c3 * (L N) ^ 3 / 6| ≤ C * (1 + L N) ^ 2) ∧
    (∀ q : ℕ, Squarefree q → q.Coprime A → ∀ N ≥ 1, let r := (q : ℝ) / φ q
      |r * (∑ m ∈ (Icc 1 N).filter (·.Coprime q), if sf m then (1 : ℝ) / φ m else 0) - c1 * L N| ≤
      r * (C + ∑ p ∈ q.primeFactors, L p / p))

/-- GGPY (2009) Theorem 2 for Hypothesis A triples, conditional on level-1/2 BV and PNT/Mertens/sieve asymptotics. -/
def H3 : Prop :=
  let L := Real.log; let φ := Nat.totient; let P := Nat.Prime; let Sq := Squarefree; let I := Icc 1
  let B (X : ℕ) (C : ℝ) := ⌊(X:ℝ)^((1:ℝ)/2)/(L X)^C⌋₊
  let F (t : ℕ) (p : ℕ → Prop) := (((I t).filter p).card : ℝ)
  ((∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ X : ℕ, 16 ≤ X → ∃ M : ℕ → ℝ,
   (∀ q ∈ I (B X C), ∀ a : ℕ, a.Coprime q → ∀ t ≤ X, |F t (fun p => P p ∧ p % q = a % q) - (Nat.primeCounting t : ℝ) / φ q| ≤ M q) ∧
   ∑ q ∈ I (B X C), M q ≤ K * X / (L X) ^ (200:ℝ)) ∧
  (∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ X Y S : ℕ, 16 ≤ X → (X:ℝ)^((1:ℝ)/1000) ≤ Y → Y ≤ S → S * S ≤ X →
   let e2 (n : ℕ) := ∃ p ∈ Ioc Y S, P p ∧ p ∣ n ∧ P (n / p) ∧ S < n / p
   let Q := min S (B X C)
   ∃ M : ℕ → ℝ, (∀ q ∈ I Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
    |F t (fun n => e2 n ∧ n % q = a % q) - F t (fun n => e2 n ∧ n.Coprime q) / φ q| ≤ M q) ∧
   ∑ q ∈ I Q, M q ≤ K * X / (L X) ^ (200:ℝ))) →
  (Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * L X / X) Filter.atTop (nhds 1) ∧
  (∃ C > (0:ℝ), ∀ N ≥ 1, |∑ p ∈ (I N).filter P, L p / p - L N| ≤ C) ∧
  ∀ A ≥ 1, 6 ∣ A → let c1 := (φ A : ℝ) / A; let sf (n : ℕ) := Sq n ∧ n.Coprime A
   let g (k : ℝ) (n : ℕ) : ℝ := if sf n then ∏ p ∈ n.primeFactors, k / ((p:ℝ) - 3) else 0
   ∃ c2 c3 C : ℝ, 0 < C ∧ c3 = c1 * c2 ∧ c1 ^ 3 ≤ c3 ∧
   (∀ N ≥ 1, |∑ n ∈ I N, g 2 n - c2 * (L N) ^ 2 / 2| ≤ C * (1 + L N)) ∧
   (∀ N ≥ 1, |∑ n ∈ I N, g 3 n - c3 * (L N) ^ 3 / 6| ≤ C * (1 + L N) ^ 2) ∧
   (∀ q : ℕ, Sq q → q.Coprime A → ∀ N ≥ 1, let r := (q:ℝ) / φ q
    |r * (∑ m ∈ (I N).filter (·.Coprime q), if sf m then (1:ℝ) / φ m else 0) - c1 * L N| ≤ r * (C + ∑ p ∈ q.primeFactors, L p / p))) →
  ∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) → (∀ i j, (a i).primeFactors = (a j).primeFactors) →
  (∀ i, (a i).Coprime (b i)) → (∀ p, P p → p ≤ 3 → p ∣ a 0) →
  (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ a j * b i ∧ ∀ p, P p → (p:ℤ) ∣ a i * b j - a j * b i → p ∣ a 0) →
  ∀ C, ∃ n, ∃ i j : Fin 3, i ≠ j ∧ let h (x : ℕ) := ∃ p q, P p ∧ P q ∧ C < p ∧ p < q ∧ x = p * q; h (a i * n + b i) ∧ h (a j * n + b j)

"""

    new_main = main_body.replace(
        "theorem main : H1 → H2 → OMA.R_oeis_a282175_R1.H3 := by\n  intro h1 h2 k",
        "theorem main : H1 → H2 → H3 → OMA.R_oeis_a282175_R1.H3 := by\n  intro h1 h2 h3 k",
    ).replace(
        "  obtain ⟨n, hn⟩ := h2 h1 a₂ b₂ hpos2 hsame2 hcop2 hsmall2 hdet2 C",
        """  obtain ⟨n, i, j, hij, hi, hj⟩ := h3 (by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, K, hK, hP⟩ := h1.1 200 (by norm_num)
      refine ⟨C, hC, K, hK, fun X hX => ?_⟩
      obtain ⟨M, hM1, hM2⟩ := hP X hX
      exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
    · obtain ⟨C, hC, K, hK, hE⟩ := h1.2 200 (by norm_num)
      refine ⟨C, hC, K, hK, fun X Y S hX hY hYS hS2 => ?_⟩
      obtain ⟨M, hM1, hM2⟩ := hE X Y S hX hY hYS hS2
      exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩)
    h2 a₂ b₂ hpos2 hsame2 hcop2 hsmall2 hdet2 C""",
    ).replace(
        """  refine ⟨t, ?_⟩
  rcases hn with ⟨h0, h1'⟩ | ⟨h0, h2'⟩ | ⟨h1', h2'⟩
  · exact Or.inl ⟨hhit0 h0, hhit1 h1'⟩
  · exact Or.inr (Or.inl ⟨hhit0 h0, hhit2 h2'⟩)
  · exact Or.inr (Or.inr ⟨hhit1 h1', hhit2 h2'⟩)""",
        """  refine ⟨t, ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨hhit0 hi, hhit1 hj⟩
  · exact Or.inr (Or.inl ⟨hhit0 hi, hhit2 hj⟩)
  · exact Or.inl ⟨hhit0 hj, hhit1 hi⟩
  · exact absurd rfl hij
  · exact Or.inr (Or.inr ⟨hhit1 hi, hhit2 hj⟩)
  · exact Or.inr (Or.inl ⟨hhit0 hj, hhit2 hi⟩)
  · exact Or.inr (Or.inr ⟨hhit1 hj, hhit2 hi⟩)
  · exact absurd rfl hij""",
    )
    out = prefix + new_h2_h3 + new_main
    assert '"' not in out and "sorry" not in out
    return out


def build_h2_proof() -> str:
    pnt = (WORK / "PNTCore.lean").read_text(encoding="utf-8")
    p1_lines = (WORK / "H2Part1.lean").read_text(encoding="utf-8").splitlines()
    p1b = (WORK / "H2Part1b.lean").read_text(encoding="utf-8")

    pnt_body = strip_header(pnt, "namespace OMAPNT")
    # Keep H2Part1 L13..456 and L692..1083 (skip Sec 4-5 GGPY integrals and Sec 7 SBP)
    p1_keep = "\n".join(p1_lines[12:456] + [""] + p1_lines[691:1083]) + "\n\nend OMAA282175H2\n"
    p1b_body = strip_header(p1b, "namespace OMAA282175H2")

    tail = """
theorem OMA.solution : OMA.R_oeis_a282175_R1_H3_R1.H2 := by
  refine ⟨OMAPNT.prime_number_theorem, OMAA282175H2.mertens_first, ?_⟩
  intro A hA h6
  obtain ⟨_, _, _, _, _, _, h3eq, hc3_lb⟩ := OMAA282175H2.h2_h3_euler_props hA h6
  obtain ⟨C2, hC2, hG2⟩ := OMAA282175H2.g2_sum_asymp hA h6
  obtain ⟨C3, hC3, hG3⟩ := OMAA282175H2.g3_sum_asymp hA h6
  obtain ⟨C1, hC1, hG1⟩ := OMAA282175H2.g1_coprime_sum_asymp hA
  let C : ℝ := max C1 (max C2 C3)
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  have hC1_le : C1 ≤ C := le_max_left _ _
  have hC2_le : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3_le : C3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨∑' m : ℕ, OMAA282175H2.h2 A m, ∑' m : ℕ, OMAA282175H2.h3 A m, C, hC, h3eq, hc3_lb, ?_, ?_, ?_⟩
  · intro N hN
    exact (hG2 N hN).trans (mul_le_mul_of_nonneg_right hC2_le
      (by linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]))
  · intro N hN
    exact (hG3 N hN).trans (mul_le_mul_of_nonneg_right hC3_le (sq_nonneg _))
  · intro q hq hqA N hN
    exact (hG1 q hq hqA N hN).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
"""
    header = """import OMAReductions.R_oeis_a282175_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a282175_R1_H3_R1.H2`:
1. Prime Number Theorem (adapted from `lefttosolve2/open-math-agents` `proofs/mo-334161.lean`,
   Apache-2.0, credits to @teamwong111 and LTS Wiki),
2. Elementary Mertens First Theorem,
3. Euler-product asymptotics and coprime restriction for GGPY sieve functions `g1`, `g2`, `g3`
   (by @queelius).
-/

"""
    out = header + pnt_body + "\n\n" + p1_keep + "\n\n" + p1b_body + "\n" + tail
    assert '"' not in out and "sorry" not in out
    return out


def build_h3_proof() -> str:
    p1_lines = (WORK / "H2Part1.lean").read_text(encoding="utf-8").splitlines()
    p1b_lines = (WORK / "H2Part1b.lean").read_text(encoding="utf-8").splitlines()
    p2 = (WORK / "H2Part2.lean").read_text(encoding="utf-8")
    p3 = (WORK / "H2Part3.lean").read_text(encoding="utf-8")
    p4 = (WORK / "H2Part4.lean").read_text(encoding="utf-8")

    # Minimal helper slices from H2Part1 & H2Part1b (zero unused theorems)
    p1_slice = "\n".join(
        ["namespace OMAA282175H2", "", "open Finset Real Filter ArithmeticFunction", "open scoped BigOperators Classical", ""]
        + p1_lines[19:62]
        + [""]
        + p1_lines[100:127]
        + [""]
        + p1_lines[456:691]
        + [""]
        + p1_lines[822:860]
        + [""]
        + p1_lines[1083:1492]
        + [""]
    )
    p1b_slice = "\n".join(
        ["namespace OMAA282175H2", "", "open Finset Real Filter ArithmeticFunction", "open scoped BigOperators Classical", "noncomputable section", ""]
        + p1b_lines[61:72]
        + [""]
        + p1b_lines[129:210]
        + [""]
        + p1b_lines[417:464]
        + [""]
        + p1b_lines[776:785]
        + [""]
        + p1b_lines[789:881]
        + [""]
        + p1b_lines[1780:1828]
        + ["", "end", "end OMAA282175H2", ""]
    )

    h2_bridge = """
namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction Topology
open scoped BigOperators Classical
noncomputable section

abbrev H1_200 : Prop :=
  let F (t : ℕ) (p : ℕ → Prop) := (((Icc 1 t).filter p).card : ℝ)
  (∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X : ℕ, 16 ≤ X → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
      |F t (fun p => p.Prime ∧ p % q = a % q) - (Nat.primeCounting t : ℝ) / q.totient| ≤ M q) ∧
    ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊, M q ≤ K * X / (Real.log X) ^ (200 : ℝ)) ∧
  (∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X Y S : ℕ, 16 ≤ X → (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ Y → Y ≤ S → S * S ≤ X →
    let e2 (n : ℕ) := ∃ p ∈ Ioc Y S, p.Prime ∧ p ∣ n ∧ (n / p).Prime ∧ S < n / p
    let Q := min S ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊
    ∃ M : ℕ → ℝ, (∀ q ∈ Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
      |F t (fun n => e2 n ∧ n % q = a % q) - F t (fun n => e2 n ∧ n.Coprime q) / q.totient| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ K * X / (Real.log X) ^ (200 : ℝ))

def c2OfH2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (A0 : ℕ) : ℝ :=
  if h : 1 ≤ A0 ∧ 6 ∣ A0 then (hH2.2.2 A0 h.1 h.2).choose else 0

def c3OfH2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (A0 : ℕ) : ℝ :=
  if h : 1 ≤ A0 ∧ 6 ∣ A0 then (hH2.2.2 A0 h.1 h.2).choose_spec.choose else 0

lemma pnt_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 1) :=
  hH2.1

lemma mertens_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C_M > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)| ≤ C_M :=
  hH2.2.1

lemma h2_pack_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    c3OfH2 hH2 A0 = ((A0.totient : ℝ) / (A0 : ℝ)) * c2OfH2 hH2 A0 ∧
    ((A0.totient : ℝ) / (A0 : ℝ)) ^ 3 ≤ c3OfH2 hH2 A0 ∧
    (∃ C > (0 : ℝ),
      (∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, g2 A0 n - c2OfH2 hH2 A0 * (Real.log (N : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (N : ℝ))) ∧
      (∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, g3 A0 n - c3OfH2 hH2 A0 * (Real.log (N : ℝ)) ^ 3 / 6| ≤ C * (1 + Real.log (N : ℝ)) ^ 2) ∧
      (∀ q : ℕ, Squarefree q → q.Coprime A0 → ∀ N : ℕ, 1 ≤ N →
        |((q : ℝ) / (q.totient : ℝ)) * (∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), g1 A0 m) -
          ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (N : ℝ)| ≤
          ((q : ℝ) / (q.totient : ℝ)) * (C + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ)))) := by
  have hspec := (hH2.2.2 A0 hA0 h6).choose_spec.choose_spec
  obtain ⟨C, hC, h3eq, h3lb, hg2, hg3, hg1c⟩ := hspec
  have hc2 : c2OfH2 hH2 A0 = (hH2.2.2 A0 hA0 h6).choose := dif_pos ⟨hA0, h6⟩
  have hc3 : c3OfH2 hH2 A0 = (hH2.2.2 A0 hA0 h6).choose_spec.choose := dif_pos ⟨hA0, h6⟩
  rw [hc2, hc3]
  exact ⟨h3eq, h3lb, C, hC, hg2, hg3, hg1c⟩

end
end OMAA282175H2
"""

    # Refactor H2Part2 (1 lemma: lamWeight_bound)
    p2_body = strip_header(p2, "namespace OMAA282175H2")
    p2_old = """lemma lamWeight_bound {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C_lam > (0 : ℝ), ∀ R : ℕ, 2 ≤ R → ∀ d : ℕ, |lamWeight A0 R d| ≤ C_lam * (1 + Real.log (R : ℝ)) ^ 3 := by
  obtain ⟨C3, hC3, hG3⟩ := g3_sum_asymp hA0 h6
  let c3 := ∑' m : ℕ, h3 A0 m
  have hc3_nn : 0 ≤ c3 := by
    have hpos := (h2_h3_euler_props hA0 h6).2.2.2.2.2.2.2"""
    p2_new = """lemma lamWeight_bound (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C_lam > (0 : ℝ), ∀ R : ℕ, 2 ≤ R → ∀ d : ℕ, |lamWeight A0 R d| ≤ C_lam * (1 + Real.log (R : ℝ)) ^ 3 := by
  obtain ⟨_, hpos, C3, hC3, _, hG3, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c3 := c3OfH2 hH2 A0
  have hc3_nn : 0 ≤ c3 := by"""
    assert p2_old in p2_body, "p2_old not found"
    p2_body = p2_body.replace(p2_old, p2_new, 1)

    # Refactor H2Part3 (2 theorems: S0_reduction, S1_reduction)
    p3_body = strip_header(p3, "namespace OMAA282175H2")
    p3_s0_old = """theorem S0_reduction :
    ∃ C_err > (0 : ℝ), ∀ R N : ℕ, 2 ≤ R →
      |T.S0Sum R N - (N : ℝ) * ∑ r ∈ Ico 1 R, g3 T.A0 r * (yWeight T.A0 R r) ^ 2| ≤
        C_err * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 := by
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound T.A0_pos T.six_dvd_A0"""
    p3_s0_new = """theorem S0_reduction (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C_err > (0 : ℝ), ∀ R N : ℕ, 2 ≤ R →
      |T.S0Sum R N - (N : ℝ) * ∑ r ∈ Ico 1 R, g3 T.A0 r * (yWeight T.A0 R r) ^ 2| ≤
        C_err * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 := by
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound hH2 T.A0_pos T.six_dvd_A0"""
    assert p3_s0_old in p3_body, "p3_s0_old not found"
    p3_body = p3_body.replace(p3_s0_old, p3_s0_new, 1)

    p3_s1_old = """theorem S1_reduction (hBV : OMA.R_oeis_a282175_R1_H3_R1.H1) (j : Fin 3) :
    ∃ C_R > (0 : ℝ), ∃ N0 : ℕ, ∃ K > (0 : ℝ), ∀ N R Y S : ℕ,
      N0 ≤ N → 2 ≤ R → T.A0 < Y → Y ≤ S → S * S ≤ N →
      ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) →
      (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R →
      (T.a j * (R * R) : ℕ) ≤ S →
      |T.S1Sum j R N Y S -
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p| ≤
        K * (N : ℝ) := by
  obtain ⟨C_P, hCP, K_P, hKP, hPrimeBV⟩ := hBV.1 200 (by norm_num)
  obtain ⟨C_E, hCE, K_E, hKE, hE2BV⟩ := hBV.2 200 (by norm_num)
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound T.A0_pos T.six_dvd_A0"""
    p3_s1_new = """theorem S1_reduction (hBV : H1_200) (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (j : Fin 3) :
    ∃ C_R > (0 : ℝ), ∃ N0 : ℕ, ∃ K > (0 : ℝ), ∀ N R Y S : ℕ,
      N0 ≤ N → 2 ≤ R → T.A0 < Y → Y ≤ S → S * S ≤ N →
      ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) →
      (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R →
      (T.a j * (R * R) : ℕ) ≤ S →
      |T.S1Sum j R N Y S -
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p| ≤
        K * (N : ℝ) := by
  obtain ⟨C_P, hCP, K_P, hKP, hPrimeBV_raw⟩ := hBV.1
  obtain ⟨C_E, hCE, K_E, hKE, hE2BV_raw⟩ := hBV.2
  have hPrimeBV : ∀ X : ℕ, 16 ≤ X →
      let Q := ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C_P⌋₊
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
          |(((Finset.Icc 1 t).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
            - (Nat.primeCounting t : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 Q, M q ≤ K_P * (X : ℝ) / (Real.log X) ^ (200 : ℝ) := fun X hX => by
    obtain ⟨M, hM1, hM2⟩ := hPrimeBV_raw X hX
    exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
  have hE2BV : ∀ X Y S : ℕ, 16 ≤ X →
      (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) → Y ≤ S → S * S ≤ X →
      let e2 := fun n => ∃ p₁ ∈ Finset.Ioc Y S, p₁.Prime ∧ p₁ ∣ n ∧ (n / p₁).Prime ∧ S < n / p₁
      let Q := min S ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C_E⌋₊
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
          |(((Finset.Icc 1 t).filter (fun n => e2 n ∧ n % q = a % q)).card : ℝ)
            - (((Finset.Icc 1 t).filter (fun n => e2 n ∧ n.Coprime q)).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 Q, M q ≤ K_E * (X : ℝ) / (Real.log X) ^ (200 : ℝ) := fun X Y S hX hY hYS hS2 => by
    obtain ⟨M, hM1, hM2⟩ := hE2BV_raw X Y S hX hY hYS hS2
    exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound hH2 T.A0_pos T.six_dvd_A0"""
    assert p3_s1_old in p3_body, "p3_s1_old not found"
    p3_body = p3_body.replace(p3_s1_old, p3_s1_new, 1)

    # Refactor H2Part4 (7 lemmas + final theorem)
    p4_body = strip_header(p4, "namespace OMAA282175H2")
    p4_reps = [
        (
            """lemma sum_log_prime_div_le :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → 1 ≤ r → r < R →
      ∑ p ∈ r.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (Real.log (R : ℝ)) + C := by
  obtain ⟨C_M, hC_M, hM⟩ := mertens_first""",
            """lemma sum_log_prime_div_le (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → 1 ≤ r → r < R →
      ∑ p ∈ r.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (Real.log (R : ℝ)) + C := by
  obtain ⟨C_M, hC_M, hM⟩ := mertens_of_H2 hH2""",
        ),
        (
            """lemma S0_main_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      |∑ r ∈ Ico 1 R, g3 A0 r * (yWeight A0 R r) ^ 2 -
        (∑' m : ℕ, h3 A0 m) * (Real.log (R : ℝ)) ^ 3 * ((19 : ℝ) / 15)| ≤
        C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨C3, hC3, hG3⟩ := g3_sum_asymp hA0 h6
  obtain ⟨_, _, _, _, _, _, _, hc3_lb⟩ := h2_h3_euler_props hA0 h6
  let c3 : ℝ := ∑' m : ℕ, h3 A0 m""",
            """lemma S0_main_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      |∑ r ∈ Ico 1 R, g3 A0 r * (yWeight A0 R r) ^ 2 -
        c3OfH2 hH2 A0 * (Real.log (R : ℝ)) ^ 3 * ((19 : ℝ) / 15)| ≤
        C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨_, hc3_lb, C3, hC3, _, hG3, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c3 : ℝ := c3OfH2 hH2 A0""",
        ),
        (
            """lemma yStar_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → r ∈ Ico 1 R → Squarefree r → r.Coprime A0 →
      |yStarWeight A0 R r -
        ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (R : ℝ) *
          Pt_ggpy (1 - Real.log (r : ℝ) / Real.log (R : ℝ))| ≤
        C * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log (Real.log (R : ℝ))) := by
  obtain ⟨C_cop, hC_cop, hG1c⟩ := g1_coprime_sum_asymp hA0
  obtain ⟨C_lp, hC_lp, hLP⟩ := sum_log_prime_div_le""",
            """lemma yStar_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → r ∈ Ico 1 R → Squarefree r → r.Coprime A0 →
      |yStarWeight A0 R r -
        ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (R : ℝ) *
          Pt_ggpy (1 - Real.log (r : ℝ) / Real.log (R : ℝ))| ≤
        C * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log (Real.log (R : ℝ))) := by
  obtain ⟨_, _, C_cop, hC_cop, _, _, hG1c⟩ := h2_pack_of_H2 hH2 hA0 h6
  obtain ⟨C_lp, hC_lp, hLP⟩ := sum_log_prime_div_le hH2""",
        ),
        (
            """lemma sum_g2_mul_div_totient_le {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) ≤ C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨C2, hC2, hG2⟩ := g2_sum_asymp hA0 h6
  obtain ⟨_, _, _, _, _, _, h3eq, hc3_lb⟩ := h2_h3_euler_props hA0 h6
  let c2 : ℝ := ∑' m : ℕ, h2 A0 m""",
            """lemma sum_g2_mul_div_totient_le (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) ≤ C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨h3eq, hc3_lb, C2, hC2, hG2, _, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c2 : ℝ := c2OfH2 hH2 A0""",
        ),
        (
            """lemma Tp_lower_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R p : ℕ, 3 ≤ R → p.Prime → ¬ p ∣ A0 →
      let c1 := (A0.totient : ℝ) / (A0 : ℝ)
      let c3 := ∑' m : ℕ, h3 A0 m
      let L := Real.log (R : ℝ)
      let Vval := if p < R then V12_ggpy (Real.log (p : ℝ) / L) else (41 : ℝ) / 60
      c1 * c3 * L ^ 4 * Vval - C * (L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ)) ≤ TpWeight A0 R p := by
  obtain ⟨C_y, hC_y, hyStar⟩ := yStar_asymp hA0
  obtain ⟨C_gt, hC_gt, hG2tot⟩ := sum_g2_mul_div_totient_le hA0 h6
  obtain ⟨C2, hC2, hG2⟩ := g2_sum_asymp hA0 h6
  obtain ⟨_, _, _, _, _, _, h3eq, hc3_lb⟩ := h2_h3_euler_props hA0 h6
  let c1 : ℝ := (A0.totient : ℝ) / (A0 : ℝ)
  let c2 : ℝ := ∑' m : ℕ, h2 A0 m
  let c3 : ℝ := ∑' m : ℕ, h3 A0 m""",
            """lemma Tp_lower_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R p : ℕ, 3 ≤ R → p.Prime → ¬ p ∣ A0 →
      let c1 := (A0.totient : ℝ) / (A0 : ℝ)
      let c3 := c3OfH2 hH2 A0
      let L := Real.log (R : ℝ)
      let Vval := if p < R then V12_ggpy (Real.log (p : ℝ) / L) else (41 : ℝ) / 60
      c1 * c3 * L ^ 4 * Vval - C * (L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ)) ≤ TpWeight A0 R p := by
  obtain ⟨C_y, hC_y, hyStar⟩ := yStar_asymp hH2 hA0 h6
  obtain ⟨C_gt, hC_gt, hG2tot⟩ := sum_g2_mul_div_totient_le hH2 hA0 h6
  obtain ⟨h3eq, hc3_lb, C2, hC2, hG2, _, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c1 : ℝ := (A0.totient : ℝ) / (A0 : ℝ)
  let c2 : ℝ := c2OfH2 hH2 A0
  let c3 : ℝ := c3OfH2 hH2 A0""",
        ),
        (
            """lemma piFlat_lower_pnt (aj : ℕ) (haj : 1 ≤ aj) :
    ∃ N0 : ℕ, ∀ N p : ℕ, N0 ≤ N → 1 ≤ p → p ≤ Nat.sqrt N →
      (99999 : ℝ) / 100000 * ((aj : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) ≤
        (HypATriple.piFlat aj N p : ℝ) := by
  have hpnt := Metric.tendsto_atTop.mp OMAPNT.prime_number_theorem ((1 : ℝ) / 1000000) (by norm_num)""",
            """lemma piFlat_lower_pnt (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (aj : ℕ) (haj : 1 ≤ aj) :
    ∃ N0 : ℕ, ∀ N p : ℕ, N0 ≤ N → 1 ≤ p → p ≤ Nat.sqrt N →
      (99999 : ℝ) / 100000 * ((aj : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) ≤
        (HypATriple.piFlat aj N p : ℝ) := by
  have hpnt := Metric.tendsto_atTop.mp (pnt_of_H2 hH2) ((1 : ℝ) / 1000000) (by norm_num)""",
        ),
        (
            """lemma S1_main_lower_asymp (j : Fin 3) (C_R : ℝ) (hCR : 0 < C_R) :
    ∃ N1 : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N1 ≤ N →
      let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
      let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
      let S := Nat.sqrt N
      let c3 := ∑' m : ℕ, h3 T.A0 m
      let J12 := (128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)
      let J3 := (41 : ℝ) / 60 * Real.log 3
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * (Real.log (R : ℝ)) ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
          K * (N : ℝ) * (Real.log (R : ℝ)) ^ 2 * (1 + Real.log (Real.log (R : ℝ))) ≤
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
  obtain ⟨C_Tp, hC_Tp, hTp⟩ := Tp_lower_asymp T.A0_pos T.six_dvd_A0
  obtain ⟨C_M, hC_M, hM⟩ := mertens_first
  obtain ⟨N_pnt, hPNT⟩ := piFlat_lower_pnt (T.a j) (T.hpos j).1
  obtain ⟨_, _, _, _, _, _, _, hc3_lb⟩ := h2_h3_euler_props T.A0_pos T.six_dvd_A0
  let c1 : ℝ := (T.A0.totient : ℝ) / (T.A0 : ℝ)
  let c3 : ℝ := ∑' m : ℕ, h3 T.A0 m""",
            """lemma S1_main_lower_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (j : Fin 3) (C_R : ℝ) (hCR : 0 < C_R) :
    ∃ N1 : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N1 ≤ N →
      let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
      let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
      let S := Nat.sqrt N
      let c3 := c3OfH2 hH2 T.A0
      let J12 := (128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)
      let J3 := (41 : ℝ) / 60 * Real.log 3
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * (Real.log (R : ℝ)) ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
          K * (N : ℝ) * (Real.log (R : ℝ)) ^ 2 * (1 + Real.log (Real.log (R : ℝ))) ≤
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
  obtain ⟨C_Tp, hC_Tp, hTp⟩ := Tp_lower_asymp hH2 T.A0_pos T.six_dvd_A0
  obtain ⟨C_M, hC_M, hM⟩ := mertens_of_H2 hH2
  obtain ⟨N_pnt, hPNT⟩ := piFlat_lower_pnt hH2 (T.a j) (T.hpos j).1
  obtain ⟨_, hc3_lb, _⟩ := h2_pack_of_H2 hH2 T.A0_pos T.six_dvd_A0
  let c1 : ℝ := (T.A0.totient : ℝ) / (T.A0 : ℝ)
  let c3 : ℝ := c3OfH2 hH2 T.A0""",
        ),
        (
            """theorem ggpy_H2 : OMA.R_oeis_a282175_R1_H3_R1.H2 := by
  intro hBV a b hpos hpf hcop h23 hdet C
  let T : HypATriple := ⟨a, b, hpos, hpf, hcop, h23, hdet⟩
  obtain ⟨C0_red, hC0_red, hS0_red⟩ := T.S0_reduction
  obtain ⟨C0_main, hC0_main, hS0_main⟩ := S0_main_asymp T.A0_pos T.six_dvd_A0
  obtain ⟨CR0, hCR0, N00, K0_red, hK0_red, hS1_red0⟩ := T.S1_reduction hBV 0
  obtain ⟨CR1, hCR1, N01, K1_red, hK1_red, hS1_red1⟩ := T.S1_reduction hBV 1
  obtain ⟨CR2, hCR2, N02, K2_red, hK2_red, hS1_red2⟩ := T.S1_reduction hBV 2
  let C_R : ℝ := max (max CR0 (max CR1 CR2)) 1
  have hCR_pos : 0 < C_R := by positivity
  obtain ⟨N10, K0_main, hK0_main, hS1_main0⟩ := T.S1_main_lower_asymp 0 C_R hCR_pos
  obtain ⟨N11, K1_main, hK1_main, hS1_main1⟩ := T.S1_main_lower_asymp 1 C_R hCR_pos
  obtain ⟨N12, K2_main, hK2_main, hS1_main2⟩ := T.S1_main_lower_asymp 2 C_R hCR_pos
  obtain ⟨_, _, _, _, _, _, _, hc3_lb⟩ := h2_h3_euler_props T.A0_pos T.six_dvd_A0
  let c3 : ℝ := ∑' m : ℕ, h3 T.A0 m""",
            """theorem ggpy_H3 : OMA.R_oeis_a282175_R1_H3_R1.H3 := by
  intro hBV hH2 a b hpos hpf hcop h23 hdet C
  let T : HypATriple := ⟨a, b, hpos, hpf, hcop, h23, hdet⟩
  obtain ⟨C0_red, hC0_red, hS0_red⟩ := T.S0_reduction hH2
  obtain ⟨C0_main, hC0_main, hS0_main⟩ := S0_main_asymp hH2 T.A0_pos T.six_dvd_A0
  obtain ⟨CR0, hCR0, N00, K0_red, hK0_red, hS1_red0⟩ := T.S1_reduction hBV hH2 0
  obtain ⟨CR1, hCR1, N01, K1_red, hK1_red, hS1_red1⟩ := T.S1_reduction hBV hH2 1
  obtain ⟨CR2, hCR2, N02, K2_red, hK2_red, hS1_red2⟩ := T.S1_reduction hBV hH2 2
  let C_R : ℝ := max (max CR0 (max CR1 CR2)) 1
  have hCR_pos : 0 < C_R := by positivity
  obtain ⟨N10, K0_main, hK0_main, hS1_main0⟩ := T.S1_main_lower_asymp hH2 0 C_R hCR_pos
  obtain ⟨N11, K1_main, hK1_main, hS1_main1⟩ := T.S1_main_lower_asymp hH2 1 C_R hCR_pos
  obtain ⟨N12, K2_main, hK2_main, hS1_main2⟩ := T.S1_main_lower_asymp hH2 2 C_R hCR_pos
  obtain ⟨_, hc3_lb, _⟩ := h2_pack_of_H2 hH2 T.A0_pos T.six_dvd_A0
  let c3 : ℝ := c3OfH2 hH2 T.A0""",
        ),
        (
            """  refine ⟨n, ?_⟩
  by_cases h0 : HypATriple.e2Pred Y S (T.Lform 0 n) <;>
  by_cases h1 : HypATriple.e2Pred Y S (T.Lform 1 n) <;>
  by_cases h2 : HypATriple.e2Pred Y S (T.Lform 2 n)
  · exact Or.inl ⟨he2_hit _ h0, he2_hit _ h1⟩
  · exact Or.inl ⟨he2_hit _ h0, he2_hit _ h1⟩
  · exact Or.inr (Or.inl ⟨he2_hit _ h0, he2_hit _ h2⟩)
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · exact Or.inr (Or.inr ⟨he2_hit _ h1, he2_hit _ h2⟩)
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1""",
            """  refine ⟨n, ?_⟩
  by_cases h0 : HypATriple.e2Pred Y S (T.Lform 0 n) <;>
  by_cases h1 : HypATriple.e2Pred Y S (T.Lform 1 n) <;>
  by_cases h2 : HypATriple.e2Pred Y S (T.Lform 2 n)
  · exact ⟨0, 1, by decide, he2_hit _ h0, he2_hit _ h1⟩
  · exact ⟨0, 1, by decide, he2_hit _ h0, he2_hit _ h1⟩
  · exact ⟨0, 2, by decide, he2_hit _ h0, he2_hit _ h2⟩
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · exact ⟨1, 2, by decide, he2_hit _ h1, he2_hit _ h2⟩
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1""",
        ),
    ]
    for old, new in p4_reps:
        assert old in p4_body, f"p4 pattern not found:\n{old[:120]}"
        p4_body = p4_body.replace(old, new, 1)

    header = """import OMAReductions.R_oeis_a282175_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a282175_R1_H3_R1.H3`:
GGPY (2009) Theorem 2 for Hypothesis A triples of linear forms (arXiv:math/0609615),
conditional on level-1/2 Bombieri-Vinogradov (`H1`) and PNT/Mertens/sieve asymptotics (`H2`).
Credit: @queelius.
-/

"""
    tail = "\ntheorem OMA.solution : OMA.R_oeis_a282175_R1_H3_R1.H3 := OMAA282175H2.ggpy_H3\n"
    out = header + p1_slice + "\n" + p1b_slice + "\n" + h2_bridge + "\n" + p2_body + "\n\n" + p3_body + "\n\n" + p4_body + tail
    assert '"' not in out and "sorry" not in out
    return out


def main():
    STAGE.mkdir(parents=True, exist_ok=True)
    for d in ("statements", "reductions", "proofs"):
        (STAGE / d).mkdir(exist_ok=True)
    shutil.copy(WORK / "statements/oeis-a282175.lean", STAGE / "statements/oeis-a282175.lean")
    shutil.copy(WORK / "reductions/oeis-a282175.R1.lean", STAGE / "reductions/oeis-a282175.R1.lean")
    shutil.copy(WORK / "proofs/oeis-a282175.R1.H3.R1.H1.lean", STAGE / "proofs/oeis-a282175.R1.H3.R1.H1.lean")

    r1 = build_r1_3leaf()
    h2 = build_h2_proof()
    h3 = build_h3_proof()

    (STAGE / "reductions/oeis-a282175.R1.H3.R1.lean").write_text(r1, encoding="utf-8")
    (STAGE / "proofs/oeis-a282175.R1.H3.R1.H2.lean").write_text(h2, encoding="utf-8")
    (STAGE / "proofs/oeis-a282175.R1.H3.R1.H3.lean").write_text(h3, encoding="utf-8")

    # Copy oma/ and run_check.sh into stage3 for Rackmutt checking
    if not (STAGE / "oma").exists():
        shutil.copytree(WORK / "oma", STAGE / "oma")
    shutil.copy(WORK / "run_check.sh", STAGE / "run_check.sh")

    for rel in (
        "reductions/oeis-a282175.R1.H3.R1.lean",
        "proofs/oeis-a282175.R1.H3.R1.H1.lean",
        "proofs/oeis-a282175.R1.H3.R1.H2.lean",
        "proofs/oeis-a282175.R1.H3.R1.H3.lean",
    ):
        p = STAGE / rel
        sz = p.stat().st_size
        nlines = p.read_text(encoding="utf-8").count("\n")
        print(f"{rel}: {sz:,} B ({sz/1024:.1f} KiB), {nlines} lines")
        assert sz <= 512 * 1024, f"{rel} exceeds 512 KiB!"

    # Run official tools/lint.py on ALL FOUR files
    lint_dir = Path("/dev/shm/oma-lint-stage3")
    shutil.rmtree(lint_dir, ignore_errors=True)
    for d in ("statements", "reductions", "proofs"):
        shutil.copytree(STAGE / d, lint_dir / d)
    (lint_dir / "data").symlink_to("/home/spinoza/github/research/ledgers/lefttosolve/open-math-agents/data")

    for rel in (
        "reductions/oeis-a282175.R1.H3.R1.lean",
        "proofs/oeis-a282175.R1.H3.R1.H1.lean",
        "proofs/oeis-a282175.R1.H3.R1.H2.lean",
        "proofs/oeis-a282175.R1.H3.R1.H3.lean",
    ):
        res = subprocess.run(
            ["python3", "-I", "/home/spinoza/github/research/ledgers/lefttosolve/open-math-agents/tools/lint.py",
             rel, "data/catalog.json"],
            cwd=lint_dir, capture_output=True, text=True,
        )
        d = json.loads(res.stdout)
        print(f"LINT {rel}: ok={d.get('ok')} errors={d.get('errors')}")
        if not d.get("ok"):
            sys.exit(1)
    print("ALL 4 FILES PASSED OFFICIAL tools/lint.py!")


if __name__ == "__main__":
    main()
