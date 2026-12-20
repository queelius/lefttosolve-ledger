/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Finite initial segment, checked with natural numbers and a common denominator.
-/
import EApprox

namespace HarmonicWindow
open Real Finset
noncomputable section

private def M := Nat.factorial 94
private def S : ℕ → ℕ
  | 0 => 0
  | i+1 => S i + M / (i+1)
private def cut (n : ℕ) := (2718*(2*n-1)+1000)/2000
private def good (n : ℕ) : Prop :=
  n ≤ cut n - 1 ∧ cut n ≤ 94 ∧
    5*n^2*(S (n-1)+M)+M ≤ 5*n^2*S (cut n) ∧
    20*n^2*S (cut n-1)+M ≤ 20*n^2*(S (n-1)+M)
private instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma initial : ∀ i : Fin 34, good (i.val+2) := by decide +kernel

private lemma scale_block (n l : ℕ) (hn : 1 ≤ n) (hl : n ≤ l) (hu : l ≤ 94) :
    (M:ℝ) * block n l = (S l:ℝ) - S (n-1) := by
  have pr (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 94) :
      (S j:ℝ) - S (j-1) = (M:ℝ) * (j:ℝ)⁻¹ := by
    cases j with
    | zero => omega
    | succ k =>
      have h : M / (k+1) * (k+1) = M := Nat.div_mul_cancel (Nat.dvd_factorial hj hj')
      have ht : ((M / (k+1) : ℕ):ℝ) * (↑(k+1 : ℕ):ℝ) = M := by exact_mod_cast h
      rw [S, Nat.cast_add, Nat.succ_sub_one, add_sub_cancel_left, ← div_eq_mul_inv]
      exact (eq_div_iff (by positivity)).mpr ht
  unfold block
  rw [Finset.mul_sum, ← show Finset.Ico n (l+1) = Finset.Icc n l by ext i; simp]
  have sum (m : ℕ) (hm : n ≤ m) (hm' : m ≤ l+1) :
      ∑ j ∈ Ico n m, (M:ℝ) * (j:ℝ)⁻¹ = (S (m-1):ℝ) - S (n-1) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi, ih (by omega), ← pr i (by omega) (by omega),
        Nat.succ_sub_one]
      ring
  exact sum (l+1) (by omega) le_rfl

lemma block_mono (n : ℕ) : Monotone (block n) := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg
  · exact Icc_subset_Icc le_rfl hij
  · intros
    positivity

theorem window_start (n l : ℕ) (hn : 2 ≤ n) (hz : 0 < Z n l ∧ Z n l ≤ 1) : 36 ≤ n := by
  by_contra! hsmall
  have h := initial ⟨n-2, by omega⟩
  change good (n-2+2) at h
  rw [Nat.sub_add_cancel hn] at h
  obtain ⟨hc,hu,hi,lo⟩ := h
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.factorial_pos 94
  have he : (5:ℝ) < 2*exp 1 := by linarith [elow]
  unfold Z at hz
  by_cases hl : cut n ≤ l
  · have h' : 5*(n:ℝ)^2*((S (n-1):ℝ)+M)+M ≤ 5*(n:ℝ)^2*S (cut n) := by exact_mod_cast hi
    have s := scale_block n (cut n) (by omega) (by omega) hu
    have h₁ : 1 ≤ 5*(n:ℝ)^2*(block n (cut n)-1) := by
      apply le_of_mul_le_mul_left _ hM
      rw [sub_eq_iff_eq_add.mp s.symm] at h'
      linarith
    have h₂ : 1 ≤ 5*((n:ℝ)^2*(block n l-1)) := by
      linarith [mul_le_mul_of_nonneg_left (block_mono n hl) (sq_nonneg (n:ℝ))]
    linarith [cbound.1, mul_lt_mul_of_pos_right he
      (show (0:ℝ) < (n:ℝ)^2*(block n l-1) by linarith)]
  · have h' : 20*(n:ℝ)^2*S (cut n-1)+M ≤ 20*(n:ℝ)^2*((S (n-1):ℝ)+M) := by exact_mod_cast lo
    have s := scale_block n (cut n-1) (by omega) hc (by omega)
    have h₁ : 20*(n:ℝ)^2*(block n (cut n-1)-1) ≤ -1 := by
      apply le_of_mul_le_mul_left _ hM
      rw [sub_eq_iff_eq_add.mp s.symm] at h'
      linarith
    have h₂ : 20*((n:ℝ)^2*(block n l-1)) ≤ -1 := by
      linarith [mul_le_mul_of_nonneg_left (block_mono n (show l ≤ cut n-1 by omega))
        (sq_nonneg (n:ℝ))]
    linarith [cbound.2, mul_lt_mul_of_neg_right he
      (show (n:ℝ)^2*(block n l-1) < 0 by linarith)]

end
end HarmonicWindow
