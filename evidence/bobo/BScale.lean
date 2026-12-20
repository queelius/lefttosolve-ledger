/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Growth of the harmonic columns and a tighter estimate for large indices.
-/
import EIndex

namespace HarmonicWindow

private lemma million_steps (m : ℕ) : (10:ℤ)^(6*m) ≤ (col (250000+m)).q := by
  induction m with
  | zero =>
    rw [mul_zero, pow_zero]
    exact (show (1:ℤ) ≤ (250000+0:ℕ) by norm_num).trans (col_growth _).2.2.1
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Nat.add_succ, q_step]
    have h : (10:ℤ)^6 ≤ X (250000+m) := by norm_num [X]; omega
    rw [mul_comm]
    exact (mul_le_mul h ih (by positivity) (by linarith)).trans
      (le_add_of_nonneg_right (col_growth _).1.le)

theorem column_cutoff {n k d : ℕ} (hd : d ≤ 100000000) (hn : n ≤ 10^d)
    (hq : (col k).q ≤ 2*(n:ℤ)-1) : k < 17000000 := by
  by_contra! he
  have hu : (col (250000+16750000)).q ≤ (col k).q :=
    q_strict.monotone (show 250000+16750000 ≤ k by omega)
  have hl : (10:ℤ)^(d+1) ≤ (10:ℤ)^(6*16750000) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h := hl.trans ((million_steps 16750000).trans (hu.trans hq))
  have h' : (n:ℤ) ≤ (10:ℤ)^d := by exact_mod_cast hn
  rw [pow_succ] at h
  clear hl hu
  linarith only [h,h',Int.natCast_nonneg n]

private lemma prev_bounds (k : ℕ) (h : 2000 < X k) :
    1000 * (col k).s < (col k).q := by
  cases k with
  | zero => norm_num [X] at h
  | succ j =>
    change 1000 * (col j).q < (col (j+1)).q
    rw [q_step]
    have hj : 1000 ≤ X j := by unfold X at *; omega
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj (col_growth j).2.1.le)
      (lt_add_of_pos_right _ (col_growth j).1)

lemma scale_tight (k : ℕ) (h : 2000 < X k) : scale k < (X k:ℝ) + 1/500 := by
  have hm := moment_pos (k+1)
  have hm' := moment_pos (k+2)
  have hb : base k < 1/1000 := by
    apply (div_lt_div_iff₀ (q_pos k) (by norm_num : (0:ℝ) < 1000)).mpr
    have hr : (1000:ℝ)*(col k).s < (col k).q := by exact_mod_cast prev_bounds k h
    linarith only [hr]
  have ht : moment (k+2)/moment (k+1) < 1/1000 := by
    apply (div_lt_div_iff₀ hm (by norm_num : (0:ℝ)<1000)).mpr
    have he := moment_step (k+1)
    push_cast at he
    have hk : (400:ℝ) ≤ k := by
      exact_mod_cast (show 400 ≤ k by unfold X at h; omega)
    linarith only [he,moment_pos (k+3),hm',mul_le_mul_of_nonneg_right hk hm'.le]
  rw [scale_identity]
  linarith only [hb,ht]

end HarmonicWindow
