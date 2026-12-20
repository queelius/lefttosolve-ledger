/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
A fourth-order lower bound complementing the harmonic midpoint lemma.
-/
import EMidpoint

namespace HarmonicWindow
open Real Set Finset
noncomputable section

private def remainder (s : ℝ) : ℝ :=
  (2*s)/(1+s) - log (1+2*s) + (s^2-s^2/(1+2*s)^2)/6 -
    (s^4-s^4/(1+2*s)^4)/16

private def poly (s : ℝ) : ℝ :=
  26+156*s+194*s^2-264*s^3-688*s^4-432*s^5-96*s^6

private lemma remDeriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt remainder (s^4*poly s/(12*(1+s)^2*(1+2*s)^5)) s := by
  have h := hasDerivAt_id' s
  have h1 := (h.const_mul 2).const_add 1
  have h2 := (h.const_mul 2).div (h.const_add 1) (by positivity)
  have h3 := h1.log (by positivity)
  have h4 := ((h.fun_pow 2).sub ((h.fun_pow 2).div (h1.fun_pow 2) (by positivity))).div_const 6
  have h5 := ((h.fun_pow 4).sub ((h.fun_pow 4).div (h1.fun_pow 4) (by positivity))).div_const 16
  convert! ((h2.sub h3).add h4).sub h5 using 1
  try dsimp
  unfold poly
  field_simp
  ring

private lemma remNonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/3) : 0 ≤ remainder s := by
  have mono : MonotoneOn remainder (Set.Icc 0 (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) (1/3))
    · exact fun t ht => (remDeriv ht.1).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (remDeriv (show t ∈ Set.Icc (0:ℝ) (1/3) from interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ⟨h,h'⟩ : t ∈ Set.Icc (0:ℝ) (1/3) := interior_subset ht
      have hp : 0 ≤ poly t := by
        unfold poly
        linarith only [h, sq_nonneg t, mul_le_mul_of_nonneg_right h' (sq_nonneg t),
          mul_le_mul_of_nonneg_right h' (show 0 ≤ t^3 by positivity),
          mul_le_mul_of_nonneg_right h' (show 0 ≤ t^4 by positivity),
          mul_le_mul_of_nonneg_right h' (show 0 ≤ t^5 by positivity)]
      rw [(remDeriv h).deriv]
      positivity
  simpa [remainder] using mono ⟨le_rfl, by norm_num⟩ ⟨hs, hs'⟩ hs

private def before (j : ℕ) := 2*(j : ℝ)-1
private def profile (s : ℝ) := log s + (1/s^2)/6 - (1/s^4)/16

private lemma one_lower (j : ℕ) (hj : 2 ≤ j) :
    profile (before (j+1)) - profile (before j) ≤ (j : ℝ)⁻¹ := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hv : 0 < before j := by unfold before; linarith
  have hu : 0 < before (j+1) := by unfold before; push_cast; linarith
  have eq : 1+2*(before j)⁻¹ = before (j+1)/before j := by
    field_simp
    unfold before
    push_cast
    ring
  have hb : (before j)⁻¹ ≤ 1/3 := by
    rw [← one_div]
    gcongr
    unfold before
    linarith
  have he : remainder (before j)⁻¹ =
      (j:ℝ)⁻¹ - (profile (before (j+1))-profile (before j)) := by
    unfold remainder profile
    rw [eq, log_div hu.ne' hv.ne']
    have hdiv : 1+(before j)⁻¹ = (2*(j:ℝ))/before j := by
      field_simp
      unfold before
      ring
    rw [hdiv]
    have hj0 : 0 < (j:ℝ) := by linarith
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ remNonneg (inv_nonneg.mpr hv.le) hb :
    0 ≤ (j:ℝ)⁻¹ - (profile (before (j+1))-profile (before j)))

theorem strong_midpoint (n l : ℕ) (hn : 2 ≤ n) (hl : n ≤ l) :
    let v := 2*(n:ℝ)-1
    let u := 2*(l:ℝ)+1
    (1/v^4-1/u^4)/16 ≤ block n l - log (u/v) - (1/u^2-1/v^2)/6 := by
  have h : ∑ j ∈ Ico n (l+1), (profile (before (j+1))-profile (before j)) ≤
      ∑ j ∈ Ico n (l+1), (j:ℝ)⁻¹ :=
    sum_le_sum fun j hj => one_lower j (hn.trans (mem_Ico.mp hj).1)
  have tel (m : ℕ) (hm : n ≤ m) : ∑ j ∈ Ico n m, (profile (before (j+1))-profile (before j)) =
      profile (before m)-profile (before n) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi, ih]
      ring
  rw [tel _ (Nat.le.step hl), show Finset.Ico n (l+1) = Finset.Icc n l by ext i; simp] at h
  have hv : 0 < before n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold before
    linarith
  have hu : 0 < 2*(l:ℝ)+1 := by positivity
  rw [show before (l+1) = 2*(l:ℝ)+1 by unfold before; push_cast; ring] at h
  unfold before at hv
  dsimp only
  rw [log_div hu.ne' hv.ne']
  unfold profile before at h
  unfold block
  linarith only [h]

end
end HarmonicWindow
