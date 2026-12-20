import Phase
import Inverse

/- Based in part on phase_pole_fits from Tomás Correia, PoleInverse.lean,
   with the MIT notice in Amplitude.lean. Retain the fourth correction. -/

namespace AMMSidon
noncomputable section
open ArctanPole Real Five

def Observed (K l z : ℝ) : Prop := ∃ h : ℝ, |h| ≤ K ∧ z*l = expansion (l^2) h

theorem observed_unique {K T x y : ℝ} (ht : 0 < T) (hb : 2*K < T^9)
    (hx : Observed K T⁻¹ (x+1/2)) (hy : Observed K T⁻¹ (y+1/2)) :
    |x-y| < 1 := by
  obtain ⟨e,he,xe⟩ := hx
  obtain ⟨f,hf,yf⟩ := hy
  have hd : x-y = (e-f)/T^9 := by
    have h : (x-y)*T⁻¹ = (T⁻¹)^10 * (e-f) := by
      unfold expansion at xe yf
      linear_combination xe - yf
    field_simp at h ⊢
    linarith
  rw [hd,abs_div,abs_of_pos (by positivity : 0 < T^9),div_lt_one (by positivity)]
  exact (abs_sub _ _).trans_lt ((add_le_add he hf).trans_lt (by linarith only [hb]))

theorem local_parameters {z p C : ℝ} (hz : 0 < z)
    (hnear : |p - (C + ArctanPole.midpoint z)| ≤ 100000000*(1/z^2)^5) :
    ∃ h : ℝ, |h| ≤ 100000000 ∧ p-C-log z = ev (1/z^2) (logarithm h) := by
  let s := 1/z^2
  have hs : 0 < s^5 := by unfold s; positivity
  use (p - (C + ArctanPole.midpoint z))/s^5
  constructor
  · rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  · simp only [ev, logarithm, ArctanPole.midpoint, s]
    field_simp
    ring

set_option maxHeartbeats 900000 in
theorem phase_pole_fits :
    ∃ K C : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (p : ℝ), 100000 ≤ n → |phase n-p| ≤ 1/(n:ℝ)^10 →
      Observed K (exp (p-C))⁻¹ ((n:ℝ)+1/2) ∧ |p-C-log n| ≤ 2 := by
  obtain ⟨C,hC⟩ := phase_midpoint
  obtain ⟨K,hK,hfit⟩ := inverse_fit
  refine ⟨K,C,hK,?_⟩
  intro n p hn hnear
  let z : ℝ := (n:ℝ)+1/2
  have hn' : 100000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hsmall : 1000000000*(1/z^2) ≤ 1 := by
    field_simp
    have : 100000 ≤ z := by dsimp only [z]; linarith
    nlinarith
  have hz2 : z ≤ 2*(n:ℝ) := by unfold z; linarith
  have hcomp : 50001/(n:ℝ)^10 ≤ 100000000*(1/z^2)^5 := by
    have hp := pow_le_pow_left₀ hz.le hz2 10
    field_simp
    nlinarith only [hp, pow_pos hn0 10]
  have hnear' : |p - (C + ArctanPole.midpoint z)| ≤ 100000000*(1/z^2)^5 := by
    apply le_trans _ hcomp
    obtain ⟨h₁,h₂⟩ := hC n (by omega)
    change 0 ≤ phase n-(C+ArctanPole.midpoint z) at h₁
    change phase n-(C+ArctanPole.midpoint z) ≤ 50000/(n:ℝ)^10 at h₂
    obtain ⟨h₃,h₄⟩ := abs_le.mp hnear
    apply abs_le.mpr
    simp only [div_eq_mul_inv,one_mul] at h₂ h₃ h₄ ⊢
    have hp : 0 ≤ ((n:ℝ)^10)⁻¹ := by positivity
    constructor <;> linarith
  obtain ⟨h,hh,hw⟩ := local_parameters hz hnear'
  have hs : 0 < 1/z^2 := by positivity
  constructor
  · obtain ⟨e,he,hy⟩ := hfit _ h hs hsmall hh
    have hu : exp (-ev (1/z^2) (logarithm h)) = z*(exp (p-C))⁻¹ := by
      rw [←hw, neg_sub, exp_sub, exp_log hz, div_eq_mul_inv]
    rw [hu,show 1/z^2*(z*(exp (p-C))⁻¹)^2 = ((exp (p-C))⁻¹)^2 by field_simp] at hy
    exact ⟨e,he,hy⟩
  · have hw' : |p-C-log z| ≤ 1 := by rw [hw]; exact (logarithm_small hs hsmall hh).trans hsmall
    have hlog : log (n:ℝ) ≤ log z := Real.log_le_log hn0 (by unfold z; linarith)
    have hupper := Real.log_le_log hz hz2
    rw [Real.log_mul (by norm_num) hn0.ne'] at hupper
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    obtain ⟨hw1,hw2⟩ := abs_le.mp hw'
    apply abs_le.mpr
    constructor <;> linarith

#print axioms phase_pole_fits

end
end AMMSidon
