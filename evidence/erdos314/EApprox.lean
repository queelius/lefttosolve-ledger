/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Rescale the midpoint error and compare the resulting window to v(u-ev).
-/
import EMidpoint

namespace HarmonicWindow
open Real
noncomputable section

def c : ℝ := (exp 1-1/exp 1)/12
def Z (n l : ℕ) : ℝ := c + 2 * exp 1 * (n:ℝ)^2 * (block n l-1)

lemma elow : (2718:ℝ)/1000 < exp 1 := by linarith [exp_one_gt_d9]
lemma ehigh : exp 1 < (2719:ℝ)/1000 := by linarith [exp_one_lt_d9]
lemma cbound : 0 < c ∧ c < 1/5 := by
  have h : 0 < exp 1 := exp_pos _
  have a : 1/3 < 1/exp 1 := by gcongr; linarith [ehigh]
  have b : 1/exp 1 < (1:ℝ) := by rw [div_lt_iff₀ h]; linarith [elow]
  unfold c
  constructor <;> linarith [elow,ehigh]

private lemma smalllog {p t x z c b d : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/71) (hp : 2718/1000 < p) (hp' : p < 2719/1000)
    (hx : 1 ≤ x)
    (hd : 0 ≤ d) (hd' : d ≤ t^4/4)
    (hz : z = c+p/2*(1+t)^2*b)
    (hb : b*t^2 = log (x/p) + (t^2/x^2-t^2)/6 + d)
    (win : -1 ≤ z-c ∧ z-c ≤ 1) : |x-p| < 3*t^2 := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hd2 : d ≤ t^2/100 := by
    have hh : t^2 ≤ 1/1000 := by nlinarith only [ht,ht']
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
  have hu : p/2*(1+t)^2 ≥ 13/10 := by
    have tt : 1 ≤ (1+t)^2 := by nlinarith
    nlinarith
  have hs : -4/5 < b ∧ b < 4/5 := by
    constructor
    · by_contra! h
      nlinarith [win.1]
    · by_contra! h
      nlinarith [win.2]
  have hl : t^2/x^2 ≤ t^2 := div_le_self (sq_nonneg _) (by nlinarith)
  have hg : -t^2 < log (x/p) ∧ log (x/p) < t^2 := by
    have ha := mul_lt_mul_of_pos_right hs.1 (sq_pos_of_pos ht)
    have hb' := mul_lt_mul_of_pos_right hs.2 (sq_pos_of_pos ht)
    constructor <;> linarith [show 0 ≤ t^2/x^2 by positivity, sq_pos_of_pos ht]
  have xl := (hg.1.trans_le (log_le_sub_one_of_pos (div_pos hx0 hp0)))
  have xu := (one_sub_inv_le_log_of_pos (div_pos hx0 hp0)).trans_lt hg.2
  rw [inv_div] at xu
  have l : -(p*t^2) < x-p := by
    have h := mul_lt_mul_of_pos_right xl hp0
    rw [sub_mul, div_mul_cancel₀ _ hp0.ne'] at h
    linarith
  have u : x-p < x*t^2 := by
    have h := mul_lt_mul_of_pos_right xu hx0
    rw [sub_mul, div_mul_cancel₀ _ hx0.ne'] at h
    linarith
  have small : t^2 ≤ 1/1000 := by nlinarith only [ht,ht']
  have hx3 : x < 3 := by nlinarith [mul_le_mul_of_nonneg_left small hx0.le]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma log_error {p t x w : ℝ} (ht : 0 < t) (hp : 2 < p)
    (hx : 2 < x) (hw : |w| ≤ 3) (he : x-p = w*t^2) :
    w-5*t^2 ≤ p*log (x/p)/t^2 ∧ p*log (x/p)/t^2 ≤ w := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have ht2 := sq_pos_of_pos ht
  constructor
  · rw [le_div_iff₀ ht2]
    have h := one_sub_inv_le_log_of_pos (div_pos hx0 hp0)
    rw [inv_div] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h hp0.le)
    have h1 : p * (1 - p / x) = w*t^2 - w^2*t^4/x := by
      field_simp
      rw [show x = p+w*t^2 by linarith]
      ring
    rw [h1]
    have h2 : w^2 ≤ 9 := by
      have h3 := abs_le.mp hw
      nlinarith [h3.1,h3.2]
    have h4 : w^2*t^4/x ≤ 5*t^4 := by
      rw [div_le_iff₀ hx0]
      nlinarith only [mul_le_mul_of_nonneg_right (show w^2 ≤ 5*x by linarith)
        (show 0 ≤ t^4 by positivity)]
    linarith
  · rw [div_le_iff₀ ht2]
    apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx0 hp0)) hp0.le)
    rw [mul_sub, mul_div_cancel₀ _ hp0.ne']
    linarith

private lemma reciprocal_error {p x t w : ℝ} (ht : 0 < t)
    (hp : 2 < p) (hp' : p < 3) (hx : 2 < x) (hx' : x < 3)
    (hw : |w| ≤ 3) (he : x-p=w*t^2) :
    |p/6*(1/x^2-1/p^2)| ≤ t^2 := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < p := by linarith
  have h : p/6*(1/x^2-1/p^2) = -(w*t^2*(x+p))/(6*p*x^2) := by
    field_simp
    rw [show x = p+w*t^2 by linarith]
    ring
  rw [h, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 6*p*x^2), abs_mul,
    abs_of_pos (by linarith : 0 < x+p), abs_mul, abs_of_pos (sq_pos_of_pos ht),
    div_le_iff₀ (by positivity : 0 < 6*p*x^2)]
  have h0 : 4 < x^2 := by nlinarith
  have h1 : |w| *(x+p) ≤ 6*p*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ x+p by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]

private lemma approx_scalar {p t x w z c b d : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/71) (hp : 2718/1000 < p) (hp' : p < 2719/1000)
    (hc : 0 < c) (hc' : c < 1/5) (hce : c = (p-1/p)/12)
    (he : x-p = w*t^2) (hd : 0 ≤ d) (hd' : d ≤ t^4/4)
    (hz : z = c+p/2*(1+t)^2*b)
    (hb : b*t^2 = log (x/p) + (t^2/x^2-t^2)/6 + d)
    (hw : |w| ≤ 3) : |z-w/2| < 4*t := by
  have ht2 := sq_pos_of_pos ht
  have hp0 : 2 < p := by linarith
  have hp3 : p < 3 := by linarith
  have hwp := abs_le.mp hw
  have hh : t^2 ≤ 1/1000 := by nlinarith only [ht,ht']
  have hx₁ : 2 < x := by linarith only [he,hp,hh,mul_le_mul_of_nonneg_right hwp.1 ht2.le]
  have hx₂ : x < 3 := by linarith only [he,hp',hh,mul_le_mul_of_nonneg_right hwp.2 ht2.le]
  have hlog := log_error ht hp0 hx₁ hw he
  have herr := abs_le.mp (reciprocal_error ht hp0 hp3 hx₁ hx₂ hw he)
  have heq : p*b = p*log (x/p)/t^2 - 2*c + p/6*(1/x^2-1/p^2)+p*d/t^2 := by
    have hp₀ : 0 < p := by linarith
    rw [hce, show b = (log (x/p) + (t^2/x^2-t^2)/6 + d)/t^2 from
      (eq_div_iff ht2.ne').mpr hb]
    field_simp
    ring
  have hde : p*d/t^2 ≤ t^2 := by
    rw [div_le_iff₀ ht2]
    nlinarith [show 0 ≤ t^4 by positivity]
  have hde' : 0 ≤ p*d/t^2 := div_nonneg (mul_nonneg (by linarith) hd) ht2.le
  have ha : |p*b-(w-2*c)| ≤ 6*t^2 := by
    rw [abs_le]
    constructor <;> linarith [hlog.1,hlog.2,herr.1,herr.2]
  have hwc : |w-2*c| ≤ 17/5 := by rw [abs_le]; constructor <;> linarith [hwp.1,hwp.2]
  have h1 : 0 ≤ (1+t)^2-1 := by nlinarith only [ht]
  have h2 : (1+t)^2-1 ≤ 21/10*t := by nlinarith only [ht,ht']
  have h3 : (1+t)^2 ≤ 11/10 := by linarith only [h2,ht']
  have sub : 2*(z-w/2) = (1+t)^2*(p*b-(w-2*c))+((1+t)^2-1)*(w-2*c) := by
    rw [hz]; ring
  have bound : |2*(z-w/2)| < 8*t := by
    rw [sub]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (11/10)*(6*t^2)+(21/10*t)*(17/5) := by gcongr
      _ < 8*t := by nlinarith only [ht,ht']
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at bound
  linarith

theorem harmonic_bridge_centered (n l : ℕ) (hn : 36 ≤ n) (hl : n ≤ l) :
    let v := 2*(n:ℝ)-1
    let u := 2*(l:ℝ)+1
    let w := v*(u-exp 1*v)
    (-1 ≤ Z n l - c ∧ Z n l - c ≤ 1 → |w| ≤ 3) ∧
    (|w| ≤ 3 → |Z n l-w/2| < 4/v) := by
  let v := 2*(n:ℝ)-1
  let u := 2*(l:ℝ)+1
  let p := exp 1
  let x := u/v
  let t := 1/v
  let w := v*(u-p*v)
  let b := (block n l-1)*v^2
  let d := block n l-log (u/v)-(1/u^2-1/v^2)/6
  have hv : 71 ≤ v := by
    have : (36:ℝ) ≤ n := by exact_mod_cast hn
    unfold v
    linarith
  have hv0 : 0 < v := by linarith
  have hu : v ≤ u := by
    have : (n:ℝ) ≤ l := by exact_mod_cast hl
    unfold v u
    linarith
  have hu0 : 0 < u := by linarith
  have hx : 1 ≤ x := (one_le_div hv0).mpr hu
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/71 := by unfold t; gcongr
  have hp0 : 0 < p := exp_pos _
  have hb : b*t^2 = log (x/p) + (t^2/x^2-t^2)/6 + d := by
    rw [log_div (by linarith : x ≠ 0) hp0.ne', show log p = 1 by exact log_exp 1]
    unfold b d t x
    field_simp
    ring
  have hz : Z n l = c+p/2*(1+t)^2*b := by
    unfold Z t b p
    field_simp
    unfold v
    ring
  have he : x-p = w*t^2 := by unfold x w t; field_simp
  have mid := midpoint n l (by omega) hl
  have hd' : d ≤ t^4/4 := by simpa only [d,t,v,u,one_div, inv_pow] using mid.2
  constructor
  · intro win
    have hs := smalllog ht ht' elow ehigh hx mid.1 hd' hz hb win
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg t)] at hs
    exact (lt_of_mul_lt_mul_right hs (sq_nonneg t)).le
  · intro hw
    have h := approx_scalar ht ht' elow ehigh cbound.1 cbound.2 rfl he mid.1 hd' hz hb hw
    rwa [show 4*t=4/v by unfold t; ring] at h

theorem harmonic_bridge (n l : ℕ) (hn : 36 ≤ n) (hl : n ≤ l) :
    let v := 2*(n:ℝ)-1
    let u := 2*(l:ℝ)+1
    let w := v*(u-exp 1*v)
    (0 < Z n l ∧ Z n l ≤ 1 → |w| ≤ 3) ∧
    (|w| ≤ 3 → |Z n l-w/2| < 4/v) := by
  have h := harmonic_bridge_centered n l hn hl
  refine ⟨fun hz => h.1 ?_, h.2⟩
  constructor <;> linarith [cbound.1, cbound.2]

end
end HarmonicWindow
