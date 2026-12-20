/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Scalar inequalities for the Cantrell approximation.
-/
import Mathlib

namespace HarmonicWindow
open Real
noncomputable section

private lemma positive_side {p t r w : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/7) (ht : 0 < t) (ht' : t ≤ 1/9)
    (hw : w*r^2 = p) (hw' : 0 ≤ w) (hr : 1+(1-p)/6*t ≤ r) :
    0 < log r + t*(w-1)/6 + t^2*(1-w^2)/16 := by
  let a := (1-p)/6
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ 1/6 := by unfold a; linarith
  change 1+a*t ≤ r at hr
  have hr1 : 1 ≤ r := by linarith [mul_pos ha ht]
  have hr0 : 0 < r := by linarith
  have hwp : w ≤ p := by nlinarith only [hw,
    mul_le_mul_of_nonneg_left (show 1 ≤ r^2 by nlinarith) hw']
  let z := 1-r⁻¹
  have hz : z ≤ log r := one_sub_inv_le_log_of_pos hr0
  have hz' : a*t-(a*t)^2 ≤ z := by
    have hu : r⁻¹ ≤ 1/(1+a*t) := by rw [← one_div]; gcongr
    have he : 1/(1+a*t) ≤ 1-(a*t-(a*t)^2) := by
      rw [div_le_iff₀ (by positivity : 0 < 1+a*t)]
      linarith only [show 0 ≤ (a*t)^3 by positivity]
    unfold z
    linarith
  have hwz : p*(1-2*z) ≤ w := by
    have h1 : w = p*(1-z)^2 := by
      unfold z
      rw [← hw]
      field_simp
      ring
    linarith only [h1, mul_nonneg hp (sq_nonneg z)]
  have hd : t^2/20 ≤ t^2*(1-w^2)/16 := by
    have he : 4/5 ≤ 1-w^2 := by nlinarith only [hw', hwp, hp', show w ≤ 1/7 by linarith]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]
  have hl : (1-t*p/3)*(a*t-(a*t)^2) ≤ (1-t*p/3)*z :=
    mul_le_mul_of_nonneg_left hz' (by nlinarith)
  have corr : 0 < (1-t*p/3)*(a*t-(a*t)^2)-a*t+t^2/20 := by
    have small : a^2+a*p/3 < 1/20 := by
      nlinarith only [ha, ha', hp, hp', mul_le_mul ha' hp' hp (by norm_num)]
    linarith only [mul_lt_mul_of_pos_right small (sq_pos_of_pos ht),
      show 0 ≤ t^3*p*a^2 by positivity]
  have ee : a = (1-p)/6 := rfl
  linarith only [corr, hl, hz, hd, mul_le_mul_of_nonneg_left hwz ht.le,
    congrArg (fun x : ℝ => x*t) ee]

theorem cantrell_scalar {p t r w y : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/7) (ht : 0 < t) (ht' : t ≤ 1/9)
    (hr : 0 < r) (hw : w*r^2 = p) (hw' : 0 ≤ w) (hw1 : w ≤ 1)
    (hlo : log r + t*(w-1)/6 + t^2*(1-w^2)/16 ≤ y)
    (hhi : y ≤ log r + t*(w-1)/6 + t^2/4) :
    (1+(1-p)/6*t ≤ r → 0 < y) ∧
    (r ≤ 1+(1-p)/6*t → y ≤ t^2/4) ∧
    (r ≤ 1+(1-p)/6*t-t^2/3 → y < 0) := by
  refine ⟨fun h => lt_of_lt_of_le (positive_side hp hp' ht ht' hw hw' h) hlo, ?_⟩
  have hlog := log_le_sub_one_of_pos hr
  rcases le_total 1 r with hr1|hr1
  · have hwp : w ≤ p := by nlinarith only [hw,
      mul_le_mul_of_nonneg_left (show 1 ≤ r^2 by nlinarith) hw']
    constructor <;> intro h <;>
      linarith only [hlog, hhi, h, mul_le_mul_of_nonneg_left hwp ht.le, sq_pos_of_pos ht]
  · have hwq : w-p ≤ 2*(1-r) := by
      have h1 : w*(1-r^2) ≤ 1*(1-r^2) :=
        mul_le_mul_of_nonneg_right hw1 (by nlinarith)
      linarith only [hw, h1, sq_nonneg (1-r)]
    have hy : y < 0 := by
      linarith only [hlog, hhi, mul_le_mul_of_nonneg_left hwq ht.le,
        mul_le_mul_of_nonneg_right hp' ht.le, mul_le_mul_of_nonneg_right ht' ht.le,
        mul_le_mul_of_nonneg_right (show t ≤ 3 by linarith) (sub_nonneg.mpr hr1), ht]
    exact ⟨fun _ => by linarith [sq_nonneg t], fun _ => hy⟩

end
end HarmonicWindow
