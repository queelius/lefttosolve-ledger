/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Two-sided enclosure at the argument of the floor in OEIS A136616.
-/
import BLower
import BScalar
import EApprox

namespace HarmonicWindow
open Real
noncomputable section

def cantrell (n : ℕ) : ℝ :=
  (exp 1 * (2*(n:ℝ)-1)-1)/2 + c/(2*(n:ℝ)-1)

def correction (n : ℕ) : ℝ := 1/(2*(2*(n:ℝ)-1)^3)

theorem cantrell_bridge (n l : ℕ) (hn : 2 ≤ n) (hl : n ≤ l) :
    (cantrell n ≤ (l:ℝ) → 1 < block n l) ∧
    ((l:ℝ) ≤ cantrell n → block n l - 1 ≤ 1/(4*(2*(n:ℝ)-1)^4)) ∧
    ((l:ℝ) ≤ cantrell n-correction n → block n l < 1) := by
  let v := 2*(n:ℝ)-1
  let u := 2*(l:ℝ)+1
  let b := exp 1
  let p := 1/b^2
  let r := u/(b*v)
  let w := v^2/u^2
  let t := 1/v^2
  have hv : 3 ≤ v := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold v
    linarith
  have hv0 : 0 < v := by linarith
  have hu : v ≤ u := by
    have : (n:ℝ) ≤ l := by exact_mod_cast hl
    unfold v u
    linarith
  have hu0 : 0 < u := by linarith
  have hb : 0 < b := exp_pos _
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/7 := by
    unfold p
    gcongr
    unfold b
    nlinarith [elow]
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/9 := by unfold t; gcongr; nlinarith
  have hr : 0 < r := by unfold r; positivity
  have hw : w*r^2 = p := by unfold w r p; field_simp
  have hw' : 0 ≤ w := by unfold w; positivity
  have hw1 : w ≤ 1 := by
    unfold w
    rw [div_le_iff₀ (by positivity : 0 < u^2), one_mul]
    gcongr
  have hlog : log r = log (u/v)-1 := by
    rw [show r = (u/v)/b by unfold r; field_simp, log_div (by positivity) hb.ne',
      show log b = 1 by exact log_exp 1]
  have hbase : log r + t*(w-1)/6 = log (u/v)-1+(1/u^2-1/v^2)/6 := by
    rw [hlog]
    unfold w t
    field_simp
  have hlo : log r + t*(w-1)/6 + t^2*(1-w^2)/16 ≤ block n l-1 := by
    have h := strong_midpoint n l hn hl
    change (1/v^4-1/u^4)/16 ≤ block n l - log (u/v) - (1/u^2-1/v^2)/6 at h
    rw [hbase, show t^2*(1-w^2) = 1/v^4-1/u^4 by unfold t w; field_simp]
    linarith only [h]
  have hhi : log r + t*(w-1)/6 + t^2/4 ≥ block n l-1 := by
    have h := (midpoint n l (by omega) hl).2
    change block n l - log (u/v) - (1/u^2-1/v^2)/6 ≤ (1/v^4)/4 at h
    rw [hbase, show t^2 = 1/v^4 by unfold t; field_simp]
    linarith only [h]
  have hs := cantrell_scalar hp hp' ht ht' hr hw hw' hw1 hlo hhi
  have hden := mul_pos hb hv0
  have ha : (1+(1-p)/6*t)*(b*v) = 2*cantrell n+1 := by
    change (1+(1-p)/6*t)*(b*v) = 2*((b*v-1)/2+(b-1/b)/12/v)+1
    unfold p t
    field_simp
    ring
  have hd : t^2/3*(b*v) ≤ 2*correction n := by
    change (1/v^2)^2/3*(b*v) ≤ 2*(1/(2*v^3))
    field_simp
    unfold b
    linarith [ehigh]
  refine ⟨fun h => sub_pos.mp (hs.1 ((le_div_iff₀ hden).mpr ?_)), fun h => ?_, fun h => ?_⟩
  · rw [ha]
    unfold u
    linarith only [h]
  · have h' : r ≤ 1+(1-p)/6*t := by
      apply (div_le_iff₀ hden).mpr
      rw [ha]
      unfold u
      linarith only [h]
    convert hs.2.1 h' using 1
    change 1/(4*v^4) = (1/v^2)^2/4
    field_simp
  · apply sub_neg.mp
    apply hs.2.2
    apply (div_le_iff₀ hden).mpr
    rw [sub_mul, ha]
    unfold u
    linarith only [h, hd]

end
end HarmonicWindow
