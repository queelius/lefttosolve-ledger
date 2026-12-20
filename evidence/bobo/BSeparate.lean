/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Separate the odd square from the threshold and transfer to the harmonic block.
-/
import BScale
import BBands

namespace HarmonicWindow
noncomputable section

private lemma compare_sq {x s v y a b : ℝ}
    (hw : x < s) (hs : 0 < s) (hv : 0 < v)
    (ha : s ≤ 2*v^2*a) (hb : (s-x)*c ≤ b)
    (h : y+a < x*c ∨ x*c+b < y) :
    (y < x*c ∧ y/s < c-1/(2*v^2)) ∨ (x*c < y ∧ c < y/s) := by
  rcases h with h|h
  · have hp : 0 < a := pos_of_mul_pos_right (hs.trans_le ha) (by positivity)
    have he : (1/(2*v^2))*s ≤ a := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
      exact ha
    left
    refine ⟨by linarith, (div_lt_iff₀ hs).mpr ?_⟩
    linarith only [mul_lt_mul_of_pos_right hw cbound.1, he, h]
  · have hh := mul_lt_mul_of_pos_right hw cbound.1
    right
    exact ⟨by linarith only [h,hh,hb], (lt_div_iff₀ hs).mpr (by linarith only [h,hb])⟩

theorem separate_square (i j : ℕ) (hj : 1 ≤ j) (hk : 2*j < 17000000)
    (v : ℝ) (hv : 5*(X (2*j):ℝ) ≤ v) :
    let x := (X (2*j):ℝ)
    let s := scale (2*j)
    let y := (mult i:ℝ)^2
    (y < x*c ∧ y/s < c-1/(2*v^2)) ∨ (x*c < y ∧ c < y/s) := by
  let x := (X (2*j):ℝ)
  let s := scale (2*j)
  have hx : 14 ≤ x := by unfold x; exact_mod_cast (show 14 ≤ X (2*j) by unfold X; omega)
  have hu : x ≤ 68000006 := by
    unfold x
    exact_mod_cast (show X (2*j) ≤ 68000006 by unfold X; omega)
  obtain ⟨hp,_,hl,hh⟩ := scale_bounds (2*j) (by omega)
  have hw : x < s := by unfold x s; linarith only [hp,hl]
  change s < x+1/5 at hh
  change 5*x ≤ v at hv
  have hs : 0 < s := by linarith
  have hv' : 0 < v := by linarith
  by_cases hi : i < 2000
  · have bands := square_bands i j hi
    rcases le_or_gt x 2000 with h|h
    · refine compare_sq hw hs hv' ?_ ?_ (bands.2 h)
      · linarith only [hv, hx, hh, mul_le_mul_of_nonneg_right
          (show 70 ≤ v by linarith) hv'.le]
      · linarith only [mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr hh) cbound.1,
          cbound.2]
    · have hk' : 2000 < X (2*j) := by unfold x at h; exact_mod_cast h
      have ht : s < x+1/500 := scale_tight _ hk'
      refine compare_sq hw hs hv' ?_ ?_ bands.1
      · linarith only [hv, h, ht, mul_le_mul_of_nonneg_right
          (show 10000 ≤ v by linarith) hv'.le]
      · linarith only [mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr ht) cbound.1,
          cbound.2,cbound.1]
  · have hm : (4001:ℝ) ≤ mult i := by
      exact_mod_cast (show 4001 ≤ mult i by unfold mult; omega)
    have hm' : (4001:ℝ)^2 ≤ (mult i:ℝ)^2 := by gcongr
    have hy : s*c < (mult i:ℝ)^2 := by
      linarith only [hh, hu, hm', mul_lt_mul_of_pos_left cbound.2 hs]
    right
    exact ⟨(mul_lt_mul_of_pos_right hw cbound.1).trans hy,
      (lt_div_iff₀ hs).mpr (by linarith only [hy])⟩

end
end HarmonicWindow
