/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
All odd fractions in the prescribed offset range are single-column multiples.
-/
import EColumns

namespace HarmonicWindow
noncomputable section

private lemma other_columns {w S D : ℝ} {X a b : ℤ} (hX : (14:ℝ) ≤ X) (hEven : X%2=0)
    (hd : 0 < D) (hd' : D < 1/10) (hs : X+D < S)
    (hw : 1 ≤ w) (hu : w < X+D)
    (hab : (a+b)%2=1) (he : w=(a:ℝ)+(b:ℝ)*D)
    (h : |w*(2*w/S-2*(b:ℝ))| ≤ 3) : b=0 := by
  have hS : 0 < S := by linarith
  have hs1 : w < S := by linarith
  have h0 : 0 < w := by linarith
  have hm := abs_le.mp h
  have hwS : 0 < w*S := by positivity
  have lo : -3*S ≤ 2*w^2 - 2*(b:ℝ)*w*S := by
    have hx := mul_le_mul_of_nonneg_right hm.1 hS.le
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hS.ne'] at hx
    linarith
  have hi : 2*w^2 - 2*(b:ℝ)*w*S ≤ 3*S := by
    have hx := mul_le_mul_of_nonneg_right hm.2 hS.le
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hS.ne'] at hx
    linarith
  rcases lt_trichotomy b 0 with hn|hz|hp
  · have bd : (b:ℝ)*w ≤ -8/5 := by
      by_cases h₁ : b = -1
      · have ha : 2 ≤ a := by
          by_contra! f
          have ha' : (a:ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by omega)
          rw [h₁] at he
          push_cast at he
          linarith
        have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
        rw [h₁] at he ⊢
        push_cast at he ⊢
        linarith
      · have h₂ : (b:ℝ) ≤ -2 := by exact_mod_cast (show b ≤ -2 by omega)
        linarith [mul_le_mul_of_nonneg_right h₂ h0.le]
    linarith only [hi,hS,sq_nonneg w,mul_le_mul_of_nonneg_right bd hS.le]
  · exact hz
  · by_cases hb : b=1
    · rw [hb] at he lo
      push_cast at he lo
      have h₂ : 2 ≤ a := by
        by_contra! hlt
        have ht : (a:ℝ) ≤ 0 := by exact_mod_cast (show a ≤ 0 by omega)
        linarith
      have h₃ : (2:ℝ) ≤ a := by exact_mod_cast h₂
      have hl : 0 ≤ w-2 := by linarith
      have hdif : w-D < X := by linarith
      have hax : (a:ℝ) < X := by linarith
      have haX : a < X := by exact_mod_cast hax
      have hg : (a:ℝ) + 2 ≤ X := by exact_mod_cast (show a+2 ≤ X by omega)
      have hr : S-w ≥ 2 := by linarith
      linarith only [lo,hs,hX,hd,mul_nonneg hl (show 0 ≤ S-w-2 by linarith)]
    · have hb' : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      linarith only [lo,hs,hX,hd,mul_le_mul_of_nonneg_right hb' hwS.le,
        mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 2*S-w-1 by linarith)]

theorem column_only (u v : ℤ) (hu : u%2=1) (hv : v%2=1) (hv' : 71 ≤ v)
    (hw : |offset u v| ≤ 3) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℤ, 0 < d ∧ d%2=1 ∧
      u=d*(col k).p ∧ v=d*(col k).q := by
  obtain ⟨k,hk,hl,hr⟩ := locate v hv'
  obtain ⟨a,b,hab,hp,hq⟩ := lattice hu hv k
  have hq0 := q_pos k
  let w := (v:ℝ)/(col k).q
  have hw1 : 1 ≤ w := (one_le_div hq0).mpr (by exact_mod_cast hl)
  have hwu : w < (X k:ℝ)+base k := by
    rw [q_step] at hr
    have hr' : (v:ℝ) < (X k:ℝ)*(col k).q + (col k).s := by exact_mod_cast hr
    apply (div_lt_iff₀ hq0).mpr
    unfold base
    rw [add_mul, div_mul_cancel₀ _ hq0.ne']
    exact hr'
  have he : w = (a:ℝ)+b*base k := by
    unfold w base
    rw [hq]
    push_cast
    field_simp
  have he' : |w*(2*w/scale k-2*b)| ≤ 3 := by
    rw [lattice_offset u v a b k hp hq] at hw
    rw [mul_assoc, abs_mul, show |(sg k:ℝ)| = 1 by
      rcases sg_cases k with hs|hs <;> simp [hs], one_mul] at hw
    exact hw
  obtain ⟨h1,h2,h3,-⟩ := scale_bounds k hk
  have hx : (14:ℝ) ≤ X k := by exact_mod_cast (show 14 ≤ X k by unfold X; omega)
  have hb := other_columns hx (by unfold X; omega) h1 h2 h3 hw1 hwu hab he he'
  subst b
  simp only [Int.cast_zero, zero_mul, add_zero] at hp hq hab he
  have hp' : (0:ℝ) < a := by linarith
  exact ⟨k,hk,a,by exact_mod_cast hp',hab,hp,hq⟩

lemma single_offset (k : ℕ) (d : ℤ) :
    offset (d*(col k).p) (d*(col k).q) = (sg k:ℝ) * (2*(d:ℝ)^2/scale k) := by
  have h := sign_identity k
  have hp := q_pos k
  have hm := moment_pos (k+1)
  unfold offset scale
  push_cast
  have e : (d:ℝ)*(col k).p - Real.exp 1*((d:ℝ)*(col k).q) =
      d*(sg k:ℝ)*moment (k+1) := by
    linear_combination (d:ℝ)*h.1
  rw [e]
  field_simp

end
end HarmonicWindow
