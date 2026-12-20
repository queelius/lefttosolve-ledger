/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Exceptional Bobo numbers are the starts of a single signed harmonic window.
-/
import BRegular
import EIndex

namespace HarmonicWindow
open Real
noncomputable section

private def firstAbove (v : ℤ) : ℤ := 2*((2718*v-1000)/2000+1)+1

private theorem small :
    ∀ i : Fin 34, let v := 2*((i.val:ℤ)+2)-1
                  2719*v^2+400 ≤ 1000*v*firstAbove v := by decide +kernel

lemma offset_start {n l : ℕ} (hn : 2 ≤ n)
    (hw : 0 < halfOffset n l) (hu : halfOffset n l < c) : 36 ≤ n := by
  by_contra! hs
  let v : ℤ := 2*(n:ℤ)-1
  let u : ℤ := 2*(l:ℤ)+1
  have hv : 0 < v := by unfold v; omega
  have hr : (0:ℝ) < v := by exact_mod_cast hv
  have he : halfOffset n l = (v:ℝ)*((u:ℝ)-exp 1*v)/2 := by
    unfold v u halfOffset
    push_cast
    rfl
  rw [he] at hw hu
  have hh : 0 < (u:ℝ)-exp 1*v :=
    pos_of_mul_pos_right (show 0 < (v:ℝ)*((u:ℝ)-exp 1*v) by linarith only [hw]) hr.le
  have h₁ : 2718*v < 1000*u := by
    exact_mod_cast (show 2718*(v:ℝ) < 1000*(u:ℝ) by
      linarith only [hh,mul_lt_mul_of_pos_right elow hr])
  have h₂ : 1000*v*u < 2719*v^2+400 := by
    exact_mod_cast (show 1000*(v:ℝ)*u < 2719*(v:ℝ)^2+400 by
      linarith only [hu,cbound.2,mul_lt_mul_of_pos_right ehigh (sq_pos_of_pos hr)])
  let i : Fin 34 := ⟨n-2,by omega⟩
  have h₃ := small i
  dsimp only at h₃
  rw [show 2*((i.val:ℤ)+2)-1 = v by unfold i v; dsimp; omega] at h₃
  have h₄ : firstAbove v ≤ u := by unfold firstAbove u at *; omega
  exact h₂.not_ge (h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity)))

lemma coeff_offset {i j n l : ℕ} (hj : 1 ≤ j)
    (hu : 2*(l:ℤ)+1 = mult i*(col (2*j)).p)
    (hv : 2*(n:ℤ)-1 = mult i*(col (2*j)).q) :
    0 < halfOffset n l := by
  have ho := single_offset (2*j) (mult i)
  rw [← hu, ← hv, sg_even] at ho
  unfold offset at ho
  push_cast at ho
  have hd : 0 < mult i := by unfold mult; omega
  have hm : (0:ℝ) < mult i := by exact_mod_cast hd
  have hs := (column_large _ (show 2 ≤ 2*j by omega) _ hd).2.1
  unfold halfOffset
  rw [ho]
  positivity

lemma close_window {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l)
    (hw : 0 < halfOffset n l) (he : block n l ≤ 1) :
    0 < Z n l ∧ Z n l ≤ c := by
  have hu := offset_upper hn hl he
  have hs := offset_start hn hw hu
  have hn0 : (0:ℝ) < n := by positivity
  have hzc : Z n l ≤ c := by
    unfold Z
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))
  have ho : offset (2*(l:ℤ)+1) (2*(n:ℤ)-1) = 2*halfOffset n l := by
    unfold offset halfOffset
    push_cast
    ring
  have hb : |offset (2*(l:ℤ)+1) (2*(n:ℤ)-1)| ≤ 3 := by
    rw [ho, abs_of_pos (by positivity)]
    linarith [cbound.2]
  have hh : |Z n l - offset (2*(l:ℤ)+1) (2*(n:ℤ)-1)/2| < 4/((2*(n:ℤ)-1:ℤ):ℝ) := by
    unfold offset at hb ⊢
    push_cast at hb ⊢
    exact (harmonic_bridge _ _ hs hl).2 hb
  obtain ⟨k,hk,d,hd,_,ha,hv⟩ := column_only _ _ (by omega) (by omega) (by omega) hb
  have hpos : 0 < offset (2*(l:ℤ)+1) (2*(n:ℤ)-1) := by rw [ho]; positivity
  rw [ha,hv,single_offset] at hh hpos
  obtain ⟨_,hscale,hb'⟩ := column_large k hk d hd
  have hsq : (1:ℝ) ≤ (d:ℝ)^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith
  have hy := div_le_div_of_nonneg_right hsq hscale.le
  rw [mul_div_assoc] at hh hpos
  rcases sg_cases k with h|h
  · rw [h,Int.cast_one,one_mul,mul_div_assoc 2 ((d:ℝ)^2) (scale k)] at hh
    exact ⟨by linarith only [(abs_lt.mp (hh.trans hb')).1,hy],hzc⟩
  · rw [h,Int.cast_neg,Int.cast_one] at hpos
    linarith only [hpos,hy,show 0 < 1/scale k by positivity]

theorem exceptional_window (n : ℕ) (hn : 2 ≤ n) :
    exceptional n ↔ ∃ l : ℕ, n ≤ l ∧ 0 < Z n l ∧ Z n l ≤ c := by
  rw [exceptional_offset n hn]
  constructor
  · rintro ⟨l,hl,hw,he⟩
    exact ⟨l,hl,close_window hn hl hw he⟩
  · rintro ⟨l,hl,hz,hu⟩
    have hw : 0 < Z n l ∧ Z n l ≤ 1 := ⟨hz,by linarith [cbound.2]⟩
    obtain ⟨i,j,hj,_,hp,hq⟩ := (triangular_window n l hn hl).mp hw
    refine ⟨l,hl,coeff_offset hj hp hq,?_⟩
    unfold Z at hu
    by_contra! he
    have hn0 : 0 < (n:ℝ) := by positivity
    have hh : 0 < 2*exp 1*(n:ℝ)^2*(block n l-1) := mul_pos (by positivity) (sub_pos.mpr he)
    linarith only [hu,hh]

end
end HarmonicWindow
