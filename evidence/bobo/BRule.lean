/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The exact odd multiplier test for A277603 through 10^100000000.
-/
import BCharacter
import BProof

namespace HarmonicWindow
open Real
noncomputable section

lemma square_tri {i j : ℕ} (h : (mult i:ℝ)^2 < (X (2*j):ℝ)*c) : tri i ≤ j := by
  have hx : (0:ℝ) < X (2*j) := by
    exact_mod_cast (show 0 < X (2*j) by unfold X; omega)
  have hs : mult i ^ 2 < X (2*j) := by
    exact_mod_cast (h.trans (mul_lt_of_lt_one_right hx (by linarith [cbound.2])))
  rw [mult_sq] at hs
  unfold X at hs
  omega

theorem exceptional_rule {n : ℕ} (hn : 2 ≤ n) (hN : covered n) :
    exceptional n ↔ ∃ i j : ℕ, 1 ≤ j ∧
      2*(n:ℤ)-1 = mult i * (col (2*j)).q ∧ (mult i:ℝ)^2 < (X (2*j):ℝ)*c := by
  rw [exceptional_offset _ hn]
  constructor
  · rintro ⟨l,hl,hw,he⟩
    have hu := offset_upper hn hl he
    obtain ⟨hz,hc⟩ := close_window hn hl hw he
    obtain ⟨i,j,hj,_,hp,hq⟩ := (triangular_window n l hn hl).mp
      ⟨hz,by linarith [cbound.2]⟩
    refine ⟨i,j,hj,hq,?_⟩
    rcases finite_sides hj hN hp hq with h|h
    · exact h.1
    · exact (hu.not_gt h.2).elim
  · rintro ⟨i,j,hj,hq,hy⟩
    obtain ⟨_,hl,hp,hv⟩ := entry_facts j i hj
    unfold V at hv
    unfold U at hp
    have hn' : (entry (j,i)).1 = n := by omega
    rw [hn'] at hl
    let l := (entry (j,i)).2
    refine ⟨l,hl,coeff_offset hj hp hq,?_⟩
    rcases finite_sides hj hN hp hq with h|h
    · have hn0 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hv0 : 0 < 2*(n:ℝ)-1 := by linarith
      have he : halfOffset n l < c-1/(2*(2*(n:ℝ)-1)^2) := h.2
      have ht : (l:ℝ) ≤ cantrell n-correction n := by
        unfold halfOffset at he
        unfold cantrell correction
        field_simp at he ⊢
        linarith only [he]
      exact ((cantrell_bridge _ _ hn hl).2.2 ht).le
    · exact (hy.not_gt h.1).elim

end
end HarmonicWindow
