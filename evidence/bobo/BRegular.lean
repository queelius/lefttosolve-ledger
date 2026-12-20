/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The first crossing (A103762), ordinary and exceptional Bobo numbers.
-/
import BLast

namespace HarmonicWindow
open Real
noncomputable section

def fracE (n : ℕ) : ℝ := exp 1*n-⌊exp 1*n⌋₊
def bobo (n : ℕ) : Prop := endpoint n + 1 = ⌊exp 1*n⌋₊
def exceptional (n : ℕ) : Prop := bobo n ∧ fracE n < (exp 1-1)/2
def halfOffset (n l : ℕ) : ℝ :=
  (2*(n:ℝ)-1)*(2*(l:ℝ)+1-exp 1*(2*(n:ℝ)-1))/2

theorem first_crossing (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {l : ℕ | 1 < block n l} (endpoint n+1) := by
  have h := endpoint_spec n hn
  constructor
  · change 1 < block n (endpoint n+1)
    by_contra! hh
    exact Nat.not_succ_le_self _ (h.2 (show endpoint n+1 ∈ {l : ℕ | block n l ≤ 1} from hh))
  · intro l hl
    change 1 < block n l at hl
    by_contra! hh
    exact hl.not_ge ((block_mono n (show l ≤ endpoint n by omega)).trans h.1)

theorem ordinary_rule (n : ℕ) (hn : 2 ≤ n) :
    (bobo n ∨ endpoint n+2 = ⌊exp 1*n⌋₊) ∧
    (bobo n ↔ (exp 1-1)/2 ≤ fracE n ∨ exceptional n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 3 ≤ 2*(n:ℝ)-1 := by linarith
  have hv0 : 0 < 2*(n:ℝ)-1 := by linarith
  have hu : c/(2*(n:ℝ)-1) < 1/10 := by
    rw [div_lt_iff₀ hv0]
    linarith [cbound.2]
  have hc : 1/10 < c := by
    have he : 1/exp 1 < (1:ℝ) := by rw [div_lt_iff₀ (exp_pos _)]; linarith [elow]
    unfold c
    linarith [elow]
  have hd : correction n < c/(2*(n:ℝ)-1) := by
    unfold correction
    rw [div_lt_div_iff₀ (by positivity) hv0]
    have he : (9:ℝ) ≤ (2*(n:ℝ)-1)^2 := by nlinarith
    have hh : (1:ℝ) < 2*c*(2*(n:ℝ)-1)^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_right hh hv0]
  have hm := Nat.floor_le (show 0 ≤ exp 1*n by positivity)
  have hm' := Nat.lt_floor_add_one (exp 1*n)
  have hh : 0 ≤ cantrell n := by
    unfold cantrell
    linarith only [mul_lt_mul_of_pos_right elow hv0, h, div_pos cbound.1 hv0]
  obtain ⟨_,hl,hr,_⟩ := endpoint_bounds n hn
  have left : cantrell n-correction n < (endpoint n:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left (by exact_mod_cast hl) _)
  have right : (endpoint n:ℝ) ≤ cantrell n :=
    (show (endpoint n:ℝ) ≤ (⌊cantrell n⌋₊:ℝ) by exact_mod_cast hr).trans (Nat.floor_le hh)
  unfold cantrell at left right
  have h₁ : endpoint n < ⌊exp 1*n⌋₊ := by
    exact_mod_cast (show (endpoint n:ℝ) < (⌊exp 1*n⌋₊:ℝ) by linarith [elow])
  have h₂ : ⌊exp 1*n⌋₊ < endpoint n+3 := by
    exact_mod_cast (show (⌊exp 1*n⌋₊:ℝ) < (endpoint n:ℝ)+3 by linarith [ehigh])
  unfold exceptional bobo fracE
  refine ⟨by omega,?_,?_⟩
  · intro he
    exact (le_or_gt ((exp 1-1)/2) (exp 1*n-⌊exp 1*n⌋₊)).imp_right fun hx => ⟨he,hx⟩
  · rintro (hx|⟨he,_⟩)
    · have h₃ : ⌊exp 1*n⌋₊ < endpoint n+2 := by
        exact_mod_cast (show (⌊exp 1*n⌋₊:ℝ) < (endpoint n:ℝ)+2 by linarith)
      omega
    · exact he

lemma offset_upper {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) (he : block n l ≤ 1) :
    halfOffset n l < c := by
  have h := lt_of_not_ge (fun h => he.not_gt ((cantrell_bridge _ _ hn hl).1 h))
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 < 2*(n:ℝ)-1 := by linarith
  unfold cantrell at h
  field_simp at h
  unfold halfOffset
  linarith only [h]

theorem exceptional_offset (n : ℕ) (hn : 2 ≤ n) :
    exceptional n ↔ ∃ l : ℕ, n ≤ l ∧ 0 < halfOffset n l ∧ block n l ≤ 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 3 ≤ 2*(n:ℝ)-1 := by linarith
  have hv0 : 0 < 2*(n:ℝ)-1 := by linarith
  constructor
  · rintro ⟨hm,hh⟩
    have he : (endpoint n:ℝ)+1 = (⌊exp 1*n⌋₊:ℝ) := by unfold bobo at hm; exact_mod_cast hm
    obtain ⟨h₁,h₂,_⟩ := endpoint_bounds n hn
    refine ⟨endpoint n,h₁.trans h₂,?_,(endpoint_spec n hn).1⟩
    unfold fracE at hh
    unfold halfOffset
    exact div_pos (mul_pos hv0 (by linarith only [he,hh])) (by norm_num)
  · rintro ⟨l,hl,hw,he⟩
    have hu := offset_upper hn hl he
    unfold halfOffset at hw hu
    have hpos := pos_of_mul_pos_right (show 0 < (2*(n:ℝ)-1)*
      (2*(l:ℝ)+1-exp 1*(2*(n:ℝ)-1)) by linarith only [hw]) hv0.le
    have hsmall : 2*(l:ℝ)+1-exp 1*(2*(n:ℝ)-1) < 1 := by
      by_contra! he'
      linarith only [mul_le_mul_of_nonneg_left he' hv0.le,hu,hv,cbound.2]
    have heq : endpoint n = l := by
      have hg := endpoint_spec n hn
      refine le_antisymm ?_ (hg.2 (show l ∈ {m : ℕ | block n m ≤ 1} from he))
      have ha : cantrell n < (l:ℝ)+1 := by
        have hd : c/(2*(n:ℝ)-1) < 1 := by rw [div_lt_iff₀ hv0]; linarith [cbound.2]
        unfold cantrell
        linarith only [hpos,hd]
      have ho : ⌊cantrell n⌋₊ < l+1 := by
        apply (Nat.floor_lt' (by omega)).mpr
        push_cast
        exact ha
      have hhi := (endpoint_bounds n hn).2.2.1
      omega
    have hm : ⌊exp 1*n⌋₊ = l+1 := by
      apply (Nat.floor_eq_iff (by positivity)).mpr
      push_cast
      constructor <;> linarith only [elow,ehigh,hpos,hsmall]
    exact ⟨by unfold bobo; rw [heq,hm],by unfold fracE; rw [hm]; push_cast; linarith only [hpos]⟩

end
end HarmonicWindow
