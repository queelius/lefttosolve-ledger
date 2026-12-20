/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
A rank certificate for a specified exceptional Bobo number.
-/
import BExamples

namespace HarmonicWindow
open Finset

def position (j i : ℕ) := (entry (j,i)).1

lemma pos_code (j i : ℕ) (hj : 1 ≤ j) :
    2*(position j i:ℤ)-1 = V j i := (entry_facts j i hj).2.2.2

lemma pos_strict (j : ℕ) (hj : 1 ≤ j) : StrictMono (position j) := by
  intro i r h
  have hs : mult i < mult r := by unfold mult; omega
  have hv : V j i < V j r := mul_lt_mul_of_pos_right hs (col_growth _).2.1
  rw [← pos_code j i hj,← pos_code j r hj] at hv
  omega

private lemma eligible {j i : ℕ} (h : (mult i:ℝ)^2 < (X (2*j):ℝ)*c) {r : ℕ} (hr : r ≤ i) :
    (mult r:ℝ)^2 < (X (2*j):ℝ)*c := by
  have hm : (mult r:ℝ) ≤ mult i := by
    exact_mod_cast (show mult r ≤ mult i by unfold mult; omega)
  have hp : (0:ℝ) ≤ mult r := by exact_mod_cast (show 0 ≤ mult r by unfold mult; omega)
  exact lt_of_le_of_lt (by gcongr) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2400000 in
theorem position_rank (j i : ℕ) (hj : 1 ≤ j) (hk : 2*j+1 ≤ 17000000)
    (h : (mult i:ℝ)^2 < (X (2*j):ℝ)*c) :
    exceptional (position j i) ∧
    (rareStarts (position j i)).ncard = sumStarts (j-1) 2000 + (i+1) := by
  let N := completeCut (j-1)
  have he : 2*(N:ℤ)-1 = (col (2*(j-1)+1)).q := completeCut_eq _
  have low (r : ℕ) : N < position j r := by
    have hl := (q_strict (show 2*(j-1)+1 < 2*j by omega)).trans_le (V_min j r)
    change (col (2*(j-1)+1)).q < V j r at hl
    rw [← pos_code j r hj,← he] at hl
    omega
  have cov (n : ℕ) (hn : n ≤ position j i) : covered n := by
    intro k hq
    have hv := V_max (square_tri h)
    rw [← pos_code j i hj] at hv
    have ht : (col k).q < (col (2*j+1)).q := by omega
    exact (q_strict.lt_iff_lt.mp ht).trans_le hk
  have mem (r : ℕ) (hr : r ≤ i) : position j r ∈ rareStarts (position j i) := by
    have h₂ : 2 ≤ position j r := (entry_facts j r hj).1
    have h₃ := (pos_strict j hj).monotone hr
    exact ⟨h₂,h₃,(exceptional_rule h₂ (cov _ h₃)).mpr
      ⟨r,j,hj,pos_code j r hj,eligible h hr⟩⟩
  let A := (range (i+1)).image (position j)
  have eq : rareStarts (position j i) = rareStarts N ∪ (↑A : Set ℕ) := by
    ext n
    simp only [rareStarts,A,Set.mem_union,Set.mem_ofPred_eq,mem_coe,mem_image,mem_range]
    constructor
    · rintro ⟨hn,hN,hx⟩
      rcases le_or_gt n N with hl|hl
      · exact Or.inl ⟨hn,hl,hx⟩
      right
      obtain ⟨r,k,hh,hv,ht⟩ := (exceptional_rule hn (cov _ hN)).mp hx
      change 2*(n:ℤ)-1 = V k r at hv
      have h₁ := V_max (square_tri ht)
      have h₂ := V_min k r
      have h₃ := V_max (square_tri h)
      have h₄ := pos_code j i hj
      have hl' : 2*(j-1)+1 < 2*k+1 := q_strict.lt_iff_lt.mp (by omega)
      have hu' : 2*k < 2*j+1 := q_strict.lt_iff_lt.mp (by omega)
      have hkj : k = j := by omega
      subst k
      have hr : position j r = n := by have := pos_code j r hj; omega
      exact ⟨r,Nat.lt_succ_of_le ((pos_strict j hj).le_iff_le.mp (hr.trans_le hN)),hr⟩
    · rintro (⟨ha,hb,hc⟩|⟨r,hr,rfl⟩)
      · exact ⟨ha,hb.trans (low i).le,hc⟩
      · exact mem r (by omega)
  have hd : Disjoint (rareStarts N) (↑A : Set ℕ) := by
    rw [Set.disjoint_left]
    intro n hn ha
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    exact (low r).not_ge hn.2.1
  have hf : (rareStarts N).Finite :=
    (Set.finite_Iic N).subset (fun _ hn => hn.2.1)
  have hA : A.card = i+1 := by
    rw [show A = (range (i+1)).image (position j) from rfl,
      card_image_of_injective _ (pos_strict j hj).injective,card_range]
  refine ⟨(mem i le_rfl).2.2,?_⟩
  rw [eq, Set.ncard_union_eq hd hf A.finite_toSet, Set.ncard_coe_finset, hA]
  exact congrArg (fun t => t+(i+1)) (all_complete (j-1) (by omega))

end HarmonicWindow
