/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Counting exceptional Bobo numbers by transposing complete columns.
-/
import BRule

namespace HarmonicWindow
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

def rareStarts (N : ℕ) : Set ℕ := {n | 2 ≤ n ∧ n ≤ N ∧ exceptional n}

def sumStarts (J : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumStarts J i + (J+1-max 1 (firstColumn i))

private def ranks (J b : ℕ) := (range b).biUnion fun i =>
  Ico (max 1 (firstColumn i)) (J+1) ×ˢ ({i} : Finset ℕ)

private lemma ranks_iff (j i J : ℕ) :
    (j,i) ∈ ranks J 2000 ↔ i < 2000 ∧ 1 ≤ j ∧ j ≤ J ∧ (mult i:ℝ)^2 < (X (2*j):ℝ)*c := by
  simp only [ranks,mem_biUnion,mem_range,mem_product,mem_Ico,mem_singleton]
  constructor
  · rintro ⟨k,hk,⟨h1,h2⟩,rfl⟩
    exact ⟨hk,by omega,by omega,(firstColumn_iff _ _ hk).mp (by omega)⟩
  · rintro ⟨hi,hj,hJ,h⟩
    exact ⟨i,hi,⟨max_le hj ((firstColumn_iff _ _ hi).mpr h),by omega⟩,rfl⟩

private lemma ranks_card (J b : ℕ) : (ranks J b).card = sumStarts J b := by
  have hd : (↑(range b) : Set ℕ).PairwiseDisjoint (fun i =>
      Ico (max 1 (firstColumn i)) (J+1) ×ˢ ({i} : Finset ℕ)) := by
    intro i _ r _ hi
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a,t⟩
    simp only [mem_product,mem_singleton]
    intro hb he
    exact hi (hb.2.symm.trans he.2)
  have he (m : ℕ) : ∑ i ∈ range m, (J+1-max 1 (firstColumn i)) = sumStarts J m := by
    induction m with
    | zero => simp [sumStarts]
    | succ k ih => rw [sum_range_succ,ih,sumStarts]
  rw [ranks,card_biUnion hd]
  simp only [card_product,Nat.card_Ico,card_singleton,mul_one]
  exact he b

private lemma small_mult {i j : ℕ} (hj : 2*j < 17000000)
    (ht : (mult i:ℝ)^2 < (X (2*j):ℝ)*c) : i < 2000 := by
  by_contra! he
  have hm : (4001:ℝ) ≤ mult i := by
    exact_mod_cast (show 4001 ≤ mult i by unfold mult; omega)
  have hm' : (4001:ℝ)^2 ≤ (mult i:ℝ)^2 := by gcongr
  have hu : (X (2*j):ℝ) ≤ 68000006 := by
    exact_mod_cast (show X (2*j) ≤ 68000006 by unfold X; omega)
  linarith only [hm',ht,cbound.2,mul_le_mul_of_nonneg_right hu cbound.1.le]

theorem count_complete {N J : ℕ} (hJ : 2*(J+1) ≤ 17000000)
    (hlo : (col (2*J+1)).q ≤ 2*(N:ℤ)-1)
    (hhi : 2*(N:ℤ)-1 < (col (2*(J+1))).q) :
    (rareStarts N).ncard = sumStarts J 2000 := by
  have cov (n : ℕ) (hn : n ≤ N) : covered n := by
    intro k hk
    have he : (col k).q < (col (2*(J+1))).q := by omega
    exact (q_strict.lt_iff_lt.mp he).trans_le hJ
  have eq : rareStarts N = (↑((ranks J 2000).image (fun p => (entry p).1)) : Set ℕ) := by
    ext n
    simp only [rareStarts,Set.mem_ofPred_eq,mem_coe,mem_image]
    constructor
    · rintro ⟨hn,hN,he⟩
      obtain ⟨i,j,hj,hv,ht⟩ := (exceptional_rule hn (cov n hN)).mp he
      change 2*(n:ℤ)-1 = V j i at hv
      have hq := (V_min j i).trans hv.ge
      have hk := cov n hN _ hq
      have hsm := small_mult hk ht
      have hj' : 2*j < 2*(J+1) := q_strict.lt_iff_lt.mp (by omega)
      have heq := (entry_facts j i hj).2.2.2
      exact ⟨(j,i),(ranks_iff j i J).mpr ⟨hsm,hj,by omega,ht⟩,by omega⟩
    · rintro ⟨⟨j,i⟩,hr,hp⟩
      obtain ⟨hi,hj,hk,ht⟩ := (ranks_iff j i J).mp hr
      obtain ⟨hn,_,_,hv⟩ := entry_facts j i hj
      have hu := ((V_max (square_tri ht)).le.trans
        (q_strict.monotone (show 2*j+1 ≤ 2*J+1 by omega))).trans hlo
      rw [← hp]
      have he : (entry (j,i)).1 ≤ N := by omega
      exact ⟨hn,he,(exceptional_rule hn (cov _ he)).mpr ⟨i,j,hj,hv,ht⟩⟩
  rw [eq,Set.ncard_coe_finset,← ranks_card]
  apply card_image_of_injOn
  rintro ⟨j,i⟩ ha ⟨k,r⟩ hb h
  obtain ⟨_,hj,_,hi⟩ := (ranks_iff _ _ _).mp ha
  obtain ⟨_,hk,_,hr⟩ := (ranks_iff _ _ _).mp hb
  have h₁ := (entry_facts j i hj).2.2.2
  have h₂ := (entry_facts k r hk).2.2.2
  change (entry (j,i)).1 = (entry (k,r)).1 at h
  rw [h] at h₁
  obtain ⟨rfl,rfl⟩ := index_unique (square_tri hi) (square_tri hr) (h₁.symm.trans h₂)
  rfl

end HarmonicWindow
