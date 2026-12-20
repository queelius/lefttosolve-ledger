/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
An exact finite count, including N in the middle of the last column.
-/
import EWidths

namespace HarmonicWindow
open Finset

private def row (j w : ℕ) : Finset (ℕ × ℕ) := {j} ×ˢ range w
private def full (J : ℕ) := (Ico 1 J).biUnion fun j => row j (width j)

def indices (N : ℕ) :=
  if last N = 0 then ∅ else full (last N) ∪ row (last N) (partialWidth N (last N))

def count (N : ℕ) : ℕ :=
  let J := last N
  let m := width (J-1)
  if J = 0 then 0 else J*m-(m-1)*m*(m+1)/6-1 + partialWidth N J

private lemma row_mem (j i k w : ℕ) : (j,i) ∈ row k w ↔ j = k ∧ i < w := by
  simp only [row,mem_product,mem_singleton,mem_range]

private lemma full_mem (J j i : ℕ) :
    (j,i) ∈ full J ↔ (1 ≤ j ∧ j < J) ∧ tri i ≤ j := by
  simp only [full,mem_biUnion,mem_Ico,row_mem,width_iff]
  constructor
  · rintro ⟨k,h,rfl,t⟩
    exact ⟨h,t⟩
  · rintro ⟨h,t⟩
    exact ⟨j,h,rfl,t⟩

theorem indices_iff (N j i : ℕ) (hN : 1 ≤ N) :
    (j,i) ∈ indices N ↔ 1 ≤ j ∧ tri i ≤ j ∧ V j i ≤ 2*(N:ℤ)-1 := by
  unfold indices
  split_ifs with hz
  · constructor
    · exact fun h => (notMem_empty _ h).elim
    · rintro ⟨hj,_,hv⟩
      have h := (last_iff N j hN).mpr ((V_min j i).trans hv)
      omega
  rw [mem_union,full_mem,row_mem,partial_iff _ _ _ hN]
  constructor
  · rintro (⟨⟨hj,hlt⟩,hi⟩|⟨rfl,hi,hv⟩)
    · have hq := (last_iff N (last N) hN).mp le_rfl
      have hq' := q_strict.monotone (show 2*j+1 ≤ 2*last N by omega)
      exact ⟨hj,hi, (V_max hi).le.trans (hq'.trans hq)⟩
    · exact ⟨by omega,hi,hv⟩
  · rintro ⟨hj,hi,hv⟩
    rcases ((last_iff N j hN).mpr ((V_min j i).trans hv)).lt_or_eq with h|h
    · exact Or.inl ⟨⟨hj,h⟩,hi⟩
    · exact Or.inr ⟨h,h ▸ hi,h ▸ hv⟩

theorem indices_card (N : ℕ) : (indices N).card = count N := by
  unfold count indices
  dsimp only
  split_ifs with hz
  · rfl
  have hd : Disjoint (full (last N)) (row (last N) (partialWidth N (last N))) := by
    rw [Finset.disjoint_left]
    rintro ⟨j,i⟩ h₁ h₂
    rw [full_mem] at h₁
    rw [row_mem] at h₂
    omega
  have hp : (↑(Ico 1 (last N)) : Set ℕ).PairwiseDisjoint (fun j => row j (width j)) := by
    intro j _ k _ h
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    rw [row_mem] at ha hb
    omega
  rw [card_union_of_disjoint hd,full,card_biUnion hp]
  simp only [row,card_product,card_singleton,one_mul,card_range]
  rw [sum_width _ (by omega)]

def hits (N : ℕ) : Set (ℕ × ℕ) :=
  {x | 2 ≤ x.1 ∧ x.1 ≤ N ∧ x.1 ≤ x.2 ∧ 0 < Z x.1 x.2 ∧ Z x.1 x.2 ≤ 1}

theorem hits_eq (N : ℕ) (hN : 1 ≤ N) :
    hits N = (↑((indices N).image entry) : Set (ℕ × ℕ)) := by
  ext ⟨n,l⟩
  simp only [hits,Set.mem_ofPred_eq,mem_coe,mem_image]
  constructor
  · rintro ⟨hn,h,hl,hz⟩
    obtain ⟨i,j,hj,hi,hu,hv⟩ := (triangular_window _ _ hn hl).mp hz
    change 2*(l:ℤ)+1 = U j i at hu
    change 2*(n:ℤ)-1 = V j i at hv
    obtain ⟨_,_,hu',hv'⟩ := entry_facts j i hj
    refine ⟨(j,i),(indices_iff _ _ _ hN).mpr ⟨hj,hi,by omega⟩, ?_⟩
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · rintro ⟨⟨j,i⟩,h,e⟩
    have h₁ : (entry (j,i)).1 = n := congrArg Prod.fst e
    have h₂ : (entry (j,i)).2 = l := congrArg Prod.snd e
    rw [← h₁, ← h₂]
    obtain ⟨hj,hi,hv⟩ := (indices_iff _ _ _ hN).mp h
    obtain ⟨hn,hl,hu',hv'⟩ := entry_facts j i hj
    exact ⟨hn,by omega,hl,(triangular_window _ _ hn hl).mpr ⟨i,j,hj,hi,hu',hv'⟩⟩

theorem hits_count (N : ℕ) (hN : 1 ≤ N) : (hits N).ncard = count N := by
  rw [hits_eq N hN, Set.ncard_coe_finset, ← indices_card]
  apply card_image_of_injOn
  rintro ⟨j,i⟩ ha ⟨k,r⟩ hb h
  obtain ⟨hj,hi,_⟩ := (indices_iff _ _ _ hN).mp ha
  obtain ⟨hk,hr,_⟩ := (indices_iff _ _ _ hN).mp hb
  have h₁ := (entry_facts j i hj).2.2.2
  have h₂ := (entry_facts k r hk).2.2.2
  rw [h] at h₁
  obtain ⟨rfl,rfl⟩ := index_unique hi hr (h₁.symm.trans h₂)
  rfl

theorem starts_count (N : ℕ) (hN : 1 ≤ N) : (Prod.fst '' hits N).ncard = count N := by
  rw [← hits_count N hN]
  apply Set.InjOn.ncard_image
  rintro ⟨n,l⟩ ⟨hn,_,hl,hzl⟩ ⟨m,k⟩ ⟨_,_,hk,hzk⟩ h
  change n = m at h
  subst m
  exact Prod.ext rfl (unique_end n l k hn hl hk hzl hzk)

end HarmonicWindow
