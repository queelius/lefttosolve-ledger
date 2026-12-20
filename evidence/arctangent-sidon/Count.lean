import Mathlib

/- Pair counting uses Tomás Correia's PoleCount.lean. The new aggregation
   adapts TangentCount.lean to blocks of relative width at most 1/4,
   with a single start per difference. See Amplitude.lean for the notice. -/
namespace AMMSidon
open Finset

def HasRectangle (S : Finset ℕ) (a h k : ℕ) : Prop :=
  a ∈ S ∧ a+h ∈ S ∧ a+k ∈ S ∧ a+h+k ∈ S

/-- Includes the three-term arithmetic progression when h = k. -/
def Sidon (S : Finset ℕ) : Prop :=
  ∀ a h k : ℕ, 0 < h → 0 < k → ¬HasRectangle S a h k

private def starts (S : Finset ℕ) (d : ℕ) := S.filter fun a => a+d ∈ S

private def rising (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2

private theorem mem_rising {S : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ rising S ↔ (a ∈ S ∧ b ∈ S) ∧ a < b := by simp [rising]

private theorem pair_count {S : Finset ℕ} {W B : ℕ} (hW : S ⊆ range W)
    (hB : ∀ d, 0 < d → (starts S d).card ≤ B) :
    S.card * S.card ≤ S.card + 2*W*B := by
  let f (p : ℕ × ℕ) := p.2 - p.1 - 1
  have maps : (↑(rising S) : Set (ℕ × ℕ)).MapsTo f (range W) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨⟨_, hb⟩, _⟩ := mem_rising.mp hp
    have := mem_range.mp (hW hb)
    exact mem_range.mpr (by dsimp [f]; omega)
  have fiber (i : ℕ) : ((rising S).filter fun p => f p = i).card ≤ (starts S (i+1)).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ hp
      obtain ⟨hab, hi⟩ := mem_filter.mp hp
      obtain ⟨⟨ha,hb⟩, hlt⟩ := mem_rising.mp hab
      have eq : a+(i+1) = b := by dsimp [f] at hi; omega
      exact mem_filter.mpr ⟨ha, eq ▸ hb⟩
    · rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' hyp
      obtain ⟨hab, hi⟩ := mem_filter.mp hp
      obtain ⟨hab', hi'⟩ := mem_filter.mp hp'
      have hl := (mem_rising.mp hab).2
      have hl' := (mem_rising.mp hab').2
      dsimp [f] at hi hi'
      dsimp at hyp
      simp only [Prod.mk.injEq]
      omega
  have rh : (rising S).card ≤ W*B := by
    calc
      _ = ∑ i ∈ range W, ((rising S).filter fun p => f p = i).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _i ∈ range W, B := sum_le_sum fun i _ => (fiber i).trans (hB (i+1) (by omega))
      _ = _ := by simp
  have sub : S.offDiag ⊆ rising S ∪ (rising S).image Prod.swap := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
    apply mem_union.mpr
    rcases lt_or_gt_of_ne hab with h|h
    · exact Or.inl (mem_rising.mpr ⟨⟨ha,hb⟩, h⟩)
    · exact Or.inr (mem_image.mpr ⟨(b,a), mem_rising.mpr ⟨⟨hb,ha⟩, h⟩, rfl⟩)
  have count := ((card_le_card sub).trans (card_union_le ..)).trans
    (add_le_add rh ((card_image_le).trans rh))
  rw [offDiag_card] at count
  rw [Nat.mul_assoc]
  omega


theorem sidon_count {S : Finset ℕ} {W : ℕ} (hW : S ⊆ range W) (H : Sidon S) :
    S.card * S.card ≤ S.card + 2*W := by
  rw [←mul_one (2*W)]
  apply pair_count hW
  intro d hd
  apply card_le_one.mpr
  have ordered (x y : ℕ) (hx : x ∈ starts S d) (hy : y ∈ starts S d) (hxy : x < y) :
      False := by
    obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
    apply H x d (y-x) hd (by omega)
    exact ⟨hx₀,hx₁, by rwa [show x+(y-x) = y by omega],
      by rwa [show x+d+(y-x) = y+d by omega]⟩
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact (ordered x y hx hy h).elim
  · exact h
  · exact (ordered y x hy hx h).elim

private theorem cardinal_scale {x k : ℕ} (h : x*x ≤ x + 2*(16*4^k)) :
    x ≤ 7*2^k := by
  have h4 : (2^k)^2 = 4^k := by rw [pow_right_comm]; norm_num
  have hpos : 1 ≤ 2^k := one_le_pow₀ (by decide)
  by_contra! h'
  have h₁ : 7*2^k+1 ≤ x := by omega
  have h₂ := Nat.mul_le_mul h₁ (show 7*2^k ≤ x-1 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at h₂
  nlinarith only [h,h₂,h4,hpos,Nat.sub_add_cancel (show x ≤ x*x by nlinarith)]

/-- Count labels lying in [4,L] that are Sidon on each of twelve
    consecutive blocks at every scale. -/
theorem aggregate_blocks {S : Finset ℕ} {L : ℕ} (hL : 0 < L)
    (hr : ∀ n ∈ S, 4 ≤ n ∧ n ≤ L)
    (hblock : ∀ J r : ℕ, 0 < J → 4 ≤ r → r < 16 →
       Sidon (S.filter (fun n => r*J ≤ n ∧ n < (r+1)*J))) :
    S.card^2 ≤ 84^2*L := by
  let A (x : ℕ) := (S.filter (fun n => n < x)).card
  let B (r x : ℕ) := (S.filter (fun n => r*x ≤ n ∧ n < (r+1)*x)).card
  have hadd (r x : ℕ) : A ((r+1)*x) ≤ A (r*x) + B r x := by
    apply (card_le_card (t:= (S.filter (fun n => n < r*x)) ∪
      S.filter (fun n => r*x ≤ n ∧ n < (r+1)*x)) ?_).trans (card_union_le ..)
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    by_cases h : n < r*x
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,by omega,hn'⟩)
  have hprefix (k : ℕ) : A (4*4^k) ≤ 84*2^k := by
    induction k with
    | zero =>
      have he : (S.filter fun n => n < 4) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hm,hj⟩ := mem_filter.mp hn
        have := (hr _ hm).1
        omega
      simp only [pow_zero,A,mul_one,he,card_empty,Nat.zero_le]
    | succ k ih =>
      have partialBound (r : ℕ) (hr : 4 ≤ r) (hr' : r ≤ 16) :
          A (r*4^k) ≤ 84*2^k + (r-4)*(7*2^k) := by
        induction r,hr using Nat.le_induction with
        | base => simpa using ih
        | succ r hr hi =>
          have hc : B r (4^k) ≤ 7*2^k := by
            apply cardinal_scale
            apply sidon_count _ (hblock (4^k) r (by positivity) hr (by omega))
            intro n hn
            exact mem_range.mpr ((mem_filter.mp hn).2.2.trans_le
              (Nat.mul_le_mul_right _ (show r+1 ≤ 16 by omega)))
          apply (hadd _ _).trans
          rw [show r+1-4 = r-4+1 by omega,add_mul,one_mul,←add_assoc]
          exact Nat.add_le_add (hi (by omega)) hc
      have h := partialBound 16 (by decide) (by decide)
      rw [pow_succ, pow_succ, show 4*(4^k*4) = 16*4^k by ring]
      norm_num at h
      omega
  let k := Nat.log 4 L
  have hbound : L < 4*4^k := by
    rw [mul_comm,←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) L
  have he : (S.filter fun n => n < 4*4^k) = S := by
    exact filter_true_of_mem fun n hn => (hr n hn).2.trans_lt hbound
  have ha := hprefix k
  dsimp only [A] at ha
  rw [he] at ha
  calc
    _ ≤ (84*2^k)^2 := Nat.pow_le_pow_left ha 2
    _ = 84^2*4^k := by rw [mul_pow,pow_right_comm (2:ℕ)]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hL.ne')

#print axioms aggregate_blocks
end AMMSidon
