import OMAReductions.R_opg_4_flow_conjecture_R1

/-!
# Tutte 4-flow theorem for bridgeless multigraphs on at most 9 vertices

Proves `OMA.R_opg_4_flow_conjecture_R1.H1`: every bridgeless finite multigraph on
`3 <= |V| <= 9` vertices admits a nowhere-zero integer 4-flow.
-/

namespace OMA.FourFlowLe9

open OMA.S_opg_4_flow_conjecture
open Finset

/-! ## Section 1: Basic Z22 algebra and multigraph transport -/

abbrev Z22 := ZMod 2 × ZMod 2

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_natCast_eq_zero_iff (k : ℕ) : ((k : ZMod 2) = 0) ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma z22_add_self (x : Z22) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  ext <;> exact zmod2_add_self _

private lemma z22_add_eq_zero_iff (x y : Z22) : x + y = 0 ↔ x = y := by
  rcases x with ⟨a1, b1⟩
  rcases y with ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> decide

private lemma z22_split_two (s : Z22) :
    ∃ a b : Z22, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s := by
  rcases s with ⟨s1, s2⟩
  fin_cases s1 <;> fin_cases s2 <;> decide

private lemma z22_split_three (su sv : Z22) :
    ∃ a b c : Z22, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a + c = su ∧ a + b = sv ∧ b + c = su + sv := by
  rcases su with ⟨u1, u2⟩
  rcases sv with ⟨v1, v2⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;> decide

private lemma reflTransGen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hstep : ∀ x y, R x y → Relation.ReflTransGen S (f x) (f y))
    {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen S (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih => exact ih.trans (hstep x y hxy)

private def IsEvenSub {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin m)) : Prop :=
  ∀ v : Fin n, Even ((S.filter (fun e => head e = v)).card + (S.filter (fun e => tail e = v)).card)

private def IsZ22Flow {n m : ℕ} (tail head : Fin m → Fin n) (g : Fin m → Z22) : Prop :=
  (∀ e, g e ≠ 0) ∧
  ∀ v : Fin n,
    (∑ e ∈ univ.filter (fun e => head e = v), g e) +
    (∑ e ∈ univ.filter (fun e => tail e = v), g e) = 0

private def HasZ22Flow {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∃ g : Fin m → Z22, IsZ22Flow tail head g

private lemma bridgeless_equiv {V₁ E₁ V₂ E₂ : Type}
    (tail₁ head₁ : E₁ → V₁) (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hbr : Bridgeless tail₁ head₁) :
    Bridgeless (fun e => eV (tail₁ (eE.symm e))) (fun e => eV (head₁ (eE.symm e))) := by
  intro e
  apply reflTransGen_map eV ?_ (hbr (eE.symm e))
  intro x y ⟨e', hne, hdir⟩
  refine Relation.ReflTransGen.single ⟨eE e', fun heq => hne (by simpa using congrArg eE.symm heq), ?_⟩
  rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · left; simp [ht, hh]
  · right; simp [ht, hh]

private lemma flow_equiv_back {V₁ E₁ V₂ E₂ : Type}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂]
    (tail₁ head₁ : E₁ → V₁) (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (k : ℕ) (f : E₂ → ℤ)
    (hf : IsNowhereZeroFlow (fun e => eV (tail₁ (eE.symm e))) (fun e => eV (head₁ (eE.symm e))) k f) :
    IsNowhereZeroFlow tail₁ head₁ k (fun e => f (eE e)) := by
  refine ⟨fun e => hf.1 (eE e), fun v => ?_⟩
  have hv := hf.2 (eV v)
  have hsum : ∀ (p : E₁ → V₁),
      (∑ e ∈ univ.filter (fun e => p e = v), f (eE e)) =
      ∑ e' ∈ univ.filter (fun e' => eV (p (eE.symm e')) = eV v), f e' := by
    intro p
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      simp [he]
    · intro a _ b _ hab
      exact eE.injective hab
    · intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he'
      exact ⟨eE.symm e', by simp [eV.injective he'], by simp⟩
    · intro _ _; rfl
  rw [hsum head₁, hsum tail₁]
  exact hv

private lemma hasZ22Flow_equiv {n m : ℕ} (tail head : Fin m → Fin n)
    (eV : Fin n ≃ Fin n) (eE : Fin m ≃ Fin m)
    (h : HasZ22Flow (fun e => eV (tail (eE.symm e))) (fun e => eV (head (eE.symm e)))) :
    HasZ22Flow tail head := by
  rcases h with ⟨g, hnz, hbal⟩
  refine ⟨fun e => g (eE e), fun e => hnz (eE e), fun v => ?_⟩
  have hv := hbal (eV v)
  have hsum : ∀ (p : Fin m → Fin n),
      (∑ e ∈ univ.filter (fun e => p e = v), g (eE e)) =
      ∑ e' ∈ univ.filter (fun e' => eV (p (eE.symm e')) = eV v), g e' := by
    intro p
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      simp [he]
    · intro a _ b _ hab
      exact eE.injective hab
    · intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he'
      exact ⟨eE.symm e', by simp [eV.injective he'], by simp⟩
    · intro _ _; rfl
  rw [hsum head, hsum tail]
  exact hv

/-! ## Section 2: Orienting an even subgraph into a 2-flow, and Z22 -> 4-flow -/

private def esrc {n m : ℕ} (tail head : Fin m → Fin n) (p : Fin m × Bool) : Fin n :=
  if p.2 then tail p.1 else head p.1

private def edst {n m : ℕ} (tail head : Fin m → Fin n) (p : Fin m × Bool) : Fin n :=
  if p.2 then head p.1 else tail p.1

private def ValidTrail {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin m))
    (v0 : Fin n) : List (Fin m × Bool) → Fin n → Prop
  | [], w => w = v0
  | p :: L, w =>
      p.1 ∈ S ∧ p.1 ∉ L.map Prod.fst ∧ edst tail head p = w ∧
        ValidTrail tail head S v0 L (esrc tail head p)

private lemma validTrail_nodup {n m : ℕ} {tail head : Fin m → Fin n} {S : Finset (Fin m)}
    {v0 w : Fin n} {L : List (Fin m × Bool)} (h : ValidTrail tail head S v0 L w) :
    (L.map Prod.fst).Nodup := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rcases h with ⟨_, hnot, _, hL⟩
    exact List.nodup_cons.mpr ⟨hnot, ih hL⟩

private lemma validTrail_subset {n m : ℕ} {tail head : Fin m → Fin n} {S : Finset (Fin m)}
    {v0 w : Fin n} {L : List (Fin m × Bool)} (h : ValidTrail tail head S v0 L w) :
    ∀ e ∈ L.map Prod.fst, e ∈ S := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rcases h with ⟨hp, _, _, hL⟩
    intro e he
    simp only [List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hp
    · exact ih hL e he

private lemma validTrail_length_le {n m : ℕ} {tail head : Fin m → Fin n} {S : Finset (Fin m)}
    {v0 w : Fin n} {L : List (Fin m × Bool)} (h : ValidTrail tail head S v0 L w) :
    L.length ≤ S.card := by
  have hnd := validTrail_nodup h
  have hsub : (L.map Prod.fst).toFinset ⊆ S := by
    intro e he
    exact validTrail_subset h e (List.mem_toFinset.mp he)
  calc L.length = (L.map Prod.fst).length := by simp
    _ = (L.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card hsub

private def inCnt {n m : ℕ} (tail head : Fin m → Fin n) (L : List (Fin m × Bool)) (v : Fin n) : ℕ :=
  (L.filter (fun p => decide (edst tail head p = v))).length

private def outCnt {n m : ℕ} (tail head : Fin m → Fin n) (L : List (Fin m × Bool)) (v : Fin n) : ℕ :=
  (L.filter (fun p => decide (esrc tail head p = v))).length

private lemma validTrail_cnt_eq {n m : ℕ} {tail head : Fin m → Fin n} {S : Finset (Fin m)}
    {v0 w : Fin n} {L : List (Fin m × Bool)} (h : ValidTrail tail head S v0 L w) (v : Fin n) :
    inCnt tail head L v + (if v = v0 then 1 else 0) =
    outCnt tail head L v + (if v = w then 1 else 0) := by
  induction L generalizing w with
  | nil =>
    simp only [ValidTrail] at h
    subst h
    simp [inCnt, outCnt]
  | cons p L ih =>
    rcases h with ⟨_, _, hdst, hL⟩
    have hih := ih hL
    have hin : inCnt tail head (p :: L) v =
        inCnt tail head L v + (if v = w then 1 else 0) := by
      simp only [inCnt, List.filter_cons, hdst]
      by_cases hvw : v = w
      · subst hvw; simp [Nat.add_comm]
      · have hne : w ≠ v := Ne.symm hvw
        simp [hvw, hne]
    have hout : outCnt tail head (p :: L) v =
        outCnt tail head L v + (if v = esrc tail head p then 1 else 0) := by
      simp only [outCnt, List.filter_cons]
      by_cases hvu : v = esrc tail head p
      · subst hvu; simp [Nat.add_comm]
      · have hne : esrc tail head p ≠ v := Ne.symm hvu
        simp [hvu, hne]
    omega

private lemma trail_inc_eq {n m : ℕ} (tail head : Fin m → Fin n) (L : List (Fin m × Bool))
    (hnd : (L.map Prod.fst).Nodup) (v : Fin n) :
    inCnt tail head L v + outCnt tail head L v =
    ((L.map Prod.fst).toFinset.filter (fun e => head e = v)).card +
    ((L.map Prod.fst).toFinset.filter (fun e => tail e = v)).card := by
  induction L with
  | nil => simp [inCnt, outCnt]
  | cons p L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hndL⟩
    have hih := ih hndL
    have hmem : p.1 ∉ (L.map Prod.fst).toFinset := by simpa using hnot
    have htoF : ((p :: L).map Prod.fst).toFinset = insert p.1 (L.map Prod.fst).toFinset := by
      simp
    rw [htoF]
    have hcard : ∀ (q : Fin m → Prop) [DecidablePred q],
        ((insert p.1 (L.map Prod.fst).toFinset).filter q).card =
        ((L.map Prod.fst).toFinset.filter q).card + (if q p.1 then 1 else 0) := by
      intro q _
      rw [Finset.filter_insert]
      by_cases hq : q p.1
      · rw [if_pos hq, if_pos hq, Finset.card_insert_of_notMem]
        intro hmem'; exact hmem (Finset.mem_filter.mp hmem').1
      · rw [if_neg hq, if_neg hq]; omega
    rw [hcard (fun e => head e = v), hcard (fun e => tail e = v)]
    have hin : inCnt tail head (p :: L) v =
        inCnt tail head L v + (if edst tail head p = v then 1 else 0) := by
      simp only [inCnt, List.filter_cons]
      split_ifs <;> simp_all <;> omega
    have hout : outCnt tail head (p :: L) v =
        outCnt tail head L v + (if esrc tail head p = v then 1 else 0) := by
      simp only [outCnt, List.filter_cons]
      split_ifs <;> simp_all <;> omega
    rw [hin, hout]
    rcases p with ⟨e, d⟩
    cases d <;> simp only [esrc, edst, Bool.false_eq_true, ↓reduceIte] <;> omega

private def trailFlow {m : ℕ} : List (Fin m × Bool) → Fin m → ℤ
  | [], _ => 0
  | (e', d) :: L, e => (if e = e' then (if d then 1 else -1) else 0) + trailFlow L e

private lemma trailFlow_zero_of_not_mem {m : ℕ} (L : List (Fin m × Bool)) (e : Fin m)
    (he : e ∉ L.map Prod.fst) : trailFlow L e = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨e', d⟩
    simp only [List.map_cons, List.mem_cons, not_or] at he
    simp [trailFlow, he.1, ih he.2]

private lemma trailFlow_pm_one_of_mem {m : ℕ} (L : List (Fin m × Bool))
    (hnd : (L.map Prod.fst).Nodup) (e : Fin m) (he : e ∈ L.map Prod.fst) :
    trailFlow L e = 1 ∨ trailFlow L e = -1 := by
  induction L with
  | nil => simp at he
  | cons p L ih =>
    rcases p with ⟨e', d⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd he
    rcases he with rfl | heL
    · have hz := trailFlow_zero_of_not_mem L e hnd.1
      cases d <;> simp [trailFlow, hz]
    · have hne : e ≠ e' := fun h => hnd.1 (h ▸ heL)
      simp only [trailFlow, hne, ↓reduceIte, zero_add]
      exact ih hnd.2 heL

private lemma trailFlow_net {n m : ℕ} (tail head : Fin m → Fin n) (L : List (Fin m × Bool)) (v : Fin n) :
    (∑ e ∈ univ.filter (fun e => head e = v), trailFlow L e) -
    (∑ e ∈ univ.filter (fun e => tail e = v), trailFlow L e) =
    (inCnt tail head L v : ℤ) - (outCnt tail head L v : ℤ) := by
  induction L with
  | nil => simp [trailFlow, inCnt, outCnt]
  | cons p L ih =>
    rcases p with ⟨e', d⟩
    have hstep : ∀ (q : Fin m → Prop) [DecidablePred q],
        (∑ e ∈ univ.filter q, trailFlow ((e', d) :: L) e) =
        (if q e' then (if d then (1 : ℤ) else -1) else 0) +
        ∑ e ∈ univ.filter q, trailFlow L e := by
      intro q _
      simp only [trailFlow, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and]
    rw [hstep (fun e => head e = v), hstep (fun e => tail e = v)]
    have hin : (inCnt tail head ((e', d) :: L) v : ℤ) =
        (inCnt tail head L v : ℤ) + (if edst tail head (e', d) = v then 1 else 0) := by
      simp only [inCnt, List.filter_cons]
      split_ifs <;> simp_all <;> omega
    have hout : (outCnt tail head ((e', d) :: L) v : ℤ) =
        (outCnt tail head L v : ℤ) + (if esrc tail head (e', d) = v then 1 else 0) := by
      simp only [outCnt, List.filter_cons]
      split_ifs <;> simp_all <;> omega
    rw [hin, hout]
    cases d <;> simp only [esrc, edst, Bool.true_eq_false, ↓reduceIte] <;>
      (by_cases h1 : head e' = v <;> by_cases h2 : tail e' = v <;> simp [h1, h2] <;> linarith)

private lemma exists_two_flow_of_even {n m : ℕ} (tail head : Fin m → Fin n) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k → IsEvenSub tail head S →
      ∃ f : Fin m → ℤ,
        (∀ e, e ∈ S → (f e = 1 ∨ f e = -1)) ∧
        (∀ e, e ∉ S → f e = 0) ∧
        ∀ v : Fin n,
          (∑ e ∈ univ.filter (fun e => head e = v), f e) =
          (∑ e ∈ univ.filter (fun e => tail e = v), f e) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hS
    by_cases hEmpty : S = ∅
    · subst hEmpty
      exact ⟨fun _ => 0, fun _ h => by simp at h, fun _ _ => rfl, fun _ => by simp⟩
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let v0 := tail e0
      have hExLen : ∃ len : ℕ, 1 ≤ len ∧ len ≤ S.card ∧
          ∃ L : List (Fin m × Bool), ∃ w : Fin n, L.length = len ∧ ValidTrail tail head S v0 L w := by
        refine ⟨1, le_rfl, ?_, [(e0, true)], head e0, rfl, he0, by simp, rfl, rfl⟩
        exact Finset.one_le_card.mpr ⟨e0, he0⟩
      letI : DecidablePred (fun len : ℕ =>
        ∃ L : List (Fin m × Bool), ∃ w : Fin n, L.length = len ∧ ValidTrail tail head S v0 L w) :=
        Classical.decPred _
      let lens := (Finset.Icc 1 S.card).filter (fun len =>
        ∃ L : List (Fin m × Bool), ∃ w : Fin n, L.length = len ∧ ValidTrail tail head S v0 L w)
      have hne_lens : lens.Nonempty := by
        rcases hExLen with ⟨len, h1, h2, L, w, hlen, hv⟩
        exact ⟨len, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, L, w, hlen, hv⟩⟩
      let maxLen := lens.max' hne_lens
      have hmax_mem : maxLen ∈ lens := Finset.max'_mem lens hne_lens
      obtain ⟨hmax_icc, L, w, hLlen, hLvalid⟩ := Finset.mem_filter.mp hmax_mem
      have hmax_ge : ∀ len', (∃ L' w', L'.length = len' ∧ ValidTrail tail head S v0 L' w') →
          len' ≤ maxLen := by
        intro len' ⟨L', w', hlen', hv'⟩
        by_cases h0 : len' = 0
        · have := (Finset.mem_Icc.mp hmax_icc).1; omega
        · apply Finset.le_max'
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hlen' ▸ validTrail_length_le hv'⟩, L', w', hlen', hv'⟩
      have hsplit_gen : ∀ (T : Finset (Fin m)), T ⊆ S → ∀ (q : Fin m → Prop) [DecidablePred q],
          (S.filter q).card = (T.filter q).card + ((S \ T).filter q).card := by
        intro T hTsub q _
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff]
          constructor
          · intro ⟨heS, hq⟩
            by_cases heT : e ∈ T
            · exact Or.inl ⟨heT, hq⟩
            · exact Or.inr ⟨⟨heS, heT⟩, hq⟩
          · rintro (⟨heT, hq⟩ | ⟨⟨heS, _⟩, hq⟩)
            · exact ⟨hTsub heT, hq⟩
            · exact ⟨heS, hq⟩
        · rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 (Finset.mem_filter.mp he1).1
      have hw_eq : w = v0 := by
        by_contra hne
        have hcnt := validTrail_cnt_eq hLvalid w
        rw [if_neg hne, if_pos rfl] at hcnt
        have hnd := validTrail_nodup hLvalid
        let T := (L.map Prod.fst).toFinset
        have hinc : inCnt tail head L w + outCnt tail head L w =
            (T.filter (fun e => head e = w)).card + (T.filter (fun e => tail e = w)).card :=
          trail_inc_eq tail head L hnd w
        have hTsub : T ⊆ S := fun e he => validTrail_subset hLvalid e (List.mem_toFinset.mp he)
        have hSw := hS w
        rw [hsplit_gen T hTsub (fun e => head e = w), hsplit_gen T hTsub (fun e => tail e = w)] at hSw
        have hrem_pos : 0 < ((S \ T).filter (fun e => head e = w)).card +
            ((S \ T).filter (fun e => tail e = w)).card := by
          rcases hSw with ⟨t, ht⟩
          omega
        have hex_e : ∃ e' ∈ S \ T, head e' = w ∨ tail e' = w := by
          by_cases h1 : 0 < ((S \ T).filter (fun e => head e = w)).card
          · obtain ⟨e', he'⟩ := Finset.card_pos.mp h1
            exact ⟨e', (Finset.mem_filter.mp he').1, Or.inl (Finset.mem_filter.mp he').2⟩
          · have h2 : 0 < ((S \ T).filter (fun e => tail e = w)).card := by omega
            obtain ⟨e', he'⟩ := Finset.card_pos.mp h2
            exact ⟨e', (Finset.mem_filter.mp he').1, Or.inr (Finset.mem_filter.mp he').2⟩
        obtain ⟨e', he'ST, hdir⟩ := hex_e
        obtain ⟨he'S, he'nT⟩ := Finset.mem_sdiff.mp he'ST
        have he'nL : e' ∉ L.map Prod.fst := fun hm => he'nT (List.mem_toFinset.mpr hm)
        have hstep : ∃ d : Bool, esrc tail head (e', d) = w := by
          rcases hdir with hh | ht
          · exact ⟨false, by simp [esrc, hh]⟩
          · exact ⟨true, by simp [esrc, ht]⟩
        obtain ⟨d, hd⟩ := hstep
        have hv' : ValidTrail tail head S v0 ((e', d) :: L) (edst tail head (e', d)) :=
          ⟨he'S, he'nL, rfl, hd ▸ hLvalid⟩
        have hle := hmax_ge (L.length + 1) ⟨(e', d) :: L, edst tail head (e', d), by simp, hv'⟩
        omega
      subst hw_eq
      let T := (L.map Prod.fst).toFinset
      have hnd := validTrail_nodup hLvalid
      have hTsub : T ⊆ S := fun e he => validTrail_subset hLvalid e (List.mem_toFinset.mp he)
      have hTpos : 0 < T.card := by
        have hlen1 : 1 ≤ L.length := hLlen ▸ (Finset.mem_Icc.mp hmax_icc).1
        have : T.card = L.length := by
          change (L.map Prod.fst).toFinset.card = L.length
          rw [List.toFinset_card_of_nodup hnd, List.length_map]
        omega
      have hS'lt : (S \ T).card < k := by
        rw [← hcard, Finset.card_sdiff_of_subset hTsub]
        omega
      have hS'even : IsEvenSub tail head (S \ T) := by
        intro v
        have hcnt := validTrail_cnt_eq hLvalid v
        have hinout : inCnt tail head L v = outCnt tail head L v := by omega
        have hinc : inCnt tail head L v + outCnt tail head L v =
            (T.filter (fun e => head e = v)).card + (T.filter (fun e => tail e = v)).card :=
          trail_inc_eq tail head L hnd v
        have hSv := hS v
        rw [hsplit_gen T hTsub (fun e => head e = v), hsplit_gen T hTsub (fun e => tail e = v)] at hSv
        rcases hSv with ⟨t, ht⟩
        refine ⟨t - inCnt tail head L v, ?_⟩
        omega
      obtain ⟨f', hf'pm, hf'zero, hf'bal⟩ := ih (S \ T).card hS'lt (S \ T) rfl hS'even
      refine ⟨fun e => f' e + trailFlow L e, ?_, ?_, ?_⟩
      · intro e heS
        by_cases heT : e ∈ T
        · have heL : e ∈ L.map Prod.fst := List.mem_toFinset.mp heT
          have hf0 : f' e = 0 := hf'zero e (by simp [Finset.mem_sdiff, heT])
          simp only [hf0, zero_add]
          exact trailFlow_pm_one_of_mem L hnd e heL
        · have heL : e ∉ L.map Prod.fst := fun hm => heT (List.mem_toFinset.mpr hm)
          simp only [trailFlow_zero_of_not_mem L e heL, add_zero]
          exact hf'pm e (Finset.mem_sdiff.mpr ⟨heS, heT⟩)
      · intro e henS
        have henT : e ∉ T := fun hm => henS (hTsub hm)
        have heL : e ∉ L.map Prod.fst := fun hm => henT (List.mem_toFinset.mpr hm)
        simp only [hf'zero e (by simp [Finset.mem_sdiff, henS]), trailFlow_zero_of_not_mem L e heL, add_zero]
      · intro v
        simp only [Finset.sum_add_distrib]
        have hnet := trailFlow_net tail head L v
        have hcnt := validTrail_cnt_eq hLvalid v
        have hbalL : (∑ e ∈ univ.filter (fun e => head e = v), trailFlow L e) =
            ∑ e ∈ univ.filter (fun e => tail e = v), trailFlow L e := by
          have : (inCnt tail head L v : ℤ) = (outCnt tail head L v : ℤ) := by omega
          linarith
        rw [hf'bal v, hbalL]

private lemma exists_four_flow_of_z22 {n m : ℕ} (tail head : Fin m → Fin n)
    (h : HasZ22Flow tail head) :
    ∃ f : Fin m → ℤ, IsNowhereZeroFlow tail head 4 f := by
  rcases h with ⟨g, hnz, hbal⟩
  let E1 : Finset (Fin m) := univ.filter (fun e => (g e).1 = 1)
  let E2 : Finset (Fin m) := univ.filter (fun e => (g e).2 = 1)
  have hsum_fst : ∀ (q : Fin m → Prop) [DecidablePred q],
      (∑ e ∈ univ.filter q, (g e).1) = ((E1.filter q).card : ZMod 2) := by
    intro q _
    have h1 : (∑ e ∈ (univ.filter q).filter (fun e => (g e).1 = 1), (1 : ZMod 2)) =
        ∑ e ∈ univ.filter q, (g e).1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases zmod2_eq_zero_or_one (g e).1 with h0 | h0 <;> simp [h0]
    rw [← h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext e; simp [E1, and_comm]
  have hsum_snd : ∀ (q : Fin m → Prop) [DecidablePred q],
      (∑ e ∈ univ.filter q, (g e).2) = ((E2.filter q).card : ZMod 2) := by
    intro q _
    have h1 : (∑ e ∈ (univ.filter q).filter (fun e => (g e).2 = 1), (1 : ZMod 2)) =
        ∑ e ∈ univ.filter q, (g e).2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases zmod2_eq_zero_or_one (g e).2 with h0 | h0 <;> simp [h0]
    rw [← h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext e; simp [E2, and_comm]
  have hE1 : IsEvenSub tail head E1 := by
    intro v
    have hv := congrArg Prod.fst (hbal v)
    simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero, hsum_fst] at hv
    rw [← Nat.cast_add, zmod2_natCast_eq_zero_iff] at hv
    exact hv
  have hE2 : IsEvenSub tail head E2 := by
    intro v
    have hv := congrArg Prod.snd (hbal v)
    simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero, hsum_snd] at hv
    rw [← Nat.cast_add, zmod2_natCast_eq_zero_iff] at hv
    exact hv
  obtain ⟨f1, hf1pm, hf1z, hf1b⟩ := exists_two_flow_of_even tail head E1.card E1 rfl hE1
  obtain ⟨f2, hf2pm, hf2z, hf2b⟩ := exists_two_flow_of_even tail head E2.card E2 rfl hE2
  refine ⟨fun e => 2 * f1 e + f2 e, ?_, ?_⟩
  · intro e
    have hcov : e ∈ E1 ∨ e ∈ E2 := by
      rcases zmod2_eq_zero_or_one (g e).1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (g e).2 with h2 | h2
      · exfalso; exact hnz e (Prod.ext h1 h2)
      · exact Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, h2⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, h1⟩)
    by_cases h1 : e ∈ E1 <;> by_cases h2 : e ∈ E2
    · rcases hf1pm e h1 with a | a <;> rcases hf2pm e h2 with b | b <;> simp [a, b]
    · rcases hf1pm e h1 with a | a <;> simp [a, hf2z e h2]
    · rcases hf2pm e h2 with b | b <;> simp [b, hf1z e h1]
    · exfalso; rcases hcov with hc | hc <;> contradiction
  · intro v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf1b v, hf2b v]

/-! ## Section 3: Generic contraction lemmas for Z22 flows -/

private lemma bridgeless_contract {n n' m m' : ℕ}
    (tail head : Fin m → Fin n) (phi : Fin n → Fin n')
    (emb : Fin m' ↪ Fin m)
    (hKeep : ∀ e, phi (tail e) ≠ phi (head e) → e ∈ Set.range emb)
    (hbr : Bridgeless tail head) :
    Bridgeless (fun i => phi (tail (emb i))) (fun i => phi (head (emb i))) := by
  intro i
  apply reflTransGen_map phi ?_ (hbr (emb i))
  intro b c ⟨e', hne, hdir⟩
  by_cases hsame : phi b = phi c
  · rw [hsame]
  · have hne_th : phi (tail e') ≠ phi (head e') := by
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsame
      · exact Ne.symm hsame
    obtain ⟨j, hj⟩ := hKeep e' hne_th
    refine Relation.ReflTransGen.single ⟨j, fun hji => hne (by rw [← hj, hji]), ?_⟩
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · left; simp [hj, ht, hh]
    · right; simp [hj, ht, hh]

private lemma sum_z22_fiber {n n' m m' : ℕ}
    (tail head : Fin m → Fin n) (phi : Fin n → Fin n')
    (emb : Fin m' ↪ Fin m) (g' : Fin m' → Z22) (g : Fin m → Z22)
    (hg_emb : ∀ i, g (emb i) = g' i)
    (hg_drop : ∀ e, e ∉ Set.range emb → g e = 0)
    (hbal' : ∀ w : Fin n',
      (∑ i ∈ univ.filter (fun i => phi (head (emb i)) = w), g' i) +
      (∑ i ∈ univ.filter (fun i => phi (tail (emb i)) = w), g' i) = 0)
    (w : Fin n') :
    (∑ v ∈ univ.filter (fun v => phi v = w),
      ((∑ e ∈ univ.filter (fun e => head e = v), g e) +
       (∑ e ∈ univ.filter (fun e => tail e = v), g e))) = 0 := by
  have hmerge : ∀ (p : Fin m → Fin n),
      (∑ v ∈ univ.filter (fun v => phi v = w), ∑ e ∈ univ.filter (fun e => p e = v), g e) =
      ∑ i ∈ univ.filter (fun i => phi (p (emb i)) = w), g' i := by
    intro p
    rw [Finset.sum_sigma']
    have h1 : (∑ x ∈ (univ.filter (fun v => phi v = w)).sigma (fun v => univ.filter (fun e => p e = v)), g x.2) =
        ∑ e ∈ univ.filter (fun e => phi (p e) = w), g e := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx ⊢
        rw [hx.2, hx.1]
      · intro a ha b hb hab
        rcases a with ⟨av, ae⟩
        rcases b with ⟨bv, be⟩
        dsimp only at hab
        subst hab
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at ha hb
        have hv : av = bv := ha.2.symm.trans hb.2
        subst hv; rfl
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        exact ⟨⟨p e, e⟩, by simp [he], rfl⟩
      · intro _ _; rfl
    rw [h1]
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ => emb i) ?_ ?_ ?_ ?_
    · intro i hi _
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ _ i₂ _ _ h
      exact emb.injective h
    · intro e he hne
      by_cases hmem : e ∈ Set.range emb
      · obtain ⟨i, rfl⟩ := hmem
        refine ⟨i, ?_, ?_, rfl⟩
        · simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he
        · rwa [← hg_emb i]
      · exact absurd (hg_drop e hmem) hne
    · intro i _ _; exact (hg_emb i).symm
  rw [Finset.sum_add_distrib, hmerge head, hmerge tail]
  exact hbal' w

private lemma z22_vertex_sum_add {n m : ℕ} (tail head : Fin m → Fin n)
    (g1 g2 : Fin m → Z22) (v : Fin n) :
    ((∑ e ∈ univ.filter (fun e => head e = v), (g1 e + g2 e)) +
     (∑ e ∈ univ.filter (fun e => tail e = v), (g1 e + g2 e))) =
    ((∑ e ∈ univ.filter (fun e => head e = v), g1 e) +
     (∑ e ∈ univ.filter (fun e => tail e = v), g1 e)) +
    ((∑ e ∈ univ.filter (fun e => head e = v), g2 e) +
     (∑ e ∈ univ.filter (fun e => tail e = v), g2 e)) := by
  simp only [Finset.sum_add_distrib]
  abel

private lemma z22_single_edge_sum {n m : ℕ} (tail head : Fin m → Fin n)
    (e0 : Fin m) (a : Z22) (v : Fin n) :
    (∑ e ∈ univ.filter (fun e => head e = v), (if e = e0 then a else (0 : Z22))) +
    (∑ e ∈ univ.filter (fun e => tail e = v), (if e = e0 then a else (0 : Z22))) =
    (if head e0 = v then a else 0) + (if tail e0 = v then a else 0) := by
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and]

private lemma fin_cast_symm {a b : ℕ} (h : a = b) (x : Fin a) :
    (x.cast h).cast h.symm = x := rfl

private lemma fin_cast_symm' {a b : ℕ} (h : a = b) (x : Fin b) :
    (x.cast h.symm).cast h = x := rfl

private lemma fin_cast_eq {a b : ℕ} {h : a = b} {x y : Fin a} (hxy : x.cast h = y.cast h) : x = y :=
  Fin.ext (by have := congrArg (fun z : Fin b => z.val) hxy; exact this)

private lemma z22_of_loop {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (e0 : Fin m) (hloop : tail e0 = head e0)
    (ih : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
      ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h)
    (hn : n ≤ 9) : HasZ22Flow tail head := by
  have hm : 0 < m := Fin.pos e0
  let eE := Fintype.equivFin {e : Fin m // e ≠ e0}
  have hcardE : Fintype.card {e : Fin m // e ≠ e0} = m - 1 := by
    simp [Fintype.card_subtype_compl]
  let emb : Fin (m - 1) ↪ Fin m :=
    ⟨fun i => (eE.symm (i.cast hcardE.symm)).1, fun i j hij => by
      have h1 := eE.symm.apply_eq_iff_eq.mp (Subtype.ext hij)
      exact fin_cast_eq h1⟩
  have hemb : ∀ i, emb i = (eE.symm (i.cast hcardE.symm)).1 := fun _ => rfl
  have hKeep : ∀ e, tail e ≠ head e → e ∈ Set.range emb := by
    intro e hne
    have hne0 : e ≠ e0 := fun h => hne (h ▸ hloop)
    refine ⟨(eE ⟨e, hne0⟩).cast hcardE, ?_⟩
    rw [hemb]; rw [fin_cast_symm]; simp
  have hbr' := bridgeless_contract tail head id emb hKeep hbr
  obtain ⟨g', hnz', hbal'⟩ := ih hn (by omega) _ _ hbr'
  let g0 : Fin m → Z22 := fun e => if he : e ≠ e0 then g' ((eE ⟨e, he⟩).cast hcardE) else 0
  let g1 : Fin m → Z22 := fun e => if e = e0 then ((1 : ZMod 2), (0 : ZMod 2)) else 0
  refine ⟨fun e => g0 e + g1 e, ?_, ?_⟩
  · intro e
    by_cases he : e = e0
    · subst he; simp [g0, g1]
    · dsimp only [g0, g1]
      rw [dif_pos he, if_neg he, add_zero]
      exact hnz' _
  · intro v
    rw [z22_vertex_sum_add, z22_single_edge_sum, hloop]
    have hfib := sum_z22_fiber tail head id emb g' g0
      (fun i => by
        have hne : emb i ≠ e0 := (eE.symm (i.cast hcardE.symm)).2
        dsimp only [g0]
        rw [dif_pos hne]
        congr 1
        have hsub : (⟨emb i, hne⟩ : {e : Fin m // e ≠ e0}) = eE.symm (i.cast hcardE.symm) := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply, fin_cast_symm'])
      (fun e hnot => by
        by_cases he : e = e0
        · simp [g0, he]
        · exfalso; exact hnot ⟨(eE ⟨e, he⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩)
      hbal' v
    have hfilt : univ.filter (fun x : Fin n => id x = v) = {v} := by ext x; simp
    rw [hfilt, Finset.sum_singleton] at hfib
    rw [hfib, zero_add]
    by_cases hv : head e0 = v <;> simp [hv, zmod2_add_self]

private lemma z22_of_isolated {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (v0 : Fin n) (hiso : ∀ e, tail e ≠ v0 ∧ head e ≠ v0) (hn2 : 2 ≤ n)
    (ih : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
      ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h)
    (hn : n ≤ 9) : HasZ22Flow tail head := by
  let eV := Fintype.equivFin {v : Fin n // v ≠ v0}
  have hcardV : Fintype.card {v : Fin n // v ≠ v0} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  let vOther : Fin (n - 1) := ⟨0, by omega⟩
  let phi : Fin n → Fin (n - 1) := fun v =>
    if hv : v ≠ v0 then (eV ⟨v, hv⟩).cast hcardV else vOther
  have hbr' := bridgeless_contract tail head phi (Function.Embedding.refl _)
    (fun e _ => ⟨e, rfl⟩) hbr
  obtain ⟨g, hnz, hbal'⟩ := ih (by omega) (by omega) _ _ hbr'
  refine ⟨g, hnz, fun v => ?_⟩
  by_cases hv : v = v0
  · subst hv
    have h1 : univ.filter (fun e => head e = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; exact (hiso e).2
    have h2 : univ.filter (fun e => tail e = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; exact (hiso e).1
    rw [h1, h2]; simp
  · have hv' := hbal' ((eV ⟨v, hv⟩).cast hcardV)
    have hflt : ∀ (p : Fin m → Fin n), (∀ e, p e ≠ v0) →
        univ.filter (fun e => phi (p e) = (eV ⟨v, hv⟩).cast hcardV) =
        univ.filter (fun e => p e = v) := by
      intro p hp
      ext e
      simp only [mem_filter, mem_univ, true_and]
      dsimp only [phi]
      rw [dif_pos (hp e)]
      constructor
      · intro h
        exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
      · intro h; subst h; rfl
    change (∑ e ∈ univ.filter (fun e => phi (head e) = (eV ⟨v, hv⟩).cast hcardV), g e) +
           (∑ e ∈ univ.filter (fun e => phi (tail e) = (eV ⟨v, hv⟩).cast hcardV), g e) = 0 at hv'
    rw [hflt head (fun e => (hiso e).2), hflt tail (fun e => (hiso e).1)] at hv'
    exact hv'

private lemma no_deg_one {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (hnl : ∀ e, tail e ≠ head e) (v0 : Fin n) (e0 : Fin m)
    (hinc : tail e0 = v0 ∨ head e0 = v0)
    (huniq : ∀ e, (tail e = v0 ∨ head e = v0) → e = e0) : False := by
  have hreach := hbr e0
  have hne : tail e0 ≠ head e0 := hnl e0
  rcases hinc with ht | hh
  · have hstay : ∀ x, Relation.ReflTransGen (AdjWithout tail head e0) (tail e0) x → x = v0 := by
      intro x hx
      induction hx with
      | refl => exact ht
      | @tail b c _ hstep ih =>
        subst ih
        rcases hstep with ⟨e', he'ne, ⟨ht', _⟩ | ⟨_, hh'⟩⟩
        · exact absurd (huniq e' (Or.inl ht')) he'ne
        · exact absurd (huniq e' (Or.inr hh')) he'ne
    exact hne (ht.trans (hstay _ hreach).symm)
  · have hstay : ∀ x, Relation.ReflTransGen (AdjWithout tail head e0) (tail e0) x → x ≠ v0 := by
      intro x hx
      induction hx with
      | refl => exact fun h => hne (h.trans hh.symm)
      | @tail b c _ hstep ih =>
        intro hc; subst hc
        rcases hstep with ⟨e', he'ne, ⟨_, hh'⟩ | ⟨ht', _⟩⟩
        · exact absurd (huniq e' (Or.inr hh')) he'ne
        · exact absurd (huniq e' (Or.inl ht')) he'ne
    exact hstay _ hreach hh

private lemma z22_of_parallel {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (hnl : ∀ e, tail e ≠ head e) (e1 e2 : Fin m) (hne12 : e1 ≠ e2)
    (hpar : (tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2))
    (ih : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
      ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h)
    (hn : n ≤ 9) : HasZ22Flow tail head := by
  let u := tail e1
  let v := head e1
  have huv : u ≠ v := hnl e1
  let eV := Fintype.equivFin {x : Fin n // x ≠ v}
  have hcardV : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  let phi : Fin n → Fin (n - 1) := fun x =>
    if hx : x ≠ v then (eV ⟨x, hx⟩).cast hcardV else (eV ⟨u, huv⟩).cast hcardV
  let eE := Fintype.equivFin {e : Fin m // e ≠ e1 ∧ e ≠ e2}
  have hcardE : Fintype.card {e : Fin m // e ≠ e1 ∧ e ≠ e2} = m - 2 := by
    have hsub : ({e1, e2} : Finset (Fin m)).card = 2 := Finset.card_pair hne12
    have heq : Fintype.card {e : Fin m // e ≠ e1 ∧ e ≠ e2} =
        (univ \ ({e1, e2} : Finset (Fin m))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext e; simp [not_or]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hsub]
  let emb : Fin (m - 2) ↪ Fin m :=
    ⟨fun i => (eE.symm (i.cast hcardE.symm)).1, fun i j hij => by
      exact fin_cast_eq (eE.symm.apply_eq_iff_eq.mp (Subtype.ext hij))⟩
  have hemb : ∀ i, emb i = (eE.symm (i.cast hcardE.symm)).1 := fun _ => rfl
  have hphi_uv : phi u = phi v := by simp [phi, huv]
  have hKeep : ∀ e, phi (tail e) ≠ phi (head e) → e ∈ Set.range emb := by
    intro e hne
    have h1 : e ≠ e1 := fun h => hne (by subst h; exact hphi_uv)
    have h2 : e ≠ e2 := by
      intro h; subst h
      rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hne (by rw [← ht, ← hh]; exact hphi_uv)
      · exact hne (by rw [← ht, ← hh]; exact hphi_uv.symm)
    exact ⟨(eE ⟨e, h1, h2⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩
  have hbr' := bridgeless_contract tail head phi emb hKeep hbr
  have hn1 : 1 ≤ n := Fin.pos u
  have hm2 : 2 ≤ m := by
    have : ({e1, e2} : Finset (Fin m)).card ≤ (univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hne12, Finset.card_univ, Fintype.card_fin] at this
    exact this
  obtain ⟨g', hnz', hbal'⟩ := ih (by omega) (by omega) _ _ hbr'
  let g0 : Fin m → Z22 := fun e =>
    if he : e ≠ e1 ∧ e ≠ e2 then g' ((eE ⟨e, he⟩).cast hcardE) else 0
  let s (x : Fin n) : Z22 :=
    (∑ e ∈ univ.filter (fun e => head e = x), g0 e) +
    (∑ e ∈ univ.filter (fun e => tail e = x), g0 e)
  have hfib := sum_z22_fiber tail head phi emb g' g0
    (fun i => by
      have hne : emb i ≠ e1 ∧ emb i ≠ e2 := (eE.symm (i.cast hcardE.symm)).2
      dsimp only [g0]; rw [dif_pos hne]; congr 1
      have hsub : (⟨emb i, hne⟩ : {e : Fin m // e ≠ e1 ∧ e ≠ e2}) = eE.symm (i.cast hcardE.symm) := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply, fin_cast_symm'])
    (fun e hnot => by
      by_cases he : e ≠ e1 ∧ e ≠ e2
      · exfalso; exact hnot ⟨(eE ⟨e, he⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩
      · simp [g0, he])
    hbal'
  have hsu_sv : s u = s v := by
    have h0 := hfib (phi u)
    have hflt : univ.filter (fun x : Fin n => phi x = phi u) = {u, v} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      dsimp only [phi]
      rw [dif_pos huv]
      by_cases hxv : x = v
      · simp [hxv]
      · rw [dif_pos hxv]
        simp only [hxv, or_false]
        constructor
        · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
        · intro h; subst h; rfl
    rw [hflt, Finset.sum_pair huv] at h0
    exact (z22_add_eq_zero_iff _ _).mp h0
  obtain ⟨a, b, ha, hb, hab⟩ := z22_split_two (s u)
  let g1 : Fin m → Z22 := fun e => if e = e1 then a else 0
  let g2 : Fin m → Z22 := fun e => if e = e2 then b else 0
  refine ⟨fun e => g0 e + (g1 e + g2 e), ?_, ?_⟩
  · intro e
    by_cases h1 : e = e1
    · subst h1; simp [g0, g1, g2, hne12, ha]
    · by_cases h2 : e = e2
      · subst h2; simp [g0, g1, g2, Ne.symm hne12, hb]
      · have h12 : e ≠ e1 ∧ e ≠ e2 := ⟨h1, h2⟩
        dsimp only [g0, g1, g2]
        rw [dif_pos h12, if_neg h1, if_neg h2, add_zero, add_zero]
        exact hnz' _
  · intro x
    rw [z22_vertex_sum_add, z22_vertex_sum_add, z22_single_edge_sum, z22_single_edge_sum]
    have hcontrib : ∀ (e : Fin m) (p q : Fin n) (hpq : p ≠ q) (val : Z22),
        ((tail e = p ∧ head e = q) ∨ (tail e = q ∧ head e = p)) →
        (if head e = x then val else 0) + (if tail e = x then val else 0) =
        if x = p ∨ x = q then val else 0 := by
      intro e p q hpq val h
      rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        by_cases hxp : x = p <;> by_cases hxq : x = q
      all_goals
        first
        | exact absurd (hxp.symm.trans hxq) hpq
        | (subst hxp; simp [hpq, Ne.symm hpq])
        | (subst hxq; simp [hpq, Ne.symm hpq])
        | (simp [hxp, hxq, Ne.symm hxp, Ne.symm hxq])
    have he1_ends : (tail e1 = u ∧ head e1 = v) ∨ (tail e1 = v ∧ head e1 = u) := Or.inl ⟨rfl, rfl⟩
    have he2_ends : (tail e2 = u ∧ head e2 = v) ∨ (tail e2 = v ∧ head e2 = u) := by
      rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨ht.symm, hh.symm⟩
      · exact Or.inr ⟨hh.symm, ht.symm⟩
    rw [hcontrib e1 u v huv a he1_ends, hcontrib e2 u v huv b he2_ends]
    change s x + ((if x = u ∨ x = v then a else 0) + (if x = u ∨ x = v then b else 0)) = 0
    by_cases hxu : x = u
    · subst hxu; simp only [true_or, ↓reduceIte]; rw [hab]; exact z22_add_self _
    · by_cases hxv : x = v
      · subst hxv; simp only [or_true, ↓reduceIte]; rw [← hsu_sv, hab]; exact z22_add_self _
      · have h0 := hfib (phi x)
        have hflt : univ.filter (fun y : Fin n => phi y = phi x) = {x} := by
          ext y
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          dsimp only [phi]
          rw [dif_pos hxv]
          by_cases hyv : y = v
          · rw [dif_neg (not_not.mpr hyv)]
            simp only [hyv, Ne.symm hxv, iff_false]
            intro h
            exact hxu (congrArg Subtype.val (eV.injective (fin_cast_eq h))).symm
          · rw [dif_pos hyv]
            constructor
            · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
            · intro h; subst h; rfl
        rw [hflt, Finset.sum_singleton] at h0
        simp [show s x = 0 from h0, hxu, hxv]

private lemma z22_of_deg_two {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (hnl : ∀ e, tail e ≠ head e) (v0 : Fin n) (e1 e2 : Fin m) (hne12 : e1 ≠ e2)
    (hinc1 : tail e1 = v0 ∨ head e1 = v0) (hinc2 : tail e2 = v0 ∨ head e2 = v0)
    (honly : ∀ e, (tail e = v0 ∨ head e = v0) → e = e1 ∨ e = e2)
    (ih : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
      ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h)
    (hn : n ≤ 9) : HasZ22Flow tail head := by
  let u1 := if tail e1 = v0 then head e1 else tail e1
  have hu1v0 : u1 ≠ v0 := by
    dsimp only [u1]; split_ifs with h
    · exact fun hc => hnl e1 (h.trans hc.symm)
    · exact h
  have he1_ends : (tail e1 = v0 ∧ head e1 = u1) ∨ (tail e1 = u1 ∧ head e1 = v0) := by
    rcases hinc1 with ht | hh
    · left; exact ⟨ht, by simp [u1, ht]⟩
    · right; have hne : tail e1 ≠ v0 := fun h => hnl e1 (h.trans hh.symm)
      exact ⟨by simp [u1, hne], hh⟩
  let eV := Fintype.equivFin {x : Fin n // x ≠ v0}
  have hcardV : Fintype.card {x : Fin n // x ≠ v0} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  let phi : Fin n → Fin (n - 1) := fun x =>
    if hx : x ≠ v0 then (eV ⟨x, hx⟩).cast hcardV else (eV ⟨u1, hu1v0⟩).cast hcardV
  let eE := Fintype.equivFin {e : Fin m // e ≠ e1}
  have hcardE : Fintype.card {e : Fin m // e ≠ e1} = m - 1 := by
    simp [Fintype.card_subtype_compl]
  let emb : Fin (m - 1) ↪ Fin m :=
    ⟨fun i => (eE.symm (i.cast hcardE.symm)).1, fun i j hij => by
      exact fin_cast_eq (eE.symm.apply_eq_iff_eq.mp (Subtype.ext hij))⟩
  have hemb : ∀ i, emb i = (eE.symm (i.cast hcardE.symm)).1 := fun _ => rfl
  have hphi_u1v0 : phi u1 = phi v0 := by simp [phi, hu1v0]
  have hKeep : ∀ e, phi (tail e) ≠ phi (head e) → e ∈ Set.range emb := by
    intro e hne
    have h1 : e ≠ e1 := by
      intro h; subst h
      rcases he1_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hne (by rw [ht, hh]; exact hphi_u1v0.symm)
      · exact hne (by rw [ht, hh]; exact hphi_u1v0)
    exact ⟨(eE ⟨e, h1⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩
  have hbr' := bridgeless_contract tail head phi emb hKeep hbr
  have hn1 : 1 ≤ n := Fin.pos v0
  have hm1 : 1 ≤ m := Fin.pos e1
  obtain ⟨g', hnz', hbal'⟩ := ih (by omega) (by omega) _ _ hbr'
  let g0 : Fin m → Z22 := fun e => if he : e ≠ e1 then g' ((eE ⟨e, he⟩).cast hcardE) else 0
  let a : Z22 := g' ((eE ⟨e2, Ne.symm hne12⟩).cast hcardE)
  have ha : a ≠ 0 := hnz' _
  let g1 : Fin m → Z22 := fun e => if e = e1 then a else 0
  let s (x : Fin n) : Z22 :=
    (∑ e ∈ univ.filter (fun e => head e = x), g0 e) +
    (∑ e ∈ univ.filter (fun e => tail e = x), g0 e)
  have hfib := sum_z22_fiber tail head phi emb g' g0
    (fun i => by
      have hne : emb i ≠ e1 := (eE.symm (i.cast hcardE.symm)).2
      dsimp only [g0]; rw [dif_pos hne]; congr 1
      have hsub : (⟨emb i, hne⟩ : {e : Fin m // e ≠ e1}) = eE.symm (i.cast hcardE.symm) := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply, fin_cast_symm'])
    (fun e hnot => by
      by_cases he : e = e1
      · simp [g0, he]
      · exfalso; exact hnot ⟨(eE ⟨e, he⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩)
    hbal'
  have hsv0 : s v0 = a := by
    dsimp only [s]
    have hzero : ∀ e, e ≠ e2 → (head e = v0 ∨ tail e = v0) → g0 e = 0 := by
      intro e he2 hinc
      rcases honly e (hinc.symm) with rfl | rfl
      · simp [g0]
      · exact absurd rfl he2
    have hsum_eq : ∀ (q : Fin m → Prop) [DecidablePred q], (∀ e, q e → head e = v0 ∨ tail e = v0) →
        (∑ e ∈ univ.filter q, g0 e) = if q e2 then a else 0 := by
      intro q _ hq
      by_cases hq2 : q e2
      · rw [if_pos hq2, Finset.sum_eq_single e2]
        · dsimp only [g0, a]; rw [dif_pos (Ne.symm hne12)]
        · intro e he hne
          exact hzero e hne (hq e (Finset.mem_filter.mp he).2)
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨mem_univ _, hq2⟩) hnot
      · rw [if_neg hq2]
        apply Finset.sum_eq_zero
        intro e he
        have hne : e ≠ e2 := fun h => hq2 (h ▸ (Finset.mem_filter.mp he).2)
        exact hzero e hne (hq e (Finset.mem_filter.mp he).2)
    rw [hsum_eq (fun e => head e = v0) (fun _ h => Or.inl h),
        hsum_eq (fun e => tail e = v0) (fun _ h => Or.inr h)]
    rcases hinc2 with ht | hh
    · have hh : head e2 ≠ v0 := fun h => hnl e2 (ht.trans h.symm)
      simp [ht, hh]
    · have ht : tail e2 ≠ v0 := fun h => hnl e2 (h.trans hh.symm)
      simp [ht, hh]
  have hsu1 : s u1 = a := by
    have h0 := hfib (phi u1)
    have hflt : univ.filter (fun x : Fin n => phi x = phi u1) = {u1, v0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      dsimp only [phi]
      rw [dif_pos hu1v0]
      by_cases hxv : x = v0
      · simp [hxv]
      · rw [dif_pos hxv]
        simp only [hxv, or_false]
        constructor
        · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
        · intro h; subst h; rfl
    rw [hflt, Finset.sum_pair hu1v0] at h0
    rw [← hsv0]
    exact (z22_add_eq_zero_iff _ _).mp h0
  refine ⟨fun e => g0 e + g1 e, ?_, ?_⟩
  · intro e
    by_cases h1 : e = e1
    · subst h1; simp [g0, g1, ha]
    · dsimp only [g0, g1]
      rw [dif_pos h1, if_neg h1, add_zero]
      exact hnz' _
  · intro x
    rw [z22_vertex_sum_add, z22_single_edge_sum]
    change s x + ((if head e1 = x then a else 0) + (if tail e1 = x then a else 0)) = 0
    by_cases hxu : x = u1
    · subst hxu
      rcases he1_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, Ne.symm hu1v0, hsu1, z22_add_self]
    · by_cases hxv : x = v0
      · subst hxv
        rcases he1_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hu1v0, hsv0, z22_add_self]
      · have h0 := hfib (phi x)
        have hflt : univ.filter (fun y : Fin n => phi y = phi x) = {x} := by
          ext y
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          dsimp only [phi]
          rw [dif_pos hxv]
          by_cases hyv : y = v0
          · rw [dif_neg (not_not.mpr hyv)]
            simp only [hyv, Ne.symm hxv, iff_false]
            intro h
            exact hxu (congrArg Subtype.val (eV.injective (fin_cast_eq h))).symm
          · rw [dif_pos hyv]
            constructor
            · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
            · intro h; subst h; rfl
        rw [hflt, Finset.sum_singleton] at h0
        have hh1 : head e1 ≠ x := by
          rcases he1_ends with ⟨_, hh⟩ | ⟨_, hh⟩ <;> simp [hh, Ne.symm hxu, Ne.symm hxv]
        have ht1 : tail e1 ≠ x := by
          rcases he1_ends with ⟨ht, _⟩ | ⟨ht, _⟩ <;> simp [ht, Ne.symm hxu, Ne.symm hxv]
        simp [show s x = 0 from h0, hh1, ht1]

private lemma z22_of_triangle {n m : ℕ} (tail head : Fin m → Fin n) (hbr : Bridgeless tail head)
    (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (e1 e2 e3 : Fin m)
    (he1 : (tail e1 = u ∧ head e1 = v) ∨ (tail e1 = v ∧ head e1 = u))
    (he2 : (tail e2 = v ∧ head e2 = w) ∨ (tail e2 = w ∧ head e2 = v))
    (he3 : (tail e3 = w ∧ head e3 = u) ∨ (tail e3 = u ∧ head e3 = w))
    (ih : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
      ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h)
    (hn : n ≤ 9) : HasZ22Flow tail head := by
  have hne12 : e1 ≠ e2 := by
    intro h; subst h
    rcases he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he2 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp_all [huv.symm, huw.symm, hvw.symm]
  have hne13 : e1 ≠ e3 := by
    intro h; subst h
    rcases he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he3 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp_all [huw.symm, hvw.symm]
  have hne23 : e2 ≠ e3 := by
    intro h; subst h
    rcases he2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he3 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp_all [hvw.symm]
  let eV := Fintype.equivFin {x : Fin n // x ≠ v ∧ x ≠ w}
  have hcardV : Fintype.card {x : Fin n // x ≠ v ∧ x ≠ w} = n - 2 := by
    have heq : Fintype.card {x : Fin n // x ≠ v ∧ x ≠ w} = (univ \ ({v, w} : Finset (Fin n))).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [not_or]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hvw]
  let phi : Fin n → Fin (n - 2) := fun x =>
    if hx : x ≠ v ∧ x ≠ w then (eV ⟨x, hx⟩).cast hcardV else (eV ⟨u, huv, huw⟩).cast hcardV
  let drop : Finset (Fin m) := {e1, e2, e3}
  have hdrop_card : drop.card = 3 := by
    simp only [drop, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      hne12, hne13, hne23, or_self, not_false_eq_true, Finset.card_singleton]
  let eE := Fintype.equivFin {e : Fin m // e ∉ drop}
  have hcardE : Fintype.card {e : Fin m // e ∉ drop} = m - 3 := by
    have heq : Fintype.card {e : Fin m // e ∉ drop} = (univ \ drop).card := by
      rw [Fintype.card_subtype]; congr 1; ext e; simp
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hdrop_card]
  let emb : Fin (m - 3) ↪ Fin m :=
    ⟨fun i => (eE.symm (i.cast hcardE.symm)).1, fun i j hij => by
      exact fin_cast_eq (eE.symm.apply_eq_iff_eq.mp (Subtype.ext hij))⟩
  have hemb : ∀ i, emb i = (eE.symm (i.cast hcardE.symm)).1 := fun _ => rfl
  have hphi_v : phi v = phi u := by simp [phi, huv, huw]
  have hphi_w : phi w = phi u := by simp [phi, huv, huw]
  have hKeep : ∀ e, phi (tail e) ≠ phi (head e) → e ∈ Set.range emb := by
    intro e hne
    have hnot : e ∉ drop := by
      simp only [drop, mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; rcases he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hphi_v] at hne
      · rintro rfl; rcases he2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hphi_v, hphi_w] at hne
      · rintro rfl; rcases he3 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hphi_w] at hne
    exact ⟨(eE ⟨e, hnot⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩
  have hbr' := bridgeless_contract tail head phi emb hKeep hbr
  have hn2 : 2 ≤ n := by
    have : ({v, w} : Finset (Fin n)).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_card (subset_univ _)
    rw [Finset.card_pair hvw, Finset.card_univ, Fintype.card_fin] at this; exact this
  have hm3 : 3 ≤ m := by
    have : drop.card ≤ (univ : Finset (Fin m)).card := Finset.card_le_card (subset_univ _)
    rw [hdrop_card, Finset.card_univ, Fintype.card_fin] at this; exact this
  obtain ⟨g', hnz', hbal'⟩ := ih (by omega) (by omega) _ _ hbr'
  let g0 : Fin m → Z22 := fun e => if he : e ∉ drop then g' ((eE ⟨e, he⟩).cast hcardE) else 0
  let s (x : Fin n) : Z22 :=
    (∑ e ∈ univ.filter (fun e => head e = x), g0 e) +
    (∑ e ∈ univ.filter (fun e => tail e = x), g0 e)
  have hfib := sum_z22_fiber tail head phi emb g' g0
    (fun i => by
      have hne : emb i ∉ drop := (eE.symm (i.cast hcardE.symm)).2
      dsimp only [g0]; rw [dif_pos hne]; congr 1
      have hsub : (⟨emb i, hne⟩ : {e : Fin m // e ∉ drop}) = eE.symm (i.cast hcardE.symm) := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply, fin_cast_symm'])
    (fun e hnot => by
      by_cases he : e ∉ drop
      · exfalso; exact hnot ⟨(eE ⟨e, he⟩).cast hcardE, by rw [hemb]; rw [fin_cast_symm]; simp⟩
      · simp [g0, he])
    hbal'
  have hsw : s w = s u + s v := by
    have h0 := hfib (phi u)
    have hflt : univ.filter (fun x : Fin n => phi x = phi u) = {u, v, w} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      dsimp only [phi]
      by_cases hx : x ≠ v ∧ x ≠ w
      · rw [dif_pos hx, dif_pos ⟨huv, huw⟩]
        simp only [hx.1, hx.2, or_false]
        constructor
        · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
        · intro h; subst h; rfl
      · rw [dif_neg hx, dif_pos ⟨huv, huw⟩]
        simp only [true_iff]
        by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr (by tauto))
    rw [hflt, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw] at h0
    have h1 : (s u + s v) + s w = 0 := by rw [add_assoc]; exact h0
    exact ((z22_add_eq_zero_iff _ _).mp h1).symm
  obtain ⟨a, b, c, ha, hb, hc, hac, hab, hbc⟩ := z22_split_three (s u) (s v)
  let g1 : Fin m → Z22 := fun e => if e = e1 then a else 0
  let g2 : Fin m → Z22 := fun e => if e = e2 then b else 0
  let g3 : Fin m → Z22 := fun e => if e = e3 then c else 0
  refine ⟨fun e => g0 e + (g1 e + (g2 e + g3 e)), ?_, ?_⟩
  · intro e
    by_cases h1 : e = e1
    · subst h1; simp [g0, g1, g2, g3, drop, hne12, hne13, ha]
    · by_cases h2 : e = e2
      · subst h2; simp [g0, g1, g2, g3, drop, Ne.symm hne12, hne23, hb]
      · by_cases h3 : e = e3
        · subst h3; simp [g0, g1, g2, g3, drop, Ne.symm hne13, Ne.symm hne23, hc]
        · have hnd : e ∉ drop := by simp [drop, h1, h2, h3]
          dsimp only [g0, g1, g2, g3]
          rw [dif_pos hnd, if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero, add_zero]
          exact hnz' _
  · intro x
    rw [z22_vertex_sum_add, z22_vertex_sum_add, z22_vertex_sum_add,
        z22_single_edge_sum, z22_single_edge_sum, z22_single_edge_sum]
    have hcontrib : ∀ (e : Fin m) (p q : Fin n) (hpq : p ≠ q) (val : Z22),
        ((tail e = p ∧ head e = q) ∨ (tail e = q ∧ head e = p)) →
        (if head e = x then val else 0) + (if tail e = x then val else 0) =
        if x = p ∨ x = q then val else 0 := by
      intro e p q hpq val h
      rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        by_cases hxp : x = p <;> by_cases hxq : x = q
      all_goals
        first
        | exact absurd (hxp.symm.trans hxq) hpq
        | (subst hxp; simp [hpq, Ne.symm hpq])
        | (subst hxq; simp [hpq, Ne.symm hpq])
        | (simp [hxp, hxq, Ne.symm hxp, Ne.symm hxq])
    rw [hcontrib e1 u v huv a he1, hcontrib e2 v w hvw b he2, hcontrib e3 w u (Ne.symm huw) c he3]
    change s x + ((if x = u ∨ x = v then a else 0) +
      ((if x = v ∨ x = w then b else 0) + (if x = w ∨ x = u then c else 0))) = 0
    by_cases hxu : x = u
    · subst hxu
      simp only [true_or, or_true, huv, huw, or_self, ↓reduceIte, zero_add]
      rw [hac]; exact z22_add_self _
    · by_cases hxv : x = v
      · subst hxv
        simp only [true_or, or_true, Ne.symm huv, hvw, or_self, ↓reduceIte, add_zero]
        rw [hab]; exact z22_add_self _
      · by_cases hxw : x = w
        · subst hxw
          simp only [true_or, or_true, Ne.symm huw, Ne.symm hvw, or_self, ↓reduceIte, zero_add]
          rw [hbc, ← hsw]; exact z22_add_self _
        · have h0 := hfib (phi x)
          have hflt : univ.filter (fun y : Fin n => phi y = phi x) = {x} := by
            ext y
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            dsimp only [phi]
            by_cases hy : y ≠ v ∧ y ≠ w
            · rw [dif_pos hy, dif_pos ⟨hxv, hxw⟩]
              constructor
              · intro h; exact congrArg Subtype.val (eV.injective (fin_cast_eq h))
              · intro h; subst h; rfl
            · rw [dif_neg hy, dif_pos ⟨hxv, hxw⟩]
              constructor
              · intro h; exact absurd (congrArg Subtype.val (eV.injective (fin_cast_eq h))).symm hxu
              · intro h; subst h; exact absurd ⟨hxv, hxw⟩ hy
          rw [hflt, Finset.sum_singleton] at h0
          simp [show s x = 0 from h0, hxu, hxv, hxw]

/-! ## Section 4: Supereulerian simple graph -> HasZ22Flow -/

private lemma hasZ22Flow_of_supereulerian {n m : ℕ} (tail head : Fin m → Fin n)
    (H : Finset (Fin m)) (hEven : IsEvenSub tail head H)
    (hConn : ∀ u v : Fin n, Relation.ReflTransGen
      (fun x y => ∃ e ∈ H, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u v) :
    HasZ22Flow tail head := by
  have hexPath : ∀ u v : Fin n, ∃ P : Fin m → ZMod 2,
      (∀ e, e ∉ H → P e = 0) ∧
      ∀ x : Fin n,
        (∑ e ∈ univ.filter (fun e => head e = x), P e) +
        (∑ e ∈ univ.filter (fun e => tail e = x), P e) =
        (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    intro u v
    have hr := hConn u v
    induction hr with
    | refl =>
      refine ⟨fun _ => 0, fun _ _ => rfl, fun x => ?_⟩
      simp [zmod2_add_self]
    | @tail b c _ hstep ih =>
      rcases ih with ⟨P, hPsup, hPbal⟩
      rcases hstep with ⟨e0, he0H, hdir⟩
      let Q : Fin m → ZMod 2 := fun e => P e + if e = e0 then 1 else 0
      refine ⟨Q, ?_, ?_⟩
      · intro e henH
        have hne : e ≠ e0 := fun h => henH (h ▸ he0H)
        simp [Q, hPsup e henH, hne]
      · intro x
        have hsum : ∀ (q : Fin m → Prop) [DecidablePred q],
            (∑ e ∈ univ.filter q, Q e) =
            (∑ e ∈ univ.filter q, P e) + (if q e0 then 1 else 0) := by
          intro q _
          simp only [Q, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
        rw [hsum (fun e => head e = x), hsum (fun e => tail e = x)]
        have hre : (∑ e ∈ univ.filter (fun e => head e = x), P e) + (if head e0 = x then 1 else 0) +
            ((∑ e ∈ univ.filter (fun e => tail e = x), P e) + (if tail e0 = x then 1 else 0)) =
            ((∑ e ∈ univ.filter (fun e => head e = x), P e) +
             (∑ e ∈ univ.filter (fun e => tail e = x), P e)) +
            ((if head e0 = x then 1 else 0) + (if tail e0 = x then 1 else 0)) := by ring
        rw [hre, hPbal x]
        have hbc : (if head e0 = x then (1 : ZMod 2) else 0) + (if tail e0 = x then 1 else 0) =
            (if x = b then 1 else 0) + (if x = c then 1 else 0) := by
          rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
            (by_cases h1 : x = b <;> by_cases h2 : x = c <;> simp [h1, h2, Ne.symm, eq_comm] <;> ring)
        rw [hbc]
        have hbb : (if x = b then (1 : ZMod 2) else 0) + (if x = b then 1 else 0) = 0 := zmod2_add_self _
        calc ((if x = u then (1 : ZMod 2) else 0) + (if x = b then 1 else 0)) +
             ((if x = b then 1 else 0) + (if x = c then 1 else 0))
            = (if x = u then 1 else 0) + ((if x = b then 1 else 0) + (if x = b then 1 else 0)) +
              (if x = c then 1 else 0) := by ring
          _ = (if x = u then 1 else 0) + (if x = c then 1 else 0) := by rw [hbb, add_zero]
  choose P hPsup hPbal using fun e0 : Fin m => hexPath (tail e0) (head e0)
  let C (e0 : Fin m) (e : Fin m) : ZMod 2 := P e0 e + if e = e0 then 1 else 0
  have hCbal : ∀ e0 x,
      (∑ e ∈ univ.filter (fun e => head e = x), C e0 e) +
      (∑ e ∈ univ.filter (fun e => tail e = x), C e0 e) = 0 := by
    intro e0 x
    have hsum : ∀ (q : Fin m → Prop) [DecidablePred q],
        (∑ e ∈ univ.filter q, C e0 e) =
        (∑ e ∈ univ.filter q, P e0 e) + (if q e0 then 1 else 0) := by
      intro q _
      simp only [C, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
    rw [hsum (fun e => head e = x), hsum (fun e => tail e = x)]
    have hre : (∑ e ∈ univ.filter (fun e => head e = x), P e0 e) + (if head e0 = x then 1 else 0) +
        ((∑ e ∈ univ.filter (fun e => tail e = x), P e0 e) + (if tail e0 = x then 1 else 0)) =
        ((∑ e ∈ univ.filter (fun e => head e = x), P e0 e) +
         (∑ e ∈ univ.filter (fun e => tail e = x), P e0 e)) +
        ((if head e0 = x then 1 else 0) + (if tail e0 = x then 1 else 0)) := by ring
    rw [hre, hPbal e0 x]
    have heq : (if head e0 = x then (1 : ZMod 2) else 0) + (if tail e0 = x then 1 else 0) =
        (if x = tail e0 then 1 else 0) + (if x = head e0 then 1 else 0) := by
      by_cases h1 : x = tail e0 <;> by_cases h2 : x = head e0 <;> simp [h1, h2, eq_comm] <;> ring
    rw [heq]; exact zmod2_add_self _
  let g1 : Fin m → ZMod 2 := fun e => if e ∈ H then 1 else 0
  let g2 : Fin m → ZMod 2 := fun e => ∑ e0 ∈ univ.filter (fun e0 => e0 ∉ H), C e0 e
  refine ⟨fun e => (g1 e, g2 e), ?_, ?_⟩
  · intro e
    by_cases heH : e ∈ H
    · intro h
      have h1 := congrArg Prod.fst h
      simp [g1, heH] at h1
    · intro h
      have h2 := congrArg Prod.snd h
      simp only [Prod.snd_zero, g2] at h2
      rw [Finset.sum_eq_single e] at h2
      · simp [C, hPsup e e heH] at h2
      · intro e0 _ hne
        simp [C, hPsup e0 e heH, Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨mem_univ e, heH⟩) hnot
  · intro v
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero, g1]
      have hflt : ∀ (q : Fin m → Prop) [DecidablePred q],
          (∑ e ∈ univ.filter q, if e ∈ H then (1 : ZMod 2) else 0) = ((H.filter q).card : ZMod 2) := by
        intro q _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext e; simp [and_comm]
      rw [hflt (fun e => head e = v), hflt (fun e => tail e = v), ← Nat.cast_add, zmod2_natCast_eq_zero_iff]
      exact hEven v
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero, g2]
      rw [Finset.sum_comm, Finset.sum_comm (s := univ.filter (fun e => tail e = v)), ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun e0 _ => hCbal e0 v

/-! ## Section 5: Kernel-verified 314-witness supereulerian checker -/

private def pairIdx (u v : ℕ) : ℕ :=
  if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v

private lemma pairIdx_comm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  unfold pairIdx
  by_cases h : u < v
  · rw [if_pos h, if_neg (by omega)]
  · by_cases h2 : v < u
    · rw [if_neg h, if_pos h2]
    · have : u = v := by omega
      subst this; rfl

private lemma pairIdx_lt_tri {u v r : ℕ} (huv : u < v) (hvr : v < r) :
    pairIdx u v < r * (r - 1) / 2 := by
  simp only [pairIdx, huv, ↓reduceIte]
  have h1 : v * (v - 1) / 2 + v = (v + 1) * v / 2 := by
    have hmul : v * (v - 1) + 2 * v = (v + 1) * v := by
      cases v with
      | zero => omega
      | succ k => simp; ring
    omega
  have h2 : (v + 1) * v ≤ r * (r - 1) := Nat.mul_le_mul hvr (by omega)
  have h3 : (v + 1) * v / 2 ≤ r * (r - 1) / 2 := Nat.div_le_div_right h2
  omega

private lemma pairIdx_inj {u1 v1 u2 v2 : ℕ} (h1 : u1 < v1) (h2 : u2 < v2)
    (heq : pairIdx u1 v1 = pairIdx u2 v2) : u1 = u2 ∧ v1 = v2 := by
  by_cases hv : v1 < v2
  · have hlt : pairIdx u1 v1 < pairIdx u2 v2 := by
      calc pairIdx u1 v1 < v2 * (v2 - 1) / 2 := pairIdx_lt_tri h1 hv
        _ ≤ pairIdx u2 v2 := by simp [pairIdx, h2]
    exact absurd heq (Nat.ne_of_lt hlt)
  · by_cases hv2 : v2 < v1
    · have hlt : pairIdx u2 v2 < pairIdx u1 v1 := by
        calc pairIdx u2 v2 < v1 * (v1 - 1) / 2 := pairIdx_lt_tri h2 hv2
          _ ≤ pairIdx u1 v1 := by simp [pairIdx, h1]
      exact absurd heq.symm (Nat.ne_of_lt hlt)
    · have hveq : v1 = v2 := by omega
      subst hveq
      simp only [pairIdx, h1, h2, ↓reduceIte] at heq
      exact ⟨by omega, rfl⟩

private lemma testBit_one_shiftLeft (j k : ℕ) :
    (1 <<< j).testBit k = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [hkj, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hle : j ≤ k
    · right
      cases hd : k - j with
      | zero => omega
      | succ t => rw [Nat.testBit_succ]; simp
    · left; exact hle

private lemma foldl_or_ite_testBit {α : Type} (L : List α) (p : α → Bool) (g : α → ℕ) (init k : ℕ) :
    (L.foldl (fun acc x => if p x then acc ||| g x else acc) init).testBit k = true ↔
    init.testBit k = true ∨ ∃ x ∈ L, p x = true ∧ (g x).testBit k = true := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte]
      rw [ih, Nat.testBit_lor, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨x, hx, hpx, hgx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, hp, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hpx, hgx⟩
      · rintro (h | ⟨x, rfl | hx, hpx, hgx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hgx)
        · exact Or.inr ⟨x, hx, hpx, hgx⟩
    · have hp' : p a = false := Bool.eq_false_iff.mpr hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (h | ⟨x, hx, hpx, hgx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inr hx, hpx, hgx⟩
      · rintro (h | ⟨x, rfl | hx, hpx, hgx⟩)
        · exact Or.inl h
        · exact absurd hpx hp
        · exact Or.inr ⟨x, hx, hpx, hgx⟩

private def bitSetOf {α : Type} (L : List α) (p : α → Bool) (idx : α → ℕ) : ℕ :=
  L.foldl (fun acc x => if p x then acc ||| (1 <<< idx x) else acc) 0

private lemma bitSetOf_testBit {α : Type} (L : List α) (p : α → Bool) (idx : α → ℕ) (k : ℕ) :
    (bitSetOf L p idx).testBit k = true ↔ ∃ x ∈ L, p x = true ∧ idx x = k := by
  unfold bitSetOf
  rw [foldl_or_ite_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, testBit_one_shiftLeft, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hp, hk⟩; exact ⟨x, hx, hp, hk.symm⟩
  · rintro ⟨x, hx, hp, hk⟩; exact ⟨x, hx, hp, hk.symm⟩

private lemma lt_two_pow_of_testBit_false :
    ∀ (B x : ℕ), (∀ k, B ≤ k → x.testBit k = false) → x < 1 <<< B := by
  intro B
  induction B with
  | zero =>
    intro x h
    have hx0 : x = 0 := Nat.eq_of_testBit_eq fun k => by rw [h k (Nat.zero_le k), Nat.zero_testBit]
    subst hx0; decide
  | succ B ih =>
    intro x h
    have hdiv : x / 2 < 1 <<< B := by
      apply ih
      intro k hk
      rw [Nat.testBit_div_two]
      exact h (k + 1) (by omega)
    have hpow1 : 1 <<< B = 2 ^ B := by simp [Nat.shiftLeft_eq]
    have hpow2 : 1 <<< (B + 1) = 2 ^ (B + 1) := by simp [Nat.shiftLeft_eq]
    rw [hpow1] at hdiv
    rw [hpow2, pow_succ]
    omega

private lemma bitSetOf_lt {α : Type} (L : List α) (p : α → Bool) (idx : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, p x = true → idx x < B) : bitSetOf L p idx < 1 <<< B := by
  apply lt_two_pow_of_testBit_false
  intro k hk
  rw [Bool.eq_false_iff]
  intro hbit
  rw [bitSetOf_testBit] at hbit
  rcases hbit with ⟨x, hx, hpx, hidx⟩
  have := hB x hx hpx
  omega

private def degOf (n w u : ℕ) : ℕ :=
  (List.range n).foldl (fun acc v => if v != u && w.testBit (pairIdx u v) then acc + 1 else acc) 0

private def reachStep (n w vis : ℕ) : ℕ :=
  (List.range n).foldl (fun acc u =>
    if vis.testBit u then
      (List.range n).foldl (fun acc2 v =>
        if v != u && w.testBit (pairIdx u v) then acc2 ||| (1 <<< v) else acc2) acc
    else acc) vis

private def reachN (n w : ℕ) : ℕ :=
  Nat.rec 1 (fun _ acc => reachStep n w acc) n

private def checkWitness (n adj w : ℕ) : Bool :=
  ((w &&& adj) == w) &&
  (List.range n).all (fun u =>
    let d := degOf n w u
    decide (2 ≤ d ∧ d % 2 = 0)) &&
  (reachN n w == (1 <<< n) - 1)

private def isTFR (rlen maskR : ℕ) : Bool :=
  (List.range rlen).all fun i =>
    (List.range rlen).all fun j =>
      if i < j && maskR.testBit (pairIdx i j) then
        (List.range rlen).all fun k =>
          if j < k && maskR.testBit (pairIdx i k) then !maskR.testBit (pairIdx j k) else true
      else true

private def embedR (Delta rlen maskR : ℕ) : ℕ :=
  let base := (List.range Delta).foldl (fun acc a => acc ||| (1 <<< pairIdx 0 (a + 1))) 0
  (List.range rlen).foldl (fun acc j =>
    (List.range j).foldl (fun acc2 i =>
      if maskR.testBit (pairIdx i j) then acc2 ||| (1 <<< pairIdx (Delta + 1 + i) (Delta + 1 + j)) else acc2) acc) base

private def initDegR (rlen maskR : ℕ) : List ℕ :=
  (List.range rlen).map fun i =>
    (List.range rlen).foldl (fun acc j => if j != i && maskR.testBit (pairIdx i j) then acc + 1 else acc) 0

private def popcntR (rlen m : ℕ) : ℕ :=
  (List.range rlen).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

private def isIndInR (rlen maskR m : ℕ) : Bool :=
  (List.range rlen).all fun j =>
    if m.testBit j then
      (List.range j).all fun i => if m.testBit i then !maskR.testBit (pairIdx i j) else true
    else true

private def buildIndR (Delta rlen maskR : ℕ) : List ℕ :=
  (List.range (1 <<< rlen)).filter fun m =>
    let c := popcntR rlen m
    decide (2 ≤ c ∧ c ≤ Delta - 1) && isIndInR rlen maskR m

private def addDegR (degR : List ℕ) (m : ℕ) : List ℕ :=
  (List.range degR.length).zipWith (fun i d => if m.testBit i then d + 1 else d) degR

private def addAdjA (Delta rlen adj aIdx m : ℕ) : ℕ :=
  (List.range rlen).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< pairIdx aIdx (Delta + 1 + i)) else acc) adj

private def btCheck (n Delta rlen : ℕ) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, degR, adj, _, ws =>
      if degR.all (fun d => decide (3 ≤ d ∧ d ≤ Delta)) then
        match ws with
        | [] => none
        | w :: ws' => if checkWitness n adj w then some ws' else none
      else some ws
  | _ + 1, [], _, _, _, ws => some ws
  | rem + 1, m :: rest, degR, adj, aIdx, ws =>
      if degR.any (fun d => decide (d + (rem + 1) < 3 ∨ Delta < d)) then
        some ws
      else
        let nd := addDegR degR m
        let ws1 :=
          if nd.all (fun d => decide (d ≤ Delta)) then
            btCheck n Delta rlen rem (m :: rest) nd (addAdjA Delta rlen adj aIdx m) (aIdx + 1) ws
          else some ws
        match ws1 with
        | none => none
        | some ws' => btCheck n Delta rlen (rem + 1) rest degR adj aIdx ws'
termination_by rem cand => rem + cand.length

private def checkMaskR (n Delta rlen maskR : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  if isTFR rlen maskR then
    btCheck n Delta rlen Delta (buildIndR Delta rlen maskR) (initDegR rlen maskR) (embedR Delta rlen maskR) 1 ws
  else some ws

private def checkAllMasks (n Delta rlen : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  (List.range (1 <<< (rlen * (rlen - 1) / 2))).foldlM (fun cur maskR => checkMaskR n Delta rlen maskR cur) ws

private def wits6_3 : List ℕ := [
  12681
]
private def wits7_4 : List ℕ := [
  221259
]
private def wits8_3 : List ℕ := [
  42735625, 26493059, 26742921, 25970691, 76808585, 76808585, 84545673, 85066121, 151529731, 143663497,
  143663497, 151146633, 51519619, 151146633, 84545673, 201466249
]
private def wits8_4 : List ℕ := [
  25958465, 25958465, 42346561, 50731073, 42346561, 50731073, 50540609, 50731073, 25958465, 50731073,
  50540609
]
private def wits8_5 : List ℕ := [
  14484554
]
private def wits9_4 : List ℕ := [
  3242793025, 5420353539, 3272738881, 5395187777, 3272675393, 5420163075, 6468735041, 5395187777, 6468735041, 5395187777,
  5453383683, 3305769025, 5452990529, 5469708291, 6543314953, 6543314953, 5452990529, 3305769025, 5452990529, 3322482697,
  3322220609, 3322220609, 3322482697, 5452927041, 5420353539, 3272738881, 3272738881, 5395187777, 6468798529, 5519845441,
  6593583169, 6593583169, 5536753667, 6610360329, 6610360329, 5519781953, 6593583169, 6593583169, 3389265985, 3389265985,
  3389147145, 3389147145, 5519845441, 3389147145, 5519845441, 5420163075, 5394997313, 6468735041, 3389265985, 3389265985,
  5536753667, 6610360329, 6593583169, 5536753667, 6610360329, 6543314953, 6610360329, 6593583169, 10780149763, 10763241537,
  10779756609, 10779756609, 10779756609, 10779756609, 10779756609, 10763241537, 10779756609, 6485706755, 6485706755, 6485575689,
  6485575689, 6468798529, 6468798529, 3272738881, 3272738881, 5395187777, 6468798529, 6526994435, 6526994435, 6518343745,
  6518343745, 6518605833, 6518343745, 3305769025, 5452990529, 3297511489, 6518343745, 6514933835, 3323002955, 3323002955,
  3294101579, 6593583169, 6585325633, 6585325633, 6585325633, 6585325633, 10775562306, 3272738881, 6610360329, 6593583169,
  5469767689, 6526535746, 21500143681, 19377821761, 19377821761, 19369373761, 19369373761, 19369437249, 19369437249, 19377821761,
  19377821761, 19369437249, 19369437249, 19369445385, 21500143681, 6485516291, 6485516291, 3272675393, 3272675393, 5394997313,
  6468735041, 19377821761, 19369437249, 6518153281, 6518153281, 6518153281, 19365179458, 3272675393, 6593583169, 6593583169,
  6585135169, 6585135169, 6585143305, 6585135169, 3372306497, 5519781953, 3363921985, 6585135169, 6581915723, 3390048331,
  3390048331, 3360702539, 6610360329, 6593583169, 5536559113, 6593517634, 21500270657, 21500270657, 21517051907, 21525305353,
  19377821761, 21517051907, 21525305353, 12935434249, 21525305353, 19377821761, 21525305353, 19377821761, 12927240201, 6526535746,
  21525305353, 6593583169, 21516857353, 6593517634, 6593583169, 38663497793, 36516403265, 36516403265, 36515831873, 36515831873,
  36516276289, 36516276289, 36516403265, 36516403265, 36516403265, 36516276289, 36515831873, 36516276289, 36516276289, 36516284425,
  38663497793, 6518153281, 6518153281, 3293319233, 3293319233, 5440413761, 6514151489, 6518153281, 6518153281, 36512018498,
  3293319233, 6585587721, 6585587721, 6585325633, 6585325633, 6585325633, 6585325633, 3359920193, 5507395649, 3359793217,
  6581006401, 6585587721, 6585325633, 5507657737, 6581131330, 6643847243, 3423078475, 3423078475, 3422634059, 38663886857,
  38663886857, 38663497793, 38671882305, 38663497793, 38671882305, 36516403265, 38671691841, 38671882305, 36516403265, 38663886857,
  36516403265, 12910725129, 6456346690, 38672144393, 12910661641, 6585325633, 6585325633, 6585325633, 21500270657, 21500270657,
  38663497793, 38671882305, 38663497793, 38671882305, 38671691841, 36515831873, 38671882305, 36515831873, 21500270657, 21500151817,
  6456221761, 36515831873, 38671882305, 21500151817, 6518153281, 6518153281, 6518153281, 25820205131, 25795496011, 25795496011,
  25795051595
]
private def wits9_5 : List ℕ := [
  6513951818, 6456149066, 6513951818, 6456149066, 6456149066, 6456149066, 6456149066, 6456149066, 3322086473, 3260089418,
  3260089418, 3260089418, 3243770947, 3243770947, 3235382345, 3235382345, 3235382345, 1662059594, 1662059594, 1662059594,
  1637352521, 1637352521, 1637352521, 1633158218, 1625162826, 1625097289, 1711604810, 1862337610, 12897813578, 6513951818,
  12897813578, 6456149066
]
private def wits9_6 : List ℕ := [
  1862304843
]

private theorem ok_6_3 : checkAllMasks 6 3 2 wits6_3 = some [] := by decide +kernel
private theorem ok_7_3 : checkAllMasks 7 3 3 [] = some [] := by decide +kernel
private theorem ok_7_4 : checkAllMasks 7 4 2 wits7_4 = some [] := by decide +kernel
private theorem ok_8_3 : checkAllMasks 8 3 4 wits8_3 = some [] := by decide +kernel
private theorem ok_8_4 : checkAllMasks 8 4 3 wits8_4 = some [] := by decide +kernel
private theorem ok_8_5 : checkAllMasks 8 5 2 wits8_5 = some [] := by decide +kernel
private theorem ok_9_4 : checkAllMasks 9 4 4 wits9_4 = some [] := by decide +kernel
private theorem ok_9_5 : checkAllMasks 9 5 3 wits9_5 = some [] := by decide +kernel
private theorem ok_9_6 : checkAllMasks 9 6 2 wits9_6 = some [] := by decide +kernel

/-! ### Soundness of `btCheck`, `checkAllMasks`, `embedR`, `addAdjA`, `checkWitness` -/

private def SortedSublist : List ℕ → List ℕ → Prop
  | [], _ => True
  | _, [] => False
  | c :: cs, m :: rest =>
      (c = m ∧ SortedSublist cs (m :: rest)) ∨ SortedSublist (c :: cs) rest

private lemma sortedSublist_of_sorted_mem {L cand : List ℕ}
    (hL : L.Pairwise (· ≤ ·)) (hC : cand.Pairwise (· < ·))
    (hmem : ∀ x ∈ L, x ∈ cand) : SortedSublist L cand := by
  induction L generalizing cand with
  | nil => simp [SortedSublist]
  | cons c cs ih =>
    induction cand with
    | nil => exact absurd (hmem c (by simp)) (by simp)
    | cons m rest ihC =>
      have hc_mem : c ∈ m :: rest := hmem c (by simp)
      simp only [List.mem_cons] at hc_mem
      simp only [SortedSublist]
      rcases hc_mem with rfl | hcrest
      · left
        refine ⟨rfl, ih (List.pairwise_cons.mp hL).2 hC ?_⟩
        intro x hx; exact hmem x (by simp [hx])
      · right
        apply ihC (List.pairwise_cons.mp hC).2
        intro x hx
        have hxm : x ∈ m :: rest := hmem x hx
        simp only [List.mem_cons] at hxm
        rcases hxm with rfl | hxrest
        · exfalso
          have hcm : x < c := (List.pairwise_cons.mp hC).1 c hcrest
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxcs
          · omega
          · have hcx : c ≤ x := (List.pairwise_cons.mp hL).1 x hxcs
            omega
        · exact hxrest

private def applyChosenDeg (degR : List ℕ) : List ℕ → List ℕ
  | [] => degR
  | c :: cs => applyChosenDeg (addDegR degR c) cs

private def applyChosenAdj (Delta rlen : ℕ) (adj aIdx : ℕ) : List ℕ → ℕ
  | [] => adj
  | c :: cs => applyChosenAdj Delta rlen (addAdjA Delta rlen adj aIdx c) (aIdx + 1) cs

private lemma addDegR_length (degR : List ℕ) (m : ℕ) : (addDegR degR m).length = degR.length := by
  simp [addDegR]

private lemma addDegR_getElem (degR : List ℕ) (m i : ℕ) (hi : i < degR.length) :
    (addDegR degR m)[i]'(by rw [addDegR_length]; exact hi) =
    degR[i] + (if m.testBit i then 1 else 0) := by
  simp only [addDegR, List.getElem_zipWith, List.getElem_range]
  split_ifs <;> omega

private lemma applyChosenDeg_length (degR cs : List ℕ) :
    (applyChosenDeg degR cs).length = degR.length := by
  induction cs generalizing degR with
  | nil => rfl
  | cons c cs ih => rw [applyChosenDeg, ih, addDegR_length]

private lemma applyChosenDeg_getElem (degR cs : List ℕ) (i : ℕ) (hi : i < degR.length) :
    (applyChosenDeg degR cs)[i]'(by rw [applyChosenDeg_length]; exact hi) =
    degR[i] + (cs.filter (fun m => m.testBit i)).length := by
  induction cs generalizing degR with
  | nil => simp [applyChosenDeg]
  | cons c cs ih =>
    have hi' : i < (addDegR degR c).length := by rw [addDegR_length]; exact hi
    simp only [applyChosenDeg, List.filter_cons]
    rw [ih (addDegR degR c) hi', addDegR_getElem degR c i hi]
    cases hc : c.testBit i <;> simp <;> omega

private lemma applyChosenDeg_bounds (degR cs : List ℕ) (i : ℕ) (hi : i < degR.length) :
    degR[i] ≤ (applyChosenDeg degR cs)[i]'(by rw [applyChosenDeg_length]; exact hi) ∧
    (applyChosenDeg degR cs)[i]'(by rw [applyChosenDeg_length]; exact hi) ≤ degR[i] + cs.length := by
  rw [applyChosenDeg_getElem degR cs i hi]
  have hle : (cs.filter (fun m => m.testBit i)).length ≤ cs.length := List.length_filter_le ..
  omega

private lemma btCheck_sound (n Delta rlen : ℕ) :
    ∀ (rem : ℕ) (cand degR : List ℕ) (adj aIdx : ℕ) (ws ws' : List ℕ),
      btCheck n Delta rlen rem cand degR adj aIdx ws = some ws' →
      ∀ (chosen : List ℕ), chosen.length = rem → SortedSublist chosen cand →
        (applyChosenDeg degR chosen).all (fun d => decide (3 ≤ d ∧ d ≤ Delta)) = true →
        ∃ w : ℕ, checkWitness n (applyChosenAdj Delta rlen adj aIdx chosen) w = true := by
  intro rem cand
  induction hk : rem + cand.length using Nat.strong_induction_on generalizing rem cand with
  | h k ih =>
    intro degR adj aIdx ws ws' hok chosen hlen hsub hfinal
    match rem, cand, chosen with
    | 0, _, [] =>
      simp only [applyChosenDeg, applyChosenAdj] at hfinal ⊢
      unfold btCheck at hok
      simp only [hfinal, ↓reduceIte] at hok
      cases ws with
      | nil => simp at hok
      | cons w rest =>
        simp only at hok
        by_cases hw : checkWitness n adj w = true
        · exact ⟨w, hw⟩
        · have hwf : checkWitness n adj w = false := Bool.eq_false_iff.mpr hw
          rw [hwf] at hok; simp at hok
    | 0, _, _ :: _ => simp at hlen
    | _ + 1, _, [] => simp at hlen
    | _ + 1, [], _ :: _ => simp only [SortedSublist] at hsub
    | r + 1, m :: rest, c :: cs =>
      have hno_prune : degR.any (fun d => decide (d + (r + 1) < 3 ∨ Delta < d)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨d, hdmem, hdcond⟩ := hany
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
        have hb := applyChosenDeg_bounds degR (c :: cs) i hi
        rw [List.all_eq_true] at hfinal
        have hfi := hfinal _ (List.getElem_mem (by rw [applyChosenDeg_length]; exact hi))
        simp only [decide_eq_true_eq] at hdcond hfi
        simp only [List.length_cons] at hlen hb
        omega
      simp only [btCheck, hno_prune, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [SortedSublist] at hsub
      rcases hsub with ⟨hcm, hsub1⟩ | hsub2
      · subst hcm
        simp only [applyChosenDeg] at hfinal
        have hnd_ok : (addDegR degR c).all (fun d => decide (d ≤ Delta)) = true := by
          rw [List.all_eq_true]
          intro d hdmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
          have hb := applyChosenDeg_bounds (addDegR degR c) cs i hi
          rw [List.all_eq_true] at hfinal
          have hfi := hfinal _ (List.getElem_mem (by rw [applyChosenDeg_length]; exact hi))
          simp only [decide_eq_true_eq] at hfi ⊢
          omega
        simp only [hnd_ok, ↓reduceIte] at hok
        cases h1 : btCheck n Delta rlen r (c :: rest) (addDegR degR c) (addAdjA Delta rlen adj aIdx c) (aIdx + 1) ws with
        | none => rw [h1] at hok; simp at hok
        | some ws1 =>
          exact ih (r + (c :: rest).length) (by simp at hk ⊢; omega) r (c :: rest) rfl
            (addDegR degR c) (addAdjA Delta rlen adj aIdx c) (aIdx + 1) ws ws1 h1 cs (by simpa using hlen) hsub1 hfinal
      · split at hok
        · simp at hok
        · rename_i ws1 hws1
          exact ih ((r + 1) + rest.length) (by simp at hk ⊢; omega) (r + 1) rest rfl
            degR adj aIdx ws1 ws' hok (c :: cs) hlen hsub2 hfinal

private lemma foldlM_some_mem {α σ : Type} (f : σ → α → Option σ) :
    ∀ (L : List α) (s s' : σ), L.foldlM f s = some s' →
      ∀ x ∈ L, ∃ s1 s2, f s1 x = some s2 := by
  intro L
  induction L with
  | nil => intro _ _ _ x hx; simp at hx
  | cons a L ih =>
    intro s s' h x hx
    simp only [List.foldlM_cons] at h
    cases ha : f s a with
    | none => rw [ha] at h; simp at h
    | some s1 =>
      rw [ha] at h
      dsimp only [Bind.bind, Option.bind] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxL
      · exact ⟨s, s1, ha⟩
      · exact ih s1 s' h x hxL

private lemma checkAllMasks_sound {n Delta rlen : ℕ} {ws : List ℕ}
    (hok : checkAllMasks n Delta rlen ws = some [])
    (maskR : ℕ) (hmask : maskR < 1 <<< (rlen * (rlen - 1) / 2))
    (htf : isTFR rlen maskR = true)
    (chosen : List ℕ) (hlen : chosen.length = Delta)
    (hsub : SortedSublist chosen (buildIndR Delta rlen maskR))
    (hfinal : (applyChosenDeg (initDegR rlen maskR) chosen).all (fun d => decide (3 ≤ d ∧ d ≤ Delta)) = true) :
    ∃ w : ℕ, checkWitness n (applyChosenAdj Delta rlen (embedR Delta rlen maskR) 1 chosen) w = true := by
  obtain ⟨s1, s2, hs⟩ := foldlM_some_mem (fun cur m => checkMaskR n Delta rlen m cur)
    (List.range (1 <<< (rlen * (rlen - 1) / 2))) ws [] hok maskR (List.mem_range.mpr hmask)
  simp only [checkMaskR, htf, ↓reduceIte] at hs
  exact btCheck_sound n Delta rlen Delta (buildIndR Delta rlen maskR) (initDegR rlen maskR)
    (embedR Delta rlen maskR) 1 s1 s2 hs chosen hlen hsub hfinal

private lemma foldl_add_count {α : Type} (L : List α) (p : α → Bool) (init : ℕ) :
    L.foldl (fun acc x => if p x then acc + 1 else acc) init = init + (L.filter p).length := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a <;> (simp [ih]; try omega)

private lemma degOf_eq_card (n w : ℕ) (u : Fin n) :
    degOf n w u.val = (univ.filter (fun v : Fin n => v ≠ u ∧ w.testBit (pairIdx u.val v.val) = true)).card := by
  unfold degOf
  rw [foldl_add_count, zero_add]
  have h1 : (univ.filter (fun v : Fin n => v ≠ u ∧ w.testBit (pairIdx u.val v.val) = true)).card =
      ((List.finRange n).filter (fun v : Fin n => v != u && w.testBit (pairIdx u.val v.val))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext v; simp [Fin.ext_iff]
  rw [h1]
  have hmap : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr
  intro v _; apply Bool.eq_iff_iff.mpr; simp [Function.comp, bne_iff_ne, Fin.ext_iff]

private lemma reachStep_sound {n w vis : ℕ} (h0 : 0 < n)
    (hvis : ∀ u : Fin n, vis.testBit u.val = true →
      Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ u)
    (v : Fin n) (hv : (reachStep n w vis).testBit v.val = true) :
    Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ v := by
  unfold reachStep at hv
  have houter : ∀ (L : List ℕ) (init : ℕ),
      (∀ u : Fin n, init.testBit u.val = true →
        Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ u) →
      (∀ u ∈ L, u < n) →
      (L.foldl (fun acc u =>
        if vis.testBit u then
          (List.range n).foldl (fun acc2 y =>
            if y != u && w.testBit (pairIdx u y) then acc2 ||| (1 <<< y) else acc2) acc
        else acc) init).testBit v.val = true →
      Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ v := by
    intro L
    induction L with
    | nil => intro init hinit _ h; exact hinit v h
    | cons u L ih =>
      intro init hinit hL h
      simp only [List.foldl_cons] at h
      apply ih _ _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h
      intro y hy
      by_cases hvisu : vis.testBit u = true
      · simp only [hvisu, ↓reduceIte] at hy
        rw [foldl_or_ite_testBit] at hy
        rcases hy with hy0 | ⟨z, hz, hpz, hbit⟩
        · exact hinit y hy0
        · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hbit
          subst hbit
          have hun : u < n := hL u (List.mem_cons_self ..)
          have hreach_u := hvis ⟨u, hun⟩ hvisu
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpz
          exact hreach_u.tail ⟨fun heq => hpz.1 (congrArg Fin.val heq).symm, hpz.2⟩
      · have hf : vis.testBit u = false := Bool.eq_false_iff.mpr hvisu
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hy
        exact hinit y hy
  exact houter (List.range n) vis hvis (fun u hu => List.mem_range.mp hu) hv

private lemma reachN_sound {n w : ℕ} (h0 : 0 < n) (hfull : reachN n w = (1 <<< n) - 1) :
    ∀ v : Fin n,
      Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ v := by
  have hstep : ∀ k (v : Fin n),
      (Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => reachStep n w acc) k).testBit v.val = true →
      Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ w.testBit (pairIdx x.val y.val) = true) ⟨0, h0⟩ v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v.val = 0 := by
        cases hvv : v.val with
        | zero => rfl
        | succ m =>
          change (1 : ℕ).testBit v.val = true at hv
          rw [hvv] at hv
          have hdiv : (1 : ℕ).testBit (m + 1) = (1 / 2).testBit m := (Nat.testBit_div_two 1 m).symm
          simp at hdiv
          rw [hdiv] at hv
          exact Bool.noConfusion hv
      have : v = ⟨0, h0⟩ := Fin.ext hv0
      subst this; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro v hv
      exact reachStep_sound h0 ih v hv
  intro v
  apply hstep n v
  change (reachN n w).testBit v.val = true
  rw [hfull]
  have hpow : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true v.isLt

private lemma embedR_testBit (Delta rlen maskR k : ℕ) :
    (embedR Delta rlen maskR).testBit k = true ↔
    (∃ a < Delta, k = pairIdx 0 (a + 1)) ∨
    (∃ j < rlen, ∃ i < j, maskR.testBit (pairIdx i j) = true ∧ k = pairIdx (Delta + 1 + i) (Delta + 1 + j)) := by
  unfold embedR
  have hbase : ((List.range Delta).foldl (fun acc a => acc ||| (1 <<< pairIdx 0 (a + 1))) 0).testBit k = true ↔
      ∃ a < Delta, k = pairIdx 0 (a + 1) := by
    have h1 := foldl_or_ite_testBit (List.range Delta) (fun _ => true) (fun a => 1 <<< pairIdx 0 (a + 1)) 0 k
    simp only [↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, true_and,
      testBit_one_shiftLeft, decide_eq_true_eq] at h1
    exact h1
  have hloop : ∀ (L : List ℕ) (init : ℕ),
      (L.foldl (fun acc j =>
        (List.range j).foldl (fun acc2 i =>
          if maskR.testBit (pairIdx i j) then acc2 ||| (1 <<< pairIdx (Delta + 1 + i) (Delta + 1 + j)) else acc2) acc) init).testBit k = true ↔
      init.testBit k = true ∨
      ∃ j ∈ L, ∃ i < j, maskR.testBit (pairIdx i j) = true ∧ k = pairIdx (Delta + 1 + i) (Delta + 1 + j) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons j L ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih, foldl_or_ite_testBit]
      simp only [List.mem_range, testBit_one_shiftLeft, decide_eq_true_eq]
      constructor
      · rintro ((h0 | ⟨i, hij, hm, hk⟩) | ⟨j', hj', i, hij, hm, hk⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨j, Or.inl rfl, i, hij, hm, hk⟩
        · exact Or.inr ⟨j', Or.inr hj', i, hij, hm, hk⟩
      · rintro (h0 | ⟨j', rfl | hj', i, hij, hm, hk⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨i, hij, hm, hk⟩)
        · exact Or.inr ⟨j', hj', i, hij, hm, hk⟩
  rw [hloop, hbase]
  simp only [List.mem_range]

private lemma applyChosenAdj_testBit (Delta rlen : ℕ) :
    ∀ (chosen : List ℕ) (adj aIdx k : ℕ),
      (applyChosenAdj Delta rlen adj aIdx chosen).testBit k = true ↔
      adj.testBit k = true ∨
      ∃ t : ℕ, ∃ ht : t < chosen.length, ∃ i < rlen,
        chosen[t].testBit i = true ∧ k = pairIdx (aIdx + t) (Delta + 1 + i) := by
  intro chosen
  induction chosen with
  | nil => intro adj aIdx k; simp [applyChosenAdj]
  | cons c cs ih =>
    intro adj aIdx k
    simp only [applyChosenAdj]
    rw [ih, addAdjA, foldl_or_ite_testBit]
    simp only [List.mem_range, testBit_one_shiftLeft, decide_eq_true_eq]
    constructor
    · rintro ((h0 | ⟨i, hi, hc, hk⟩) | ⟨t, ht, i, hi, hct, hk⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨0, by simp, i, hi, by simpa using hc, by simpa using hk⟩
      · exact Or.inr ⟨t + 1, by simp; omega, i, hi, by simpa using hct, by rw [hk]; congr 1; omega⟩
    · rintro (h0 | ⟨t, ht, i, hi, hct, hk⟩)
      · exact Or.inl (Or.inl h0)
      · cases t with
        | zero => exact Or.inl (Or.inr ⟨i, hi, by simpa using hct, by simpa using hk⟩)
        | succ t' =>
          exact Or.inr ⟨t', by simp at ht; omega, i, hi, by simpa using hct, by rw [hk]; congr 1; omega⟩

/-! ## Section 6: Normalization and final assembly for simple TF `n <= 9`, `delta >= 3` -/

private def adjOf {n m : ℕ} (tail head : Fin m → Fin n) (u v : Fin n) : Bool :=
  decide (∃ e : Fin m, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))

private lemma adjOf_comm {n m : ℕ} (tail head : Fin m → Fin n) (u v : Fin n) :
    adjOf tail head u v = adjOf tail head v u := by
  simp only [adjOf, or_comm]

private lemma adjOf_irrefl {n m : ℕ} (tail head : Fin m → Fin n)
    (hnl : ∀ e, tail e ≠ head e) (u : Fin n) : adjOf tail head u u = false := by
  simp only [adjOf, decide_eq_false_iff_not, not_exists]
  intro e h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hnl e (a.trans b.symm)

private lemma handshaking_even {n m : ℕ} (tail head : Fin m → Fin n)
    (hnl : ∀ e, tail e ≠ head e)
    (hnp : ∀ e1 e2, ((tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2)) → e1 = e2) :
    Even (∑ v : Fin n, (univ.filter (fun u => adjOf tail head v u = true)).card) := by
  have hdeg_eq : ∀ v : Fin n,
      (univ.filter (fun u => adjOf tail head v u = true)).card =
      (univ.filter (fun e => head e = v)).card + (univ.filter (fun e => tail e = v)).card := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · symm
      refine Finset.card_bij (fun e _ => if tail e = v then head e else tail e) ?_ ?_ ?_
      · intro e he
        simp only [mem_union, mem_filter, mem_univ, true_and] at he ⊢
        simp only [adjOf, decide_eq_true_eq]
        rcases he with hh | ht
        · have hne : tail e ≠ v := fun h => hnl e (h.trans hh.symm)
          simp only [hne, ↓reduceIte]
          exact ⟨e, Or.inr ⟨rfl, hh⟩⟩
        · simp only [ht, ↓reduceIte]
          exact ⟨e, Or.inl ⟨ht, rfl⟩⟩
      · intro e1 he1 e2 he2 heq
        simp only [mem_union, mem_filter, mem_univ, true_and] at he1 he2
        apply hnp e1 e2
        rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
        · have hn1 : tail e1 ≠ v := fun h => hnl e1 (h.trans h1.symm)
          have hn2 : tail e2 ≠ v := fun h => hnl e2 (h.trans h2.symm)
          simp only [hn1, hn2, ↓reduceIte] at heq
          exact Or.inl ⟨heq, h1.trans h2.symm⟩
        · have hn1 : tail e1 ≠ v := fun h => hnl e1 (h.trans h1.symm)
          simp only [hn1, h2, ↓reduceIte] at heq
          exact Or.inr ⟨heq, h1.trans h2.symm⟩
        · have hn2 : tail e2 ≠ v := fun h => hnl e2 (h.trans h2.symm)
          simp only [h1, hn2, ↓reduceIte] at heq
          exact Or.inr ⟨h1.trans h2.symm, heq⟩
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Or.inl ⟨h1.trans h2.symm, heq⟩
      · intro u hu
        simp only [mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq] at hu
        rcases hu with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · exact ⟨e, by simp [ht], by rw [if_pos ht, hh]⟩
        · have hne : tail e ≠ v := fun h => hnl e (h.trans hh.symm)
          exact ⟨e, by simp [hh], by rw [if_neg hne, ht]⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      exact hnl e ((Finset.mem_filter.mp h2).2.trans (Finset.mem_filter.mp h1).2.symm)
  simp_rw [hdeg_eq, Finset.sum_add_distrib]
  have hsum_card : ∀ (p : Fin m → Fin n),
      (∑ v : Fin n, (univ.filter (fun e => p e = v)).card) = m := by
    intro p
    rw [← Finset.card_biUnion]
    · have : (univ.biUnion (fun v : Fin n => univ.filter (fun e => p e = v))) = univ := by
        ext e; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_card head, hsum_card tail]
  exact ⟨m, rfl⟩

private lemma checkAllMasks_dispatch (n Delta rlen maskR : ℕ) (chosen : List ℕ)
    (hn6 : 6 ≤ n) (hn9 : n ≤ 9) (hD3 : 3 ≤ Delta) (hr2 : 2 ≤ rlen)
    (hsum : rlen = n - 1 - Delta) (hnot93 : ¬ (n = 9 ∧ Delta = 3))
    (hmask : maskR < 1 <<< (rlen * (rlen - 1) / 2))
    (htf : isTFR rlen maskR = true) (hlen : chosen.length = Delta)
    (hsub : SortedSublist chosen (buildIndR Delta rlen maskR))
    (hfinal : (applyChosenDeg (initDegR rlen maskR) chosen).all (fun d => decide (3 ≤ d ∧ d ≤ Delta)) = true) :
    ∃ w : ℕ, checkWitness n (applyChosenAdj Delta rlen (embedR Delta rlen maskR) 1 chosen) w = true := by
  have hD6 : Delta ≤ 6 := by omega
  interval_cases n <;> interval_cases Delta
  all_goals try omega
  · subst hsum; exact checkAllMasks_sound ok_6_3 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_7_3 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_7_4 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_8_3 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_8_4 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_8_5 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_9_4 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_9_5 maskR hmask htf chosen hlen hsub hfinal
  · subst hsum; exact checkAllMasks_sound ok_9_6 maskR hmask htf chosen hlen hsub hfinal

private lemma hasZ22Flow_of_simple_tf_deg3 {n m : ℕ} (tail head : Fin m → Fin n)
    (hn9 : n ≤ 9) (hn1 : 1 ≤ n)
    (hnl : ∀ e, tail e ≠ head e)
    (hnp : ∀ e1 e2, ((tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2)) → e1 = e2)
    (htf : ∀ u v w : Fin n, adjOf tail head u v = true → adjOf tail head v w = true → adjOf tail head u w = false)
    (hdeg3 : ∀ v : Fin n, 3 ≤ (univ.filter (fun u => adjOf tail head v u = true)).card) :
    HasZ22Flow tail head := by
  let deg (v : Fin n) : ℕ := (univ.filter (fun u => adjOf tail head v u = true)).card
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, mem_univ _⟩
  obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image univ deg hne
  let Delta := deg v0
  have hDelta3 : 3 ≤ Delta := hdeg3 v0
  let A : Finset (Fin n) := univ.filter (fun u => adjOf tail head v0 u = true)
  have hAcard : A.card = Delta := rfl
  have hv0nA : v0 ∉ A := by simp [A, adjOf_irrefl tail head hnl]
  let R : Finset (Fin n) := (univ.erase v0) \ A
  have hAsub : A ⊆ univ.erase v0 := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hv0nA (h ▸ hu), mem_univ _⟩
  have hRcard : R.card = n - 1 - Delta := by
    rw [Finset.card_sdiff_of_subset hAsub, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin, hAcard]
  have hAind : ∀ a ∈ A, ∀ b ∈ A, adjOf tail head a b = false := by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    rw [adjOf_comm] at h1
    exact htf a v0 b h1 h2
  have hA_Rdeg : ∀ a ∈ A,
      (R.filter (fun r => adjOf tail head a r = true)).card = deg a - 1 := by
    intro a ha
    have hv0a : adjOf tail head a v0 = true := by rw [adjOf_comm]; exact (Finset.mem_filter.mp ha).2
    have hflt : univ.filter (fun u => adjOf tail head a u = true) =
        insert v0 (R.filter (fun r => adjOf tail head a r = true)) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, and_true, mem_insert, R, mem_sdiff, mem_erase]
      constructor
      · intro hau
        by_cases huv0 : u = v0
        · exact Or.inl huv0
        · refine Or.inr ⟨⟨huv0, ?_⟩, hau⟩
          intro huA
          exact absurd hau (by rw [hAind a ha u huA]; decide)
      · rintro (rfl | ⟨_, hau⟩)
        · exact hv0a
        · exact hau
    have hv0nR : v0 ∉ R.filter (fun r => adjOf tail head a r = true) := by simp [R]
    have hcard : deg a = (R.filter (fun r => adjOf tail head a r = true)).card + 1 := by
      change (univ.filter (fun u => adjOf tail head a u = true)).card = _
      rw [hflt, Finset.card_insert_of_notMem hv0nR]
    omega
  have hRge2 : 2 ≤ R.card := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have h1 := hA_Rdeg a0 ha0
    have h2 : (R.filter (fun r => adjOf tail head a0 r = true)).card ≤ R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : 3 ≤ deg a0 := hdeg3 a0
    omega
  have hDelta_le : Delta ≤ n - 1 := by
    have := Finset.card_le_card hAsub
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, hAcard] at this
    exact this
  have hn6 : 6 ≤ n := by omega
  let rlen := n - 1 - Delta
  have hrlen2 : 2 ≤ rlen := by omega
  have hnot93 : ¬ (n = 9 ∧ Delta = 3) := by
    rintro ⟨hn9', hD3⟩
    have hsum : (∑ v : Fin n, deg v) = 27 := by
      have hall : ∀ v : Fin n, deg v = 3 := by
        intro v
        have hlo : 3 ≤ deg v := hdeg3 v
        have hhi : deg v ≤ Delta := hv0max v (mem_univ v)
        omega
      simp [hall, hn9']
    have hev := handshaking_even tail head hnl hnp
    rw [hsum] at hev
    rcases hev with ⟨t, ht⟩
    omega
  have hRcard' : Fintype.card R = rlen := by rw [Fintype.card_coe, hRcard]
  have hAcard' : Fintype.card A = Delta := by rw [Fintype.card_coe, hAcard]
  let eR : Fin rlen ≃ R := (finCongr hRcard'.symm).trans (Fintype.equivFin R).symm
  let eA0 : Fin Delta ≃ A := (finCongr hAcard'.symm).trans (Fintype.equivFin A).symm
  let maskOf (a : A) : ℕ :=
    bitSetOf (List.finRange rlen) (fun i => adjOf tail head a.1 (eR i).1) Fin.val
  let σ : Equiv.Perm (Fin Delta) := Tuple.sort (fun i : Fin Delta => maskOf (eA0 i))
  let eA : Fin Delta ≃ A := σ.trans eA0
  have hA_mono : Monotone (fun i : Fin Delta => maskOf (eA i)) :=
    Tuple.monotone_sort (fun i : Fin Delta => maskOf (eA0 i))
  let toV (k : Fin n) : Fin n :=
    if hk0 : k.val = 0 then v0
    else if hkA : k.val ≤ Delta then (eA ⟨k.val - 1, by omega⟩).1
    else (eR ⟨k.val - 1 - Delta, by omega⟩).1
  have htoV_inj : Function.Injective toV := by
    intro i j hij
    dsimp only [toV] at hij
    split_ifs at hij with hi0 hj0 hjA hiA hj0' hjA' hiA' hj0'' _
    · exact Fin.ext (hi0.trans hj0.symm)
    · exact absurd (hij ▸ (eA ⟨j.val - 1, by omega⟩).2) hv0nA
    · have hRmem := (eR ⟨j.val - 1 - Delta, by omega⟩).2; rw [← hij] at hRmem; simp [R] at hRmem
    · exact absurd (hij.symm ▸ (eA ⟨i.val - 1, by omega⟩).2) hv0nA
    · have hEq := eA.injective (Subtype.ext hij)
      have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · have hRmem := (eR ⟨j.val - 1 - Delta, by omega⟩).2; rw [← hij] at hRmem
      exact absurd (eA ⟨i.val - 1, by omega⟩).2 (Finset.mem_sdiff.mp hRmem).2
    · have hRmem := (eR ⟨i.val - 1 - Delta, by omega⟩).2; rw [hij] at hRmem; simp [R] at hRmem
    · have hRmem := (eR ⟨i.val - 1 - Delta, by omega⟩).2; rw [hij] at hRmem
      exact absurd (eA ⟨j.val - 1, by omega⟩).2 (Finset.mem_sdiff.mp hRmem).2
    · have hEq := eR.injective (Subtype.ext hij)
      have hval : i.val - 1 - Delta = j.val - 1 - Delta := congrArg Fin.val hEq
      exact Fin.ext (by omega)
  let eV : Fin n ≃ Fin n := Equiv.ofBijective toV (Finite.injective_iff_bijective.mp htoV_inj)
  apply hasZ22Flow_equiv tail head eV.symm (Equiv.refl (Fin m))
  let tail' : Fin m → Fin n := fun e => eV.symm (tail e)
  let head' : Fin m → Fin n := fun e => eV.symm (head e)
  have hnl' : ∀ e, tail' e ≠ head' e := fun e h => hnl e (eV.symm.injective h)
  have hnp' : ∀ e1 e2, ((tail' e1 = tail' e2 ∧ head' e1 = head' e2) ∨ (tail' e1 = head' e2 ∧ head' e1 = tail' e2)) → e1 = e2 := by
    intro e1 e2 h
    apply hnp e1 e2
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨eV.symm.injective a, eV.symm.injective b⟩
    · exact Or.inr ⟨eV.symm.injective a, eV.symm.injective b⟩
  have hadj' : ∀ x y : Fin n, adjOf tail' head' x y = adjOf tail head (toV x) (toV y) := by
    intro x y
    have htoV : ∀ z, eV z = toV z := fun _ => rfl
    simp only [adjOf, tail', head', decide_eq_decide]
    constructor
    · rintro ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · exact ⟨e, Or.inl ⟨by rw [← htoV, ← ht, eV.apply_symm_apply], by rw [← htoV, ← hh, eV.apply_symm_apply]⟩⟩
      · exact ⟨e, Or.inr ⟨by rw [← htoV, ← ht, eV.apply_symm_apply], by rw [← htoV, ← hh, eV.apply_symm_apply]⟩⟩
    · rintro ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · exact ⟨e, Or.inl ⟨by rw [ht, ← htoV, eV.symm_apply_apply], by rw [hh, ← htoV, eV.symm_apply_apply]⟩⟩
      · exact ⟨e, Or.inr ⟨by rw [ht, ← htoV, eV.symm_apply_apply], by rw [hh, ← htoV, eV.symm_apply_apply]⟩⟩
  have htoV0 : toV ⟨0, hn1⟩ = v0 := by simp [toV]
  have htoVA : ∀ (a : Fin Delta), toV ⟨a.val + 1, by omega⟩ = (eA a).1 := by
    intro a; simp only [toV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, show a.val + 1 ≤ Delta by omega, Nat.add_sub_cancel]
  have htoVR : ∀ (i : Fin rlen), toV ⟨Delta + 1 + i.val, by omega⟩ = (eR i).1 := by
    intro i
    have h1 : Delta + 1 + i.val ≠ 0 := by omega
    have h2 : ¬ (Delta + 1 + i.val ≤ Delta) := by omega
    simp only [toV, h1, h2, ↓reduceDIte]
    exact congrArg (fun z => (eR z).1) (Fin.ext (by dsimp; omega))
  let pairsR : List (Fin rlen × Fin rlen) :=
    (List.finRange rlen).flatMap fun j => (List.finRange rlen).map fun i => (i, j)
  let maskR : ℕ :=
    bitSetOf pairsR (fun p => decide (p.1.val < p.2.val) && adjOf tail head (eR p.1).1 (eR p.2).1)
      (fun p => pairIdx p.1.val p.2.val)
  have hmaskR_lt : maskR < 1 <<< (rlen * (rlen - 1) / 2) := by
    apply bitSetOf_lt
    intro p _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact pairIdx_lt_tri hp.1 p.2.isLt
  have hmaskR_bit : ∀ i j : Fin rlen, i.val ≠ j.val →
      maskR.testBit (pairIdx i.val j.val) = adjOf tail head (eR i).1 (eR j).1 := by
    intro i j hij
    have hlt_case : ∀ a b : Fin rlen, a.val < b.val →
        maskR.testBit (pairIdx a.val b.val) = adjOf tail head (eR a).1 (eR b).1 := by
      intro a b hab
      apply Bool.eq_iff_iff.mpr
      rw [bitSetOf_testBit]
      constructor
      · rintro ⟨⟨p1, p2⟩, _, hp, hidx⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨h1, h2⟩ := pairIdx_inj hp.1 hab hidx
        have ha : p1 = a := Fin.ext h1
        have hb : p2 = b := Fin.ext h2
        subst ha; subst hb; exact hp.2
      · intro had
        refine ⟨(a, b), ?_, ?_, rfl⟩
        · simp only [pairsR, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨b, a, rfl⟩
        · simp [hab, had]
    by_cases h : i.val < j.val
    · exact hlt_case i j h
    · have h2 : j.val < i.val := by omega
      rw [pairIdx_comm, adjOf_comm]
      exact hlt_case j i h2
  have htf_maskR : isTFR rlen maskR = true := by
    unfold isTFR
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    by_cases hij : i < j && maskR.testBit (pairIdx i j)
    · simp only [hij, ↓reduceIte, List.all_eq_true]
      intro k hk; rw [List.mem_range] at hk
      by_cases hjk : j < k && maskR.testBit (pairIdx i k)
      · simp only [hjk, ↓reduceIte, Bool.not_eq_true']
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hij hjk
        have h1 : adjOf tail head (eR ⟨i, hi⟩).1 (eR ⟨j, hj⟩).1 = true := by
          rw [← hmaskR_bit ⟨i, hi⟩ ⟨j, hj⟩ (show i ≠ j by omega)]; exact hij.2
        have h2 : adjOf tail head (eR ⟨i, hi⟩).1 (eR ⟨k, hk⟩).1 = true := by
          rw [← hmaskR_bit ⟨i, hi⟩ ⟨k, hk⟩ (show i ≠ k by omega)]; exact hjk.2
        rw [hmaskR_bit ⟨j, hj⟩ ⟨k, hk⟩ (show j ≠ k by omega)]
        rw [adjOf_comm] at h1
        exact htf (eR ⟨j, hj⟩).1 (eR ⟨i, hi⟩).1 (eR ⟨k, hk⟩).1 h1 h2
      · simp [hjk]
    · simp [hij]
  let chosen : List ℕ := (List.finRange Delta).map (fun a => maskOf (eA a))
  have hchosen_len : chosen.length = Delta := by simp [chosen]
  have hmaskOf_bit : ∀ (a : Fin Delta) (i : Fin rlen),
      (maskOf (eA a)).testBit i.val = adjOf tail head (eA a).1 (eR i).1 := by
    intro a i
    apply Bool.eq_iff_iff.mpr
    rw [bitSetOf_testBit]
    constructor
    · rintro ⟨j, _, hj, heq⟩
      have : j = i := Fin.ext heq
      subst this; exact hj
    · intro had
      exact ⟨i, List.mem_finRange i, had, rfl⟩
  have hpopcnt_maskOf : ∀ (a : Fin Delta),
      popcntR rlen (maskOf (eA a)) = (R.filter (fun r => adjOf tail head (eA a).1 r = true)).card := by
    intro a
    unfold popcntR
    rw [foldl_add_count, zero_add]
    have hmap : List.range rlen = (List.finRange rlen).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hmap, List.filter_map, List.length_map]
    have h1 : ((List.finRange rlen).filter (fun i : Fin rlen => (maskOf (eA a)).testBit i.val)).length =
        (univ.filter (fun i : Fin rlen => adjOf tail head (eA a).1 (eR i).1 = true)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange rlen).filter _)]
      congr 1; ext i; simp [hmaskOf_bit]
    dsimp only [Function.comp_def]
    rw [h1]
    refine Finset.card_bij (fun i _ => (eR i).1) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨(eR i).2, hi⟩
    · intro i1 _ i2 _ heq; exact eR.injective (Subtype.ext heq)
    · intro r hr
      simp only [mem_filter] at hr
      exact ⟨eR.symm ⟨r, hr.1⟩, by simp [hr.2], by simp⟩
  have hchosen_sub : SortedSublist chosen (buildIndR Delta rlen maskR) := by
    apply sortedSublist_of_sorted_mem
    · have hpw : (List.finRange Delta).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_finRange]
        exact Nat.le_of_lt hij
      exact hpw.map _ (fun a b hab => hA_mono hab)
    · exact List.pairwise_lt_range.filter _
    · intro m hm
      simp only [chosen, List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨a, rfl⟩
      simp only [buildIndR, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨bitSetOf_lt _ _ _ rlen (fun i _ _ => i.isLt), ⟨?_, ?_⟩, ?_⟩
      · rw [hpopcnt_maskOf a, hA_Rdeg (eA a).1 (eA a).2]
        have : 3 ≤ deg (eA a).1 := hdeg3 (eA a).1; omega
      · rw [hpopcnt_maskOf a, hA_Rdeg (eA a).1 (eA a).2]
        have : deg (eA a).1 ≤ Delta := hv0max (eA a).1 (mem_univ _); omega
      · unfold isIndInR
        rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
        by_cases hmj : (maskOf (eA a)).testBit j = true
        · simp only [hmj, ↓reduceIte, List.all_eq_true]
          intro i hi; rw [List.mem_range] at hi
          by_cases hmi : (maskOf (eA a)).testBit i = true
          · simp only [hmi, ↓reduceIte, Bool.not_eq_true']
            have h1 : adjOf tail head (eA a).1 (eR ⟨i, by omega⟩).1 = true := by
              rw [← hmaskOf_bit a ⟨i, by omega⟩]; exact hmi
            have h2 : adjOf tail head (eA a).1 (eR ⟨j, hj⟩).1 = true := by
              rw [← hmaskOf_bit a ⟨j, hj⟩]; exact hmj
            rw [hmaskR_bit ⟨i, by omega⟩ ⟨j, hj⟩ (show i ≠ j by omega)]
            rw [adjOf_comm] at h1
            exact htf (eR ⟨i, by omega⟩).1 (eA a).1 (eR ⟨j, hj⟩).1 h1 h2
          · simp [hmi]
        · simp [hmj]
  have hfinal_deg : (applyChosenDeg (initDegR rlen maskR) chosen).all (fun d => decide (3 ≤ d ∧ d ≤ Delta)) = true := by
    rw [List.all_eq_true]
    intro d hdmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
    have hir : i < rlen := by simpa [applyChosenDeg_length, initDegR] using hi
    rw [applyChosenDeg_getElem (initDegR rlen maskR) chosen i (by simp [initDegR]; exact hir)]
    have hinit : (initDegR rlen maskR)[i]'(by simp [initDegR]; exact hir) =
        (R.filter (fun r => adjOf tail head (eR ⟨i, hir⟩).1 r = true)).card := by
      simp only [initDegR, List.getElem_map, List.getElem_range]
      rw [foldl_add_count, zero_add]
      have hmap : List.range rlen = (List.finRange rlen).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hmap, List.filter_map, List.length_map]
      have h1 : ((List.finRange rlen).filter (fun j : Fin rlen => (j.val != i) && maskR.testBit (pairIdx i j.val))).length =
          (univ.filter (fun j : Fin rlen => adjOf tail head (eR ⟨i, hir⟩).1 (eR j).1 = true)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange rlen).filter _)]
        congr 1; ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_filter, mem_univ,
          Bool.and_eq_true, bne_iff_ne, ne_eq]
        by_cases hji : j.val = i
        · have heq : j = ⟨i, hir⟩ := Fin.ext hji
          subst heq; simp [adjOf_irrefl tail head hnl]
        · simp only [hji, not_false_eq_true, true_and]
          rw [hmaskR_bit ⟨i, hir⟩ j (Ne.symm hji)]
      dsimp only [Function.comp_def]
      rw [h1]
      refine Finset.card_bij (fun j _ => (eR j).1) ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨(eR j).2, hj⟩
      · intro j1 _ j2 _ heq; exact eR.injective (Subtype.ext heq)
      · intro r hr; simp only [mem_filter] at hr; exact ⟨eR.symm ⟨r, hr.1⟩, by simp [hr.2], by simp⟩
    have hchos : (chosen.filter (fun m => m.testBit i)).length =
        (A.filter (fun a => adjOf tail head (eR ⟨i, hir⟩).1 a = true)).card := by
      simp only [chosen, List.filter_map, List.length_map]
      have h1 : ((List.finRange Delta).filter (fun a : Fin Delta => (maskOf (eA a)).testBit i)).length =
          (univ.filter (fun a : Fin Delta => adjOf tail head (eR ⟨i, hir⟩).1 (eA a).1 = true)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange Delta).filter _)]
        congr 1; ext a
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_filter, mem_univ]
        rw [hmaskOf_bit a ⟨i, hir⟩, adjOf_comm]
      dsimp only [Function.comp_def]
      rw [h1]
      refine Finset.card_bij (fun a _ => (eA a).1) ?_ ?_ ?_
      · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ⟨(eA a).2, ha⟩
      · intro a1 _ a2 _ heq; exact eA.injective (Subtype.ext heq)
      · intro a ha; simp only [mem_filter] at ha; exact ⟨eA.symm ⟨a, ha.1⟩, by simp [ha.2], by simp⟩
    have hdeg_split : deg (eR ⟨i, hir⟩).1 =
        (R.filter (fun r => adjOf tail head (eR ⟨i, hir⟩).1 r = true)).card +
        (A.filter (fun a => adjOf tail head (eR ⟨i, hir⟩).1 a = true)).card := by
      change (univ.filter (fun u => adjOf tail head (eR ⟨i, hir⟩).1 u = true)).card = _
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [mem_filter, mem_univ, true_and, mem_union]
        have hr_nv0 : adjOf tail head (eR ⟨i, hir⟩).1 v0 = false := by
          rw [adjOf_comm]
          have hnotA := (Finset.mem_sdiff.mp (eR ⟨i, hir⟩).2).2
          simp only [A, mem_filter, mem_univ, true_and] at hnotA
          exact Bool.eq_false_iff.mpr hnotA
        constructor
        · intro had
          by_cases huA : u ∈ A
          · exact Or.inr ⟨huA, had⟩
          · have huv0 : u ≠ v0 := fun h => by subst h; rw [hr_nv0] at had; exact Bool.noConfusion had
            exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv0, mem_univ _⟩, huA⟩, had⟩
        · rintro (⟨_, had⟩ | ⟨_, had⟩) <;> exact had
      · rw [Finset.disjoint_left]
        intro u h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [hinit, hchos, ← hdeg_split, decide_eq_true_eq]
    exact ⟨hdeg3 _, hv0max _ (mem_univ _)⟩
  have hcert : ∃ w : ℕ, checkWitness n (applyChosenAdj Delta rlen (embedR Delta rlen maskR) 1 chosen) w = true :=
    checkAllMasks_dispatch n Delta rlen maskR chosen hn6 hn9 hDelta3 hrlen2 rfl hnot93
      hmaskR_lt htf_maskR hchosen_len hchosen_sub hfinal_deg
  obtain ⟨w, hw⟩ := hcert
  let adjNat := applyChosenAdj Delta rlen (embedR Delta rlen maskR) 1 chosen
  have hadjNat_bit : ∀ u v : Fin n, u ≠ v →
      adjNat.testBit (pairIdx u.val v.val) = true → adjOf tail' head' u v = true := by
    intro u v huv hbit
    have hlt_case : ∀ x y : Fin n, x.val < y.val →
        adjNat.testBit (pairIdx x.val y.val) = true → adjOf tail' head' x y = true := by
      intro x y hxy hbit
      rw [applyChosenAdj_testBit, embedR_testBit] at hbit
      rcases hbit with (⟨a, ha, hk⟩ | ⟨j, hj, i, hij, hm, hk⟩) | ⟨t, ht, i, hi, hct, hk⟩
      · obtain ⟨hx0, hya⟩ := pairIdx_inj hxy (by omega) hk
        have hx : x = ⟨0, hn1⟩ := Fin.ext hx0
        have hy : y = ⟨a + 1, by omega⟩ := Fin.ext hya
        rw [hx, hy, hadj', htoV0, htoVA ⟨a, ha⟩]
        exact (Finset.mem_filter.mp (eA ⟨a, ha⟩).2).2
      · obtain ⟨hxi, hyj⟩ := pairIdx_inj hxy (by omega) hk
        have hi_rlen : i < rlen := by omega
        have hxi_lt : Delta + 1 + i < n := by omega
        have hyj_lt : Delta + 1 + j < n := by omega
        have hx : x = ⟨Delta + 1 + i, hxi_lt⟩ := Fin.ext hxi
        have hy : y = ⟨Delta + 1 + j, hyj_lt⟩ := Fin.ext hyj
        rw [hx, hy, hadj', htoVR ⟨i, hi_rlen⟩, htoVR ⟨j, hj⟩,
            ← hmaskR_bit ⟨i, hi_rlen⟩ ⟨j, hj⟩ (show i ≠ j by omega)]
        exact hm
      · obtain ⟨hxt, hyi⟩ := pairIdx_inj hxy (by omega) hk
        have htD : t < Delta := by simpa [hchosen_len] using ht
        have hx : x = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hy : y = ⟨Delta + 1 + i, by omega⟩ := Fin.ext hyi
        rw [hx, hy, hadj', htoVA ⟨t, htD⟩, htoVR ⟨i, hi⟩, ← hmaskOf_bit ⟨t, htD⟩ ⟨i, hi⟩]
        simpa [chosen] using hct
    by_cases h : u.val < v.val
    · exact hlt_case u v h hbit
    · have h2 : v.val < u.val := by omega
      rw [adjOf_comm]
      exact hlt_case v u h2 (by rwa [pairIdx_comm])
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hsub_and, hdeg_even⟩, hreach_full⟩
  have hw_sub : ∀ u v : Fin n, u ≠ v → w.testBit (pairIdx u.val v.val) = true → adjOf tail' head' u v = true := by
    intro u v huv hwb
    apply hadjNat_bit u v huv
    have h1 := congrArg (fun z => z.testBit (pairIdx u.val v.val)) hsub_and
    rw [Nat.testBit_land, hwb, Bool.true_and] at h1
    exact h1
  let H : Finset (Fin m) := univ.filter (fun e => w.testBit (pairIdx (tail' e).val (head' e).val) = true)
  apply hasZ22Flow_of_supereulerian tail' head' H
  · intro u
    have hcard_H : (H.filter (fun e => head' e = u)).card + (H.filter (fun e => tail' e = u)).card =
        degOf n w u.val := by
      rw [degOf_eq_card, ← Finset.card_union_of_disjoint]
      · refine Finset.card_bij (fun e _ => if tail' e = u then head' e else tail' e) ?_ ?_ ?_
        · intro e he
          simp only [mem_union, mem_filter, H, mem_univ, true_and] at he ⊢
          rcases he with ⟨hwb, hh⟩ | ⟨hwb, ht⟩
          · have hne : tail' e ≠ u := fun h => hnl' e (h.trans hh.symm)
            simp only [hne, ↓reduceIte]
            exact ⟨hne, by rw [pairIdx_comm, ← hh]; exact hwb⟩
          · simp only [ht, ↓reduceIte]
            exact ⟨fun h => hnl' e (ht.trans h.symm), by rw [← ht]; exact hwb⟩
        · intro e1 he1 e2 he2 heq
          simp only [mem_union, mem_filter, H, mem_univ, true_and] at he1 he2
          apply hnp' e1 e2
          rcases he1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases he2 with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hn1 : tail' e1 ≠ u := fun h => hnl' e1 (h.trans h1.symm)
            have hn2 : tail' e2 ≠ u := fun h => hnl' e2 (h.trans h2.symm)
            simp only [hn1, hn2, ↓reduceIte] at heq; exact Or.inl ⟨heq, h1.trans h2.symm⟩
          · have hn1 : tail' e1 ≠ u := fun h => hnl' e1 (h.trans h1.symm)
            simp only [hn1, h2, ↓reduceIte] at heq; exact Or.inr ⟨heq, h1.trans h2.symm⟩
          · have hn2 : tail' e2 ≠ u := fun h => hnl' e2 (h.trans h2.symm)
            simp only [h1, hn2, ↓reduceIte] at heq; exact Or.inr ⟨h1.trans h2.symm, heq⟩
          · simp only [h1, h2, ↓reduceIte] at heq; exact Or.inl ⟨h1.trans h2.symm, heq⟩
        · intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          have had := hw_sub u v (Ne.symm hv.1) hv.2
          simp only [adjOf, decide_eq_true_eq] at had
          rcases had with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · exact ⟨e, by simp [H, ht, hh, hv.2], by rw [if_pos ht, hh]⟩
          · have hne : tail' e ≠ u := fun h => hnl' e (h.trans hh.symm)
            exact ⟨e, by simp [H, ht, hh, pairIdx_comm, hv.2], by rw [if_neg hne, ht]⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        exact hnl' e ((Finset.mem_filter.mp h2).2.trans (Finset.mem_filter.mp h1).2.symm)
    rw [hcard_H, even_iff_two_dvd]
    have hmod := (hdeg_even u.val u.isLt).2
    omega
  · have hr0 := reachN_sound hn1 hreach_full
    have hlift : ∀ x y : Fin n,
        Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ w.testBit (pairIdx a.val b.val) = true) x y →
        Relation.ReflTransGen (fun a b : Fin n => ∃ e ∈ H, (tail' e = a ∧ head' e = b) ∨ (tail' e = b ∧ head' e = a)) x y := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        refine ih.tail ?_
        have had := hw_sub b c hstep.1 hstep.2
        simp only [adjOf, decide_eq_true_eq] at had
        rcases had with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · exact ⟨e, by simp [H, ht, hh, hstep.2], Or.inl ⟨ht, hh⟩⟩
        · exact ⟨e, by simp [H, ht, hh, pairIdx_comm, hstep.2], Or.inr ⟨ht, hh⟩⟩
    have hsymm : ∀ x y : Fin n,
        Relation.ReflTransGen (fun a b : Fin n => ∃ e ∈ H, (tail' e = a ∧ head' e = b) ∨ (tail' e = b ∧ head' e = a)) x y →
        Relation.ReflTransGen (fun a b : Fin n => ∃ e ∈ H, (tail' e = a ∧ head' e = b) ∨ (tail' e = b ∧ head' e = a)) y x := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨e, heH, hdir⟩
        exact Relation.ReflTransGen.head ⟨e, heH, hdir.symm⟩ ih
    intro u v
    exact (hsymm ⟨0, hn1⟩ u (hlift ⟨0, hn1⟩ u (hr0 u))).trans (hlift ⟨0, hn1⟩ v (hr0 v))

/-! ## Section 7: Main induction on `n + m` for all `n <= 9` -/

private theorem hasZ22Flow_le9 :
    ∀ (k : ℕ) {n m : ℕ}, n ≤ 9 → n + m = k →
      ∀ (tail head : Fin m → Fin n), Bridgeless tail head → HasZ22Flow tail head := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n m hn9 hnm tail head hbr
    have ih' : ∀ {n' m' : ℕ}, n' ≤ 9 → n' + m' < n + m →
        ∀ (t h : Fin m' → Fin n'), Bridgeless t h → HasZ22Flow t h := by
      intro n' m' hn' hlt t h hbr'
      exact ih (n' + m') (by omega) hn' rfl t h hbr'
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun v => by simp⟩
    by_cases hloop : ∃ e : Fin m, tail e = head e
    · rcases hloop with ⟨e0, he0⟩
      exact z22_of_loop tail head hbr e0 he0 ih' hn9
    push Not at hloop
    by_cases hpar : ∃ e1 e2 : Fin m, e1 ≠ e2 ∧
        ((tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2))
    · rcases hpar with ⟨e1, e2, hne, hp⟩
      exact z22_of_parallel tail head hbr hloop e1 e2 hne hp ih' hn9
    have hnp : ∀ e1 e2 : Fin m,
        ((tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2)) → e1 = e2 := by
      intro e1 e2 h
      by_contra hne
      exact hpar ⟨e1, e2, hne, h⟩
    have hn2 : 2 ≤ n := by
      let e0 : Fin m := ⟨0, by omega⟩
      have hne : tail e0 ≠ head e0 := hloop e0
      have : ({tail e0, head e0} : Finset (Fin n)).card ≤ (univ : Finset (Fin n)).card :=
        Finset.card_le_card (subset_univ _)
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at this
      exact this
    by_cases hiso : ∃ v : Fin n, ∀ e : Fin m, tail e ≠ v ∧ head e ≠ v
    · rcases hiso with ⟨v0, hv0⟩
      exact z22_of_isolated tail head hbr v0 hv0 hn2 ih' hn9
    let inc (v : Fin n) : Finset (Fin m) := univ.filter (fun e => tail e = v ∨ head e = v)
    by_cases hdeg_le2 : ∃ v : Fin n, (inc v).card ≤ 2
    · rcases hdeg_le2 with ⟨v0, hv0⟩
      have hpos : 0 < (inc v0).card := by
        by_contra h0
        have hemp : inc v0 = ∅ := Finset.card_eq_zero.mp (by omega)
        apply hiso
        refine ⟨v0, fun e => ?_⟩
        have hnot : e ∉ inc v0 := by simp [hemp]
        simp only [inc, mem_filter, mem_univ, true_and, not_or] at hnot
        exact hnot
      by_cases h1 : (inc v0).card = 1
      · obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp h1
        have hmem : e0 ∈ inc v0 := by simp [he0]
        exact False.elim (no_deg_one tail head hbr hloop v0 e0
          (Finset.mem_filter.mp hmem).2
          (fun e he => by
            have : e ∈ inc v0 := Finset.mem_filter.mpr ⟨mem_univ _, he⟩
            simpa [he0] using this))
      · have h2 : (inc v0).card = 2 := by omega
        obtain ⟨e1, e2, hne12, hpair⟩ := Finset.card_eq_two.mp h2
        have hm1 : e1 ∈ inc v0 := by simp [hpair]
        have hm2 : e2 ∈ inc v0 := by simp [hpair]
        exact z22_of_deg_two tail head hbr hloop v0 e1 e2 hne12
          (Finset.mem_filter.mp hm1).2 (Finset.mem_filter.mp hm2).2
          (fun e he => by
            have : e ∈ inc v0 := Finset.mem_filter.mpr ⟨mem_univ _, he⟩
            simpa [hpair] using this)
          ih' hn9
    push Not at hdeg_le2
    by_cases htri : ∃ u v w : Fin n, adjOf tail head u v = true ∧ adjOf tail head v w = true ∧ adjOf tail head u w = true
    · rcases htri with ⟨u, v, w, huv_a, hvw_a, huw_a⟩
      have huv : u ≠ v := fun h => by subst h; rw [adjOf_irrefl tail head hloop] at huv_a; exact Bool.noConfusion huv_a
      have hvw : v ≠ w := fun h => by subst h; rw [adjOf_irrefl tail head hloop] at hvw_a; exact Bool.noConfusion hvw_a
      have huw : u ≠ w := fun h => by subst h; rw [adjOf_irrefl tail head hloop] at huw_a; exact Bool.noConfusion huw_a
      simp only [adjOf, decide_eq_true_eq] at huv_a hvw_a huw_a
      obtain ⟨e1, he1⟩ := huv_a
      obtain ⟨e2, he2⟩ := hvw_a
      obtain ⟨e3, he3⟩ := huw_a
      exact z22_of_triangle tail head hbr u v w huv huw hvw e1 e2 e3 he1 he2 he3.symm ih' hn9
    have htf : ∀ u v w : Fin n, adjOf tail head u v = true → adjOf tail head v w = true → adjOf tail head u w = false := by
      intro u v w h1 h2
      rw [Bool.eq_false_iff]
      intro h3
      exact htri ⟨u, v, w, h1, h2, h3⟩
    have hdeg3 : ∀ v : Fin n, 3 ≤ (univ.filter (fun u => adjOf tail head v u = true)).card := by
      intro v
      have hcard_eq : (univ.filter (fun u => adjOf tail head v u = true)).card = (inc v).card := by
        symm
        refine Finset.card_bij (fun e _ => if tail e = v then head e else tail e) ?_ ?_ ?_
        · intro e he
          simp only [inc, mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq] at he ⊢
          rcases he with ht | hh
          · simp only [ht, ↓reduceIte]; exact ⟨e, Or.inl ⟨ht, rfl⟩⟩
          · have hne : tail e ≠ v := fun h => hloop e (h.trans hh.symm)
            simp only [hne, ↓reduceIte]; exact ⟨e, Or.inr ⟨rfl, hh⟩⟩
        · intro e1 he1 e2 he2 heq
          simp only [inc, mem_filter, mem_univ, true_and] at he1 he2
          apply hnp e1 e2
          rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
          · simp only [h1, h2, ↓reduceIte] at heq; exact Or.inl ⟨h1.trans h2.symm, heq⟩
          · have hn2 : tail e2 ≠ v := fun h => hloop e2 (h.trans h2.symm)
            simp only [h1, hn2, ↓reduceIte] at heq; exact Or.inr ⟨h1.trans h2.symm, heq⟩
          · have hn1 : tail e1 ≠ v := fun h => hloop e1 (h.trans h1.symm)
            simp only [hn1, h2, ↓reduceIte] at heq; exact Or.inr ⟨heq, h1.trans h2.symm⟩
          · have hn1 : tail e1 ≠ v := fun h => hloop e1 (h.trans h1.symm)
            have hn2 : tail e2 ≠ v := fun h => hloop e2 (h.trans h2.symm)
            simp only [hn1, hn2, ↓reduceIte] at heq; exact Or.inl ⟨heq, h1.trans h2.symm⟩
        · intro u hu
          simp only [mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq] at hu
          rcases hu with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · exact ⟨e, by simp [inc, ht], by rw [if_pos ht, hh]⟩
          · have hne : tail e ≠ v := fun h => hloop e (h.trans hh.symm)
            exact ⟨e, by simp [inc, hh], by rw [if_neg hne, ht]⟩
      rw [hcard_eq]
      have := hdeg_le2 v
      omega
    exact hasZ22Flow_of_simple_tf_deg3 tail head hn9 (by omega) hloop hnp htf hdeg3

end OMA.FourFlowLe9

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R1.H1 := by
  intro V E _ _ _ tail head _ hV9 hbr
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let tail' : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => eV (tail (eE.symm e))
  let head' : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => eV (head (eE.symm e))
  have hbr' : OMA.S_opg_4_flow_conjecture.Bridgeless tail' head' :=
    OMA.FourFlowLe9.bridgeless_equiv tail head eV eE hbr
  have hz22 : OMA.FourFlowLe9.HasZ22Flow tail' head' :=
    OMA.FourFlowLe9.hasZ22Flow_le9 (Fintype.card V + Fintype.card E) hV9 rfl tail' head' hbr'
  obtain ⟨f', hf'⟩ := OMA.FourFlowLe9.exists_four_flow_of_z22 tail' head' hz22
  exact ⟨fun e => f' (eE e), OMA.FourFlowLe9.flow_equiv_back tail head eV eE 4 f' hf'⟩
