import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1

-- Step wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1.H1
-- Barcalkin and German (1979): Vizing's conjecture holds when one factor has domination number 2.
-- Credit: @queelius

namespace OMA.VizingDomTwo

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs
open OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1
open SimpleGraph

private lemma dom_box_comm_le {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    dominationNumber (H □ G) ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  refine le_trans (le_card (H □ G) (D.image Prod.swap) ?_) (hDc ▸ Finset.card_image_le)
  intro p
  rcases hD p.swap with h | ⟨s, hs, hadj⟩
  · left
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p.swap, Finset.mem_coe.mp h, Prod.swap_swap p⟩)
  · right
    refine ⟨s.swap, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hs, rfl⟩), ?_⟩
    rw [boxProd_adj] at hadj ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

private lemma dom_anti {V : Type} [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    dominationNumber G' ≤ dominationNumber G := by
  obtain ⟨D, hDc, hD⟩ := exists_min G
  refine hDc ▸ le_card G' D ?_
  intro v
  rcases hD v with hv | ⟨s, hs, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨s, hs, hle hadj⟩

private lemma boxProd_le_left {V W : Type} {G G' : SimpleGraph V} (H : SimpleGraph W)
    (hle : G ≤ G') : (G □ H) ≤ (G' □ H) := by
  intro p q hadj
  rw [boxProd_adj] at hadj ⊢
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hle h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

private lemma no_universal_of_dom_eq_two {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : dominationNumber G = 2) (u : V) : ∃ v : V, v ≠ u ∧ ¬ G.Adj u v := by
  by_contra hall
  push Not at hall
  have hdom : IsDominatingSet G (({u} : Finset V) : Set V) := by
    intro v
    by_cases hv : v = u
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_singleton.mpr hv))
    · exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_singleton_self u), (hall v hv).symm⟩
  have hle : dominationNumber G ≤ 1 := by
    have h1 := le_card G ({u} : Finset V) hdom
    rw [Finset.card_singleton] at h1
    exact h1
  omega

private lemma nonempty_of_dom_eq_two {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : dominationNumber G = 2) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : dominationNumber G = 0 := eq_zero_of_isEmpty G
  omega

private def addEdgeGraph {V : Type} (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.ne_of_adj h rfl
    · exact huv h
    · exact huv h.symm⟩

private noncomputable def edgeCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card

private lemma edgeCount_lt_addEdge {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    edgeCount G < edgeCount (addEdgeGraph G u v huv) := by
  classical
  unfold edgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Or.inl hp
  · intro heq
    have hmem : (u, v) ∈ Finset.univ.filter (fun p : V × V => (addEdgeGraph G u v huv).Adj p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hnadj hmem

private lemma exists_maximal_dom_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : dominationNumber G = 2) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ dominationNumber G' = 2 ∧
      ∀ u v : V, u ≠ v → ¬ G'.Adj u v →
        (∀ x : V, x ≠ u → ¬ G'.Adj u x → x = v) ∨
        (∀ x : V, x ≠ v → ¬ G'.Adj v x → x = u) := by
  classical
  have hneV : Nonempty V := nonempty_of_dom_eq_two hG
  let S : Set ℕ := {k : ℕ | ∃ M : SimpleGraph V, G ≤ M ∧ dominationNumber M = 2 ∧ edgeCount M = k}
  have hSne : S.Nonempty := ⟨edgeCount G, G, le_rfl, hG, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Fintype.card (V × V), ?_⟩
    rintro k ⟨M, -, -, rfl⟩
    unfold edgeCount
    exact Finset.card_filter_le _ _
  have hmax_mem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨G', hGG', hG'dom, hG'ec⟩ := hmax_mem
  refine ⟨G', hGG', hG'dom, ?_⟩
  intro u v huv hnadj
  let G'' := addEdgeGraph G' u v huv
  have hle' : G' ≤ G'' := fun x y h => Or.inl h
  have hle_dom : dominationNumber G'' ≤ 2 := hG'dom ▸ dom_anti hle'
  have hne_dom : dominationNumber G'' ≠ 2 := by
    intro h2
    have hmem : edgeCount G'' ∈ S := ⟨G'', le_trans hGG' hle', h2, rfl⟩
    have hle_sSup : edgeCount G'' ≤ sSup S := le_csSup hSbdd hmem
    have hlt : edgeCount G' < edgeCount G'' := edgeCount_lt_addEdge G' u v huv hnadj
    omega
  have hne_zero : dominationNumber G'' ≠ 0 := by
    intro h0
    obtain ⟨D, hDc, hD⟩ := exists_min G''
    rw [h0] at hDc
    have hDempty : D = ∅ := Finset.card_eq_zero.mp hDc
    obtain ⟨x₀⟩ := hneV
    rcases hD x₀ with hx | ⟨s, hs, -⟩
    · rw [hDempty, Finset.coe_empty] at hx; exact Set.notMem_empty _ hx
    · rw [hDempty, Finset.coe_empty] at hs; exact Set.notMem_empty _ hs
  have h1 : dominationNumber G'' = 1 := by omega
  obtain ⟨D, hDc, hD⟩ := exists_min G''
  rw [h1] at hDc
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hDc
  have hz_uv : z = u ∨ z = v := by
    by_contra hnot
    push Not at hnot
    have hdom' : IsDominatingSet G' (({z} : Finset V) : Set V) := by
      intro x
      rcases hD x with hx | ⟨s, hs, hadj⟩
      · exact Or.inl hx
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hs
        rw [hs] at hadj
        rcases hadj with h | ⟨rfl, hzv⟩ | ⟨rfl, hzu⟩
        · exact Or.inr ⟨z, Finset.mem_coe.mpr (Finset.mem_singleton_self z), h⟩
        · exact absurd hzv hnot.2
        · exact absurd hzu hnot.1
    have hle1 : dominationNumber G' ≤ 1 := by
      have hh := le_card G' ({z} : Finset V) hdom'
      rw [Finset.card_singleton] at hh
      exact hh
    omega
  rcases hz_uv with rfl | rfl
  · left
    intro x hxu hxn
    rcases hD x with hx | ⟨s, hs, hadj⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact absurd hx hxu
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hs
      rw [hs] at hadj
      rcases hadj with h | ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact absurd h.symm hxn
      · exact absurd h huv
      · rfl
  · right
    intro x hxv hxn
    rcases hD x with hx | ⟨s, hs, hadj⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact absurd hx hxv
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hs
      rw [hs] at hadj
      rcases hadj with h | ⟨rfl, -⟩ | ⟨rfl, h⟩
      · exact absurd h.symm hxn
      · rfl
      · exact absurd h huv.symm

private lemma exists_two_clique_partition {V : Type} [Fintype V] (G' : SimpleGraph V)
    (hG' : dominationNumber G' = 2)
    (hmax : ∀ u v : V, u ≠ v → ¬ G'.Adj u v →
      (∀ x : V, x ≠ u → ¬ G'.Adj u x → x = v) ∨
      (∀ x : V, x ≠ v → ¬ G'.Adj v x → x = u)) :
    ∃ C₁ : Set V,
      C₁.Nonempty ∧ C₁ᶜ.Nonempty ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G'.Adj x y) ∧
      (∀ x ∈ C₁ᶜ, ∀ y ∈ C₁ᶜ, x ≠ y → G'.Adj x y) := by
  let isLeaf : V → Prop := fun x =>
    ∃ y : V, y ≠ x ∧ ¬ G'.Adj x y ∧ ∀ z : V, z ≠ x → ¬ G'.Adj x z → z = y
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let ltV : V → V → Prop := fun x y => (e x).val < (e y).val
  let C₁ : Set V := {x : V | ¬ isLeaf x ∨ ∃ y : V, y ≠ x ∧ ¬ G'.Adj x y ∧ isLeaf y ∧ ltV x y}
  have hsep : ∀ u v : V, u ≠ v → ¬ G'.Adj u v → (u ∈ C₁ ∧ v ∉ C₁) ∨ (v ∈ C₁ ∧ u ∉ C₁) := by
    intro u v huv hnadj
    have hlu_or_lv : isLeaf u ∨ isLeaf v := by
      rcases hmax u v huv hnadj with hu | hv
      · exact Or.inl ⟨v, huv.symm, hnadj, hu⟩
      · exact Or.inr ⟨u, huv, fun h => hnadj h.symm, hv⟩
    by_cases hlu : isLeaf u
    · by_cases hlv : isLeaf v
      · have hne_val : (e u).val ≠ (e v).val := fun h => huv (e.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · left
          refine ⟨Or.inr ⟨v, huv.symm, hnadj, hlv, hlt⟩, ?_⟩
          rintro (hnlv | ⟨w, hwv, hwn, _, hltw⟩)
          · exact hnlv hlv
          · obtain ⟨_, _, _, huniq⟩ := hlv
            have hwu : w = u := (huniq w hwv hwn).trans (huniq u huv (fun h => hnadj h.symm)).symm
            subst hwu
            exact lt_asymm hlt hltw
        · right
          refine ⟨Or.inr ⟨u, huv, fun h => hnadj h.symm, hlu, hgt⟩, ?_⟩
          rintro (hnlu | ⟨w, hwu, hwn, _, hltw⟩)
          · exact hnlu hlu
          · obtain ⟨_, _, _, huniq⟩ := hlu
            have hwv : w = v := (huniq w hwu hwn).trans (huniq v huv.symm hnadj).symm
            subst hwv
            exact lt_asymm hgt hltw
      · right
        refine ⟨Or.inl hlv, ?_⟩
        rintro (hnlu | ⟨w, hwu, hwn, hlw, _⟩)
        · exact hnlu hlu
        · obtain ⟨_, _, _, huniq⟩ := hlu
          have hwv : w = v := (huniq w hwu hwn).trans (huniq v huv.symm hnadj).symm
          subst hwv
          exact hlv hlw
    · have hlv : isLeaf v := hlu_or_lv.resolve_left hlu
      left
      refine ⟨Or.inl hlu, ?_⟩
      rintro (hnlv | ⟨w, hwv, hwn, hlw, _⟩)
      · exact hnlv hlv
      · obtain ⟨_, _, _, huniq⟩ := hlv
        have hwu : w = u := (huniq w hwv hwn).trans (huniq u huv (fun h => hnadj h.symm)).symm
        subst hwu
        exact hlu hlw
  obtain ⟨u₀⟩ := nonempty_of_dom_eq_two hG'
  obtain ⟨v₀, hv₀u₀, hnadj₀⟩ := no_universal_of_dom_eq_two hG' u₀
  have hne_both : C₁.Nonempty ∧ C₁ᶜ.Nonempty := by
    rcases hsep u₀ v₀ hv₀u₀.symm hnadj₀ with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨⟨u₀, hu⟩, ⟨v₀, hv⟩⟩
    · exact ⟨⟨v₀, hv⟩, ⟨u₀, hu⟩⟩
  refine ⟨C₁, hne_both.1, hne_both.2, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hn
    rcases hsep x y hxy hn with ⟨-, hny⟩ | ⟨-, hnx⟩
    · exact hny hy
    · exact hnx hx
  · intro x hx y hy hxy
    by_contra hn
    rcases hsep x y hxy hn with ⟨hx1, -⟩ | ⟨hy1, -⟩
    · exact hx hx1
    · exact hy hy1

private lemma proj_union_dominates {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G' : SimpleGraph V) (H : SimpleGraph W)
    (hG' : dominationNumber G' = 2)
    (S : Set V) [DecidablePred (· ∈ S)] (hSne : S.Nonempty)
    (hSc_clique : ∀ x ∈ Sᶜ, ∀ y ∈ Sᶜ, x ≠ y → G'.Adj x y)
    (D : Finset (V × W)) (hD : IsDominatingSet (G' □ H) (D : Set (V × W))) :
    IsDominatingSet H
      (((Finset.univ.filter fun w : W =>
          1 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card) ∪
        (Finset.univ.filter fun w : W =>
          2 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card) : Finset W) : Set W) := by
  classical
  let A : Finset W := Finset.univ.filter fun w : W => 1 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card
  let B : Finset W := Finset.univ.filter fun w : W => 2 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card
  change IsDominatingSet H (((A ∪ B : Finset W)) : Set W)
  intro w
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hw_not, hnbr_not⟩
  have h1w : (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card = 0 := by
    have hlt : ¬ (1 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card) := by
      intro hge
      have hm : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge⟩
      exact hw_not (Finset.mem_coe.mpr (Finset.mem_union_left B hm))
    omega
  have h2w : (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card ≤ 1 := by
    have hlt : ¬ (2 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card) := by
      intro hge
      have hm : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge⟩
      exact hw_not (Finset.mem_coe.mpr (Finset.mem_union_right A hm))
    omega
  have hnbr_zero : ∀ w' : W, H.Adj w w' → (D.filter fun p => p.2 = w' ∧ p.1 ∈ S).card = 0 := by
    intro w' hw'
    have hlt : ¬ (1 ≤ (D.filter fun p => p.2 = w' ∧ p.1 ∈ S).card) := by
      intro hge
      have hm : w' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ w', hge⟩
      exact hnbr_not w' (Finset.mem_coe.mpr (Finset.mem_union_left B hm)) hw'
    omega
  have hfiber_dom : ∀ x ∈ S, ∃ y ∈ Sᶜ, (y, w) ∈ D ∧ G'.Adj x y := by
    intro x hx
    rcases hD (x, w) with hmem | ⟨⟨v', w'⟩, hs, hadj⟩
    · have hpos : 0 < (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card :=
        Finset.card_pos.mpr ⟨(x, w), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, rfl, hx⟩⟩
      omega
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hGadj, hw'eq⟩ | ⟨hHadj, hv'eq⟩
      · dsimp only at hw'eq
        rw [← hw'eq] at hs
        by_cases hv'S : v' ∈ S
        · have hpos : 0 < (D.filter fun p => p.2 = w ∧ p.1 ∈ S).card :=
            Finset.card_pos.mpr ⟨(v', w), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs, rfl, hv'S⟩⟩
          omega
        · exact ⟨v', hv'S, Finset.mem_coe.mp hs, hGadj⟩
      · dsimp only at hv'eq hHadj
        rw [← hv'eq] at hs
        have hpos : 0 < (D.filter fun p => p.2 = w' ∧ p.1 ∈ S).card :=
          Finset.card_pos.mpr ⟨(x, w'), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs, rfl, hx⟩⟩
        have hz := hnbr_zero w' hHadj
        omega
  rcases Nat.eq_zero_or_pos (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card with h2z | h2pos
  · obtain ⟨x₀, hx₀⟩ := hSne
    obtain ⟨y, hy, hyD, -⟩ := hfiber_dom x₀ hx₀
    have hpos : 0 < (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card :=
      Finset.card_pos.mpr ⟨(y, w), Finset.mem_filter.mpr ⟨hyD, rfl, hy⟩⟩
    omega
  · have h2eq1 : (D.filter fun p => p.2 = w ∧ p.1 ∉ S).card = 1 := by omega
    obtain ⟨⟨y, wy⟩, hsingle⟩ := Finset.card_eq_one.mp h2eq1
    have hy_mem : (y, wy) ∈ D.filter fun p => p.2 = w ∧ p.1 ∉ S := by
      rw [hsingle]; exact Finset.mem_singleton_self _
    have hy_parts := (Finset.mem_filter.mp hy_mem).2
    have hwy : wy = w := hy_parts.1
    have hy_notS : y ∉ S := hy_parts.2
    obtain ⟨x, hxy, hnadj⟩ := no_universal_of_dom_eq_two hG' y
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hnadj (hSc_clique y hy_notS x hxnotS hxy.symm)
    obtain ⟨y', hy'notS, hy'D, hxy'⟩ := hfiber_dom x hxS
    have hy'_mem : (y', w) ∈ D.filter fun p => p.2 = w ∧ p.1 ∉ S :=
      Finset.mem_filter.mpr ⟨hy'D, rfl, hy'notS⟩
    rw [hsingle, Finset.mem_singleton] at hy'_mem
    have hy'eq : y' = y := congrArg Prod.fst hy'_mem
    subst hy'eq
    exact hnadj hxy'.symm

private lemma barcalkin_german_dom_two {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : dominationNumber G = 2) :
    2 * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨G', hGG', hG'dom, hmax⟩ := exists_maximal_dom_two G hG
  have hle_prod : dominationNumber (G' □ H) ≤ dominationNumber (G □ H) :=
    dom_anti (boxProd_le_left H hGG')
  refine le_trans ?_ hle_prod
  obtain ⟨C₁, hC₁ne, hC₂ne, hC₁clq, hC₂clq⟩ := exists_two_clique_partition G' hG'dom hmax
  obtain ⟨D, hDc, hD⟩ := exists_min (G' □ H)
  let D1 : W → Finset (V × W) := fun w => D.filter fun p => p.2 = w ∧ p.1 ∈ C₁
  let D2 : W → Finset (V × W) := fun w => D.filter fun p => p.2 = w ∧ p.1 ∉ C₁
  let P1 : Finset W := Finset.univ.filter fun w => 1 ≤ (D1 w).card
  let Q1 : Finset W := Finset.univ.filter fun w => 2 ≤ (D2 w).card
  let P2 : Finset W := Finset.univ.filter fun w => 1 ≤ (D2 w).card
  let Q2 : Finset W := Finset.univ.filter fun w => 2 ≤ (D1 w).card
  have hdom1 : IsDominatingSet H ((P1 ∪ Q1 : Finset W) : Set W) :=
    proj_union_dominates G' H hG'dom C₁ hC₁ne hC₂clq D hD
  have hdom2 : IsDominatingSet H ((P2 ∪ Q2 : Finset W) : Set W) := by
    have hC₁clq' : ∀ x ∈ C₁ᶜᶜ, ∀ y ∈ C₁ᶜᶜ, x ≠ y → G'.Adj x y := by
      intro x hx y hy hxy
      rw [compl_compl] at hx hy
      exact hC₁clq x hx y hy hxy
    have h := proj_union_dominates G' H hG'dom C₁ᶜ hC₂ne hC₁clq' D hD
    have heq_set :
        ((Finset.univ.filter fun w : W =>
            1 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∈ C₁ᶜ).card) ∪
          (Finset.univ.filter fun w : W =>
            2 ≤ (D.filter fun p => p.2 = w ∧ p.1 ∉ C₁ᶜ).card) : Finset W) = P2 ∪ Q2 := by
      ext w
      have hc1 : (D.filter fun p => p.2 = w ∧ p.1 ∈ C₁ᶜ) = D2 w := by
        ext p
        simp only [D2, Finset.mem_filter, Set.mem_compl_iff]
      have hc2 : (D.filter fun p => p.2 = w ∧ p.1 ∉ C₁ᶜ) = D1 w := by
        ext p
        simp only [D1, Finset.mem_filter, Set.mem_compl_iff, not_not]
      simp only [P2, Q2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hc1, hc2]
    rw [heq_set] at h
    exact h
  have hle1 : dominationNumber H ≤ P1.card + Q1.card :=
    le_trans (le_card H (P1 ∪ Q1) hdom1) (Finset.card_union_le P1 Q1)
  have hle2 : dominationNumber H ≤ P2.card + Q2.card :=
    le_trans (le_card H (P2 ∪ Q2) hdom2) (Finset.card_union_le P2 Q2)
  have hsum1 : P1.card + Q2.card ≤ ∑ w : W, (D1 w).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    split_ifs <;> omega
  have hsum2 : P2.card + Q1.card ≤ ∑ w : W, (D2 w).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    split_ifs <;> omega
  have htotal : (∑ w : W, (D1 w).card) + (∑ w : W, (D2 w).card) = D.card := by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ w : W, (D1 w).card + (D2 w).card = (D.filter fun p => p.2 = w).card := by
      intro w
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, hw, -⟩ | ⟨hp, hw, -⟩) <;> exact ⟨hp, hw⟩
        · rintro ⟨hp, hw⟩
          by_cases h1 : p.1 ∈ C₁
          · exact Or.inl ⟨hp, hw, h1⟩
          · exact Or.inr ⟨hp, hw, h1⟩
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [D1, D2, Finset.mem_filter] at hp1 hp2
        exact hp2.2.2 hp1.2.2
    simp_rw [hsplit]
    have hfib : (∑ w : W, (D.filter fun p => p.2 = w).card) =
        (Finset.univ.biUnion fun w : W => D.filter fun p => p.2 = w).card := by
      symm
      apply Finset.card_biUnion
      intro w1 _ w2 _ hne
      show Disjoint (D.filter fun p => p.2 = w1) (D.filter fun p => p.2 = w2)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    rw [hfib]
    congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨p.2, hp, rfl⟩⟩
  omega

end OMA.VizingDomTwo

theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H1 := by
  intro V W _ _ G H h2
  rcases h2 with hG | hH
  · rw [hG]
    exact OMA.VizingDomTwo.barcalkin_german_dom_two G H hG
  · rw [hH, Nat.mul_comm]
    exact le_trans (OMA.VizingDomTwo.barcalkin_german_dom_two H G hH)
      (OMA.VizingDomTwo.dom_box_comm_le G H)
