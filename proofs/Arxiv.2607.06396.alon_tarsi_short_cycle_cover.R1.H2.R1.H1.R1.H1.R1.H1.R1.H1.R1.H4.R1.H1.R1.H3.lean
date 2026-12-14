import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

open Finset SimpleGraph

namespace OMA.Proof_AlonTarsi_N14

/-!
# Proof of `R1.H4.R1.H1.R1.H3`: No cyclically 4-edge-connected triangle-free cubic snark on 14 vertices.

Structure:
- Part 1: Core helpers (edge-coloring from edge-list certificates, cyclic cut criterion via
  degree-sum cycle existence).
- Part 2: Verified finite certificate tables (90 girth-6 bipartite completions, 150 Petersen
  C4-inflations, and 38 canonical girth-5 14-vertex graphs).
- Part 3: Bridgeless cubic multigraph induction on orders n <= 8 (3-edge-colorable) and
  n = 10 (3-edge-colorable or isomorphic to Petersen).
- Part 4: Girth trichotomy on Fin 14 (girth >= 6, girth = 5, has 4-cycle) and main theorem.
-/

/- ### Part 1: Core helpers on SimpleGraph (Fin 14) -/

private def ColorableG (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 (Fin 14) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)

private def HasSmallCyclicCut (G : SimpleGraph (Fin 14)) : Prop :=
  ∃ L : Set (Fin 14),
    (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) ∧
    (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) ∧
    ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b}).ncard < 4

private lemma colorable_of_equiv {G H : SimpleGraph (Fin 14)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 14 ≃ Fin 14) (he : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v))
    (hH : ColorableG H) : ColorableG G := by
  rcases hH with ⟨c, hc⟩
  refine ⟨fun s => c (Sym2.map e.symm s), ?_⟩
  intro v s1 hs1 s2 hs2 hceq
  simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at hs1 hs2
  have hmap : ∀ s ∈ G.incidenceSet v, Sym2.map e.symm s ∈ H.incidenceFinset (e.symm v) := by
    intro s hs
    rw [SimpleGraph.mem_incidenceFinset]
    rcases hs with ⟨hE, hv⟩
    induction s using Sym2.ind with
    | _ a b =>
      refine ⟨?_, ?_⟩
      · show H.Adj (e.symm a) (e.symm b)
        rw [he, e.apply_symm_apply, e.apply_symm_apply]
        exact hE
      · simp only [Sym2.map_mk, Sym2.mem_iff] at hv ⊢
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hm1 := hmap s1 hs1
  have hm2 := hmap s2 hs2
  have hmeq : Sym2.map e.symm s1 = Sym2.map e.symm s2 := hc (e.symm v) hm1 hm2 hceq
  have := congrArg (Sym2.map e) hmeq
  simpa [Sym2.map_map] using this

private lemma smallCut_of_equiv {G H : SimpleGraph (Fin 14)}
    (e : Fin 14 ≃ Fin 14) (he : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v))
    (hH : HasSmallCyclicCut H) : HasSmallCyclicCut G := by
  rcases hH with ⟨L, ⟨a1, p1, hp1, hsub1⟩, ⟨a2, p2, hp2, hsub2⟩, hlt⟩
  let iso : H ≃g G := ⟨e, fun {u v} => (he u v).symm⟩
  let L' : Set (Fin 14) := { x | e.symm x ∈ L }
  refine ⟨L', ?_, ?_, ?_⟩
  · refine ⟨e a1, p1.map iso.toHom, ?_, ?_⟩
    · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact hp1.edges_nodup.map (Sym2.map.injective e.injective)
      · intro hnil
        have hlen := SimpleGraph.Walk.length_map iso.toHom p1
        rw [hnil, SimpleGraph.Walk.length_nil] at hlen
        have := hp1.three_le_length
        omega
      · rw [SimpleGraph.Walk.support_map]
        have htm : ∀ (f : Fin 14 → Fin 14) (l : List (Fin 14)), (l.map f).tail = l.tail.map f := fun f l => by cases l <;> rfl
        rw [htm]
        exact hp1.support_nodup.map e.injective
    · intro x hx
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      show e.symm (e y) ∈ L
      rw [e.symm_apply_apply]
      exact hsub1 (by rw [SimpleGraph.Walk.mem_verts_toSubgraph]; exact hy)
  · refine ⟨e a2, p2.map iso.toHom, ?_, ?_⟩
    · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact hp2.edges_nodup.map (Sym2.map.injective e.injective)
      · intro hnil
        have hlen := SimpleGraph.Walk.length_map iso.toHom p2
        rw [hnil, SimpleGraph.Walk.length_nil] at hlen
        have := hp2.three_le_length
        omega
      · rw [SimpleGraph.Walk.support_map]
        have htm : ∀ (f : Fin 14 → Fin 14) (l : List (Fin 14)), (l.map f).tail = l.tail.map f := fun f l => by cases l <;> rfl
        rw [htm]
        exact hp2.support_nodup.map e.injective
    · intro x hx
      rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      show e.symm (e y) ∉ L
      rw [e.symm_apply_apply]
      exact hsub2 (by rw [SimpleGraph.Walk.mem_verts_toSubgraph]; exact hy)
  · have hbij :
        ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ L' ∧ b ∉ L' ∧ G.Adj a b} : Set (Sym2 (Fin 14))) =
        (Sym2.map e) '' ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ H.Adj a b}) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨a, b, rfl, ha, hb, hadj⟩
        refine ⟨s(e.symm a, e.symm b), ⟨e.symm a, e.symm b, rfl, ha, hb, ?_⟩, by simp⟩
        rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact hadj
      · rintro ⟨g, ⟨a, b, rfl, ha, hb, hadj⟩, rfl⟩
        exact ⟨e a, e b, by simp, by simpa [L'] using ha, by simpa [L'] using hb, (he a b).mp hadj⟩
    rw [hbij, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    exact hlt

private def findEdgeIdx (es : List (Fin 14 × Fin 14)) (u v : Fin 14) : Nat :=
  es.findIdx (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

private lemma findEdgeIdx_symm (es : List (Fin 14 × Fin 14)) (u v : Fin 14) :
    findEdgeIdx es u v = findEdgeIdx es v u := by
  unfold findEdgeIdx
  congr 1; funext e
  exact Bool.or_comm _ _

private def checkColList (es : List (Fin 14 × Fin 14)) (cert : Nat) : Bool :=
  let n := es.length
  (List.range n).all fun i =>
    let p1 := es.getD i (0, 0)
    let c1 := (cert >>> (2 * i)) % 4
    decide (c1 < 3) &&
    (List.range n).all fun j =>
      if i < j then
        let p2 := es.getD j (0, 0)
        let c2 := (cert >>> (2 * j)) % 4
        if p1.1 == p2.1 || p1.1 == p2.2 || p1.2 == p2.1 || p1.2 == p2.2 then c1 != c2 else true
      else true

private lemma colorable_of_checkColList (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (es : List (Fin 14 × Fin 14)) (cert : Nat)
    (hcov : ∀ u v, G.Adj u v → (u, v) ∈ es ∨ (v, u) ∈ es)
    (hchk : checkColList es cert = true) : ColorableG G := by
  let colFn : Fin 14 → Fin 14 → Fin 3 := fun u v =>
    ⟨((cert >>> (2 * findEdgeIdx es u v)) % 4) % 3, Nat.mod_lt _ (by decide)⟩
  have hsym : ∀ u v, colFn u v = colFn v u := fun u v => by
    dsimp [colFn]; rw [findEdgeIdx_symm]
  have hlt_find : ∀ u v, G.Adj u v → findEdgeIdx es u v < es.length := by
    intro u v huv
    rw [findEdgeIdx, List.findIdx_lt_length]
    rcases hcov u v huv with h | h
    · exact ⟨(u, v), h, by simp⟩
    · exact ⟨(v, u), h, by simp⟩
  have hget_find : ∀ u v, G.Adj u v →
      let p := es.getD (findEdgeIdx es u v) (0, 0)
      (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) := by
    intro u v huv
    have hlt := hlt_find u v huv
    have hsat := @List.findIdx_getElem _ (fun e : Fin 14 × Fin 14 => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) es hlt
    have hgd : es.getD (findEdgeIdx es u v) (0, 0) = es[findEdgeIdx es u v]'hlt := by
      simp [List.getD, hlt]
    rw [hgd]
    unfold findEdgeIdx
    simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hsat
  have hpair : ∀ i j, i < es.length → j < es.length → i < j →
      ((es.getD i (0, 0)).1 = (es.getD j (0, 0)).1 ∨ (es.getD i (0, 0)).1 = (es.getD j (0, 0)).2 ∨
       (es.getD i (0, 0)).2 = (es.getD j (0, 0)).1 ∨ (es.getD i (0, 0)).2 = (es.getD j (0, 0)).2) →
      (cert >>> (2 * i)) % 4 < 3 ∧ (cert >>> (2 * j)) % 4 < 3 ∧
      (cert >>> (2 * i)) % 4 ≠ (cert >>> (2 * j)) % 4 := by
    intro i j hi hj hij hshare
    unfold checkColList at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hi_ok := hchk i hi
    have hj_ok := hchk j hj
    have hij_ok := hi_ok.2 j hj
    rw [if_pos hij] at hij_ok
    have hcond : ((es.getD i (0, 0)).1 == (es.getD j (0, 0)).1 ||
        (es.getD i (0, 0)).1 == (es.getD j (0, 0)).2 ||
        (es.getD i (0, 0)).2 == (es.getD j (0, 0)).1 ||
        (es.getD i (0, 0)).2 == (es.getD j (0, 0)).2) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hshare with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [if_pos hcond] at hij_ok
    exact ⟨hi_ok.1, hj_ok.1, by simpa [bne_iff_ne] using hij_ok⟩
  refine ⟨Sym2.lift ⟨colFn, hsym⟩, ?_⟩
  intro v s1 hs1 s2 hs2 hceq
  simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at hs1 hs2
  rcases hs1 with ⟨hE1, hv1⟩
  rcases hs2 with ⟨hE2, hv2⟩
  obtain ⟨u1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
  obtain ⟨u2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
  by_contra hne
  have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
  have hadj1 : G.Adj v u1 := hE1
  have hadj2 : G.Adj v u2 := hE2
  let i := findEdgeIdx es v u1
  let j := findEdgeIdx es v u2
  have hi : i < es.length := hlt_find v u1 hadj1
  have hj : j < es.length := hlt_find v u2 hadj2
  have hpi : ((es.getD i (0, 0)).1 = v ∧ (es.getD i (0, 0)).2 = u1) ∨
      ((es.getD i (0, 0)).1 = u1 ∧ (es.getD i (0, 0)).2 = v) := hget_find v u1 hadj1
  have hpj : ((es.getD j (0, 0)).1 = v ∧ (es.getD j (0, 0)).2 = u2) ∨
      ((es.getD j (0, 0)).1 = u2 ∧ (es.getD j (0, 0)).2 = v) := hget_find v u2 hadj2
  have hij_ne : i ≠ j := by
    intro heq
    rw [heq] at hpi
    rcases hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hu12 (h2.symm.trans h4)
    · exact (G.ne_of_adj hadj1).symm (h2.symm.trans h4)
    · exact G.ne_of_adj hadj1 (h3.symm.trans h1)
    · exact hu12 (h1.symm.trans h3)
  have hshare : (es.getD i (0, 0)).1 = (es.getD j (0, 0)).1 ∨
      (es.getD i (0, 0)).1 = (es.getD j (0, 0)).2 ∨
      (es.getD i (0, 0)).2 = (es.getD j (0, 0)).1 ∨
      (es.getD i (0, 0)).2 = (es.getD j (0, 0)).2 := by
    rcases hpi with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hpj with ⟨h3, _⟩ | ⟨_, h4⟩
    · exact Or.inl (h1.trans h3.symm)
    · exact Or.inr (Or.inl (h1.trans h4.symm))
    · exact Or.inr (Or.inr (Or.inl (h2.trans h3.symm)))
    · exact Or.inr (Or.inr (Or.inr (h2.trans h4.symm)))
  have hc_val : ((cert >>> (2 * i)) % 4) % 3 = ((cert >>> (2 * j)) % 4) % 3 := by
    simpa [Sym2.lift_mk, colFn, i, j, Fin.ext_iff] using hceq
  rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
  · obtain ⟨hc1, hc2, hne_c⟩ := hpair i j hi hj hlt hshare
    rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hc_val
    exact hne_c hc_val
  · have hshare' : (es.getD j (0, 0)).1 = (es.getD i (0, 0)).1 ∨
        (es.getD j (0, 0)).1 = (es.getD i (0, 0)).2 ∨
        (es.getD j (0, 0)).2 = (es.getD i (0, 0)).1 ∨
        (es.getD j (0, 0)).2 = (es.getD i (0, 0)).2 := by
      rcases hshare with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    obtain ⟨hc1, hc2, hne_c⟩ := hpair j i hj hi hgt hshare'
    rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hc_val
    exact hne_c hc_val.symm

private lemma exists_cycle_of_deg_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hne : S.Nonempty)
    (hsum : 2 * S.card ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card) :
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ (S : Set V) := by
  classical
  by_contra hno
  have hleaf : ∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ 1 := by
    intro T hTS hTne
    by_contra hall
    push Not at hall
    let P (k : Nat) : Prop := ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ (∀ x ∈ p.support, x ∈ T) ∧ p.length = k
    have hP0 : P 0 := by
      obtain ⟨v0, hv0⟩ := hTne
      exact ⟨v0, v0, .nil, SimpleGraph.Walk.IsPath.nil, by simpa using hv0, rfl⟩
    have hPbd : ∀ k, P k → k ≤ Fintype.card V := by
      rintro k ⟨a, b, p, hp, _, rfl⟩
      have hnd := hp.support_nodup
      have hle := hnd.length_le_card
      have hlen := p.length_support
      omega
    let kmax := Nat.findGreatest P (Fintype.card V)
    have hkmax : P kmax := Nat.findGreatest_spec (Nat.zero_le _) hP0
    rcases hkmax with ⟨a, b, p, hp, hsupp, hlen⟩
    have hdeg_a : 2 ≤ (T.filter (G.Adj a)).card := hall a (hsupp a p.start_mem_support)
    cases p with
    | nil =>
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (G.Adj a)).card)
      simp only [Finset.mem_filter] at hw
      have hP1 : P 1 := by
        refine ⟨w, a, .cons hw.2.symm .nil, ?_, ?_, rfl⟩
        · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
            (by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact G.ne_of_adj hw.2.symm)
        · intro x hx; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hw.1
          · exact hsupp x (SimpleGraph.Walk.start_mem_support _)
      have hle1 : 1 ≤ kmax := Nat.le_findGreatest (hPbd 1 hP1) hP1
      simp only [SimpleGraph.Walk.length_nil] at hlen
      omega
    | @cons _ a1 _ h1 p' =>
      have hne_set : ((T.filter (G.Adj a)).erase a1).Nonempty := by
        rw [← Finset.card_pos]
        have h2 := Finset.pred_card_le_card_erase (s := T.filter (G.Adj a)) (a := a1)
        omega
      obtain ⟨w, hw⟩ := hne_set
      rw [Finset.mem_erase, Finset.mem_filter] at hw
      rcases hw with ⟨hw_ne_a1, hwT, haw⟩
      by_cases hwin : w ∈ (SimpleGraph.Walk.cons h1 p').support
      · have hw_ne_a : w ≠ a := (G.ne_of_adj haw).symm
        have hwin' : w ∈ p'.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hwin
          exact hwin.resolve_left hw_ne_a
        let q : G.Walk a w := (SimpleGraph.Walk.cons h1 p').takeUntil w hwin
        have hq_path : q.IsPath := hp.takeUntil hwin
        have hq_eq : q = SimpleGraph.Walk.cons h1 (p'.takeUntil w hwin') := by
          dsimp [q]
          rw [SimpleGraph.Walk.takeUntil_cons hwin' hw_ne_a.symm]
        have hnot_mem : s(w, a) ∉ q.edges := by
          intro hmem
          rw [hq_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hwa, _⟩ | ⟨hwa1, _⟩
            · exact hw_ne_a hwa
            · exact hw_ne_a1 hwa1
          · have ha_mem := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap] at hmem')
            have ha_in_p' : a ∈ p'.support := SimpleGraph.Walk.support_takeUntil_subset_support p' hwin' ha_mem
            have hnd := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 ha_in_p'
        have hcyc : (SimpleGraph.Walk.cons haw.symm q).IsCycle := by
          refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
          · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hnot_mem, hq_path.edges_nodup⟩
          · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hq_path.support_nodup
        apply hno
        refine ⟨w, SimpleGraph.Walk.cons haw.symm q, hcyc, ?_⟩
        intro x hx
        rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hTS hwT
        · exact hTS (hsupp x (SimpleGraph.Walk.support_takeUntil_subset_support _ hwin hx'))
      · have hPsucc : P (kmax + 1) := by
          refine ⟨w, b, .cons haw.symm (.cons h1 p'), hp.cons hwin, ?_, by simp [hlen]⟩
          intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hwT
          · exact hsupp x hx'
        have hle_s : kmax + 1 ≤ kmax := Nat.le_findGreatest (hPbd (kmax + 1) hPsucc) hPsucc
        omega
  have hind : ∀ n (T : Finset V), T.card = n → T ⊆ S → T.Nonempty →
      ∑ v ∈ T, (T.filter (G.Adj v)).card + 2 ≤ 2 * T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hcard hTS hTne
      obtain ⟨v, hvT, hvdeg⟩ := hleaf T hTS hTne
      let T' := T.erase v
      by_cases hT'ne : T'.Nonempty
      · have hcard' : T'.card + 1 = T.card := Finset.card_erase_add_one hvT
        have hih := ih T'.card (by omega) T' rfl (Finset.erase_subset v T |>.trans hTS) hT'ne
        have hsplit : ∑ x ∈ T, (T.filter (G.Adj x)).card =
            (T.filter (G.Adj v)).card + ∑ x ∈ T', (T.filter (G.Adj x)).card := by
          rw [← Finset.add_sum_erase _ _ hvT]
        have hdrop : ∑ x ∈ T', (T.filter (G.Adj x)).card =
            ∑ x ∈ T', (T'.filter (G.Adj x)).card + (T.filter (G.Adj v)).card := by
          have h1 : ∀ x ∈ T', (T.filter (G.Adj x)).card =
              (T'.filter (G.Adj x)).card + (if G.Adj x v then 1 else 0) := by
            intro x hx
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            by_cases hadj : G.Adj x v
            · rw [if_pos hadj]
              have heq : T.filter (G.Adj x) = insert v (T'.filter (G.Adj x)) := by
                ext y; simp only [T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hyT, hxy⟩
                  by_cases hyv : y = v
                  · exact Or.inl hyv
                  · exact Or.inr ⟨⟨hyv, hyT⟩, hxy⟩
                · rintro (rfl | ⟨⟨_, hyT⟩, hxy⟩)
                  · exact ⟨hvT, hadj⟩
                  · exact ⟨hyT, hxy⟩
              rw [heq, Finset.card_insert_of_notMem (by simp [T'])]
            · rw [if_neg hadj, add_zero]
              congr 1; ext y; simp only [T', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hyT, hxy⟩
                exact ⟨⟨fun hyv => hadj (hyv ▸ hxy), hyT⟩, hxy⟩
              · rintro ⟨⟨_, hyT⟩, hxy⟩; exact ⟨hyT, hxy⟩
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x
          simp only [T', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hxT⟩, hxv⟩; exact ⟨hxT, hxv.symm⟩
          · rintro ⟨hxT, hvx⟩; exact ⟨⟨(G.ne_of_adj hvx).symm, hxT⟩, hvx.symm⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'ne
        have hT_sing : T = {v} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne'
            have : x ∈ T' := Finset.mem_erase.mpr ⟨hne', hx⟩
            rw [hT'ne] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact hvT
        subst hT_sing
        simp
  have := hind S.card S rfl Subset.rfl hne
  omega

private lemma smallCut_of_cut_lt4 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (Lfin : Finset (Fin 14)) (hlo : 3 ≤ Lfin.card) (hhi : Lfin.card ≤ 11)
    (hcut : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ Lfin ∧ p.2 ∉ Lfin ∧ G.Adj p.1 p.2).card < 4) :
    HasSmallCyclicCut G := by
  have hdeg_split : ∀ (S : Finset (Fin 14)),
      ∑ v ∈ S, (S.filter (G.Adj v)).card +
      (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card =
      3 * S.card := by
    intro S
    have h3 : 3 * S.card = ∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card := by
      have : ∀ v : Fin 14, (Finset.univ.filter (G.Adj v)).card = 3 := fun v => by
        simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg v
      simp [this, mul_comm]
    rw [h3]
    have hfib : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card =
        ∑ v ∈ S, ((Finset.univ \ S).filter (G.Adj v)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp ⊢
          exact ⟨hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
        · intro p1 hp1 p2 hp2 h2
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) h2
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
          exact ⟨(v, y), by simp [hv, hy.1, hy.2], rfl⟩
      · intro p hp; simp only [Finset.mem_filter] at hp; exact hp.2.1
    rw [hfib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hy : y ∈ S <;> simp [hy]
    · rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_filter, Finset.mem_sdiff] at hy1 hy2
      exact hy2.1.2 hy1.1
  have h1 := hdeg_split Lfin
  have hcyc1 := exists_cycle_of_deg_sum G Lfin (Finset.card_pos.mp (by omega)) (by omega)
  let Rfin := Finset.univ \ Lfin
  have hRcard : Rfin.card = 14 - Lfin.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hcutR : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ Rfin ∧ p.2 ∉ Rfin ∧ G.Adj p.1 p.2).card =
      (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ Lfin ∧ p.2 ∉ Lfin ∧ G.Adj p.1 p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [Rfin, hp.1, hp.2.1, hp.2.2.symm], rfl⟩
  have h2 := hdeg_split Rfin
  have hcyc2 := exists_cycle_of_deg_sum G Rfin (Finset.card_pos.mp (by omega)) (by omega)
  refine ⟨(Lfin : Set (Fin 14)), hcyc1, ?_, ?_⟩
  · rcases hcyc2 with ⟨a, p, hp, hsub⟩
    refine ⟨a, p, hp, fun x hx => ?_⟩
    have hxR := hsub hx
    simp only [Rfin, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe] at hxR
    exact hxR
  · let Sfin := Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ Lfin ∧ p.2 ∉ Lfin ∧ G.Adj p.1 p.2
    have hsub :
        ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ (Lfin : Set (Fin 14)) ∧ b ∉ (Lfin : Set (Fin 14)) ∧ G.Adj a b} : Set (Sym2 (Fin 14))) ⊆
        ((Sfin.image (fun p : Fin 14 × Fin 14 => s(p.1, p.2))) : Set (Sym2 (Fin 14))) := by
      rintro f ⟨a, b, rfl, ha, hb, hab⟩
      simp only [Finset.mem_coe, Finset.mem_image]
      have ha' : a ∈ Lfin := Finset.mem_coe.mp ha
      have hb' : b ∉ Lfin := fun h => hb (Finset.mem_coe.mpr h)
      exact ⟨(a, b), by simp [Sfin, ha', hb', hab], rfl⟩
    have hle : ({f : Sym2 (Fin 14) | ∃ a b, f = s(a, b) ∧ a ∈ (Lfin : Set (Fin 14)) ∧ b ∉ (Lfin : Set (Fin 14)) ∧ G.Adj a b} : Set (Sym2 (Fin 14))).ncard ≤ Sfin.card := by
      calc _ ≤ ((Sfin.image (fun p : Fin 14 × Fin 14 => s(p.1, p.2))) : Set (Sym2 (Fin 14))).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (Sfin.image (fun p : Fin 14 × Fin 14 => s(p.1, p.2))).card := Set.ncard_coe_finset _
        _ ≤ Sfin.card := Finset.card_image_le
    exact lt_of_le_of_lt hle hcut
/- ### Part 2: Finite certificate builders and kernel checks -/

private def pairsB : Fin 6 → Fin 14 × Fin 14
  | ⟨0, _⟩ => (10, 11)
  | ⟨1, _⟩ => (10, 12)
  | ⟨2, _⟩ => (10, 13)
  | ⟨3, _⟩ => (11, 12)
  | ⟨4, _⟩ => (11, 13)
  | ⟨5, _⟩ => (12, 13)

private def pairs4 : Fin 6 → Fin 14 × Fin 14
  | ⟨0, _⟩ => (6, 7)
  | ⟨1, _⟩ => (6, 8)
  | ⟨2, _⟩ => (6, 9)
  | ⟨3, _⟩ => (7, 8)
  | ⟨4, _⟩ => (7, 9)
  | ⟨5, _⟩ => (8, 9)

private def pairs5 : Fin 10 → Fin 14 × Fin 14
  | ⟨0, _⟩ => (5, 6)
  | ⟨1, _⟩ => (5, 7)
  | ⟨2, _⟩ => (5, 8)
  | ⟨3, _⟩ => (5, 9)
  | ⟨4, _⟩ => (6, 7)
  | ⟨5, _⟩ => (6, 8)
  | ⟨6, _⟩ => (6, 9)
  | ⟨7, _⟩ => (7, 8)
  | ⟨8, _⟩ => (7, 9)
  | ⟨9, _⟩ => (8, 9)

private def petEdge (i : Fin 15) : Fin 14 × Fin 14 :=
  match i.1 with
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4) | 4 => (4, 0)
  | 5 => (5, 7) | 6 => (7, 9) | 7 => (9, 6) | 8 => (6, 8) | 9 => (8, 5)
  | 10 => (0, 5) | 11 => (1, 6) | 12 => (2, 7) | 13 => (3, 8) | _ => (4, 9)

private def petDisj (i j : Fin 15) : Bool :=
  let (a, b) := petEdge i
  let (c, d) := petEdge j
  a != c && a != d && b != c && b != d

private def edgesPetInf (i j : Fin 15) (flip : Bool) : List (Fin 14 × Fin 14) :=
  let rem := (List.finRange 15).filterMap fun k => if k == i || k == j then none else some (petEdge k)
  let (a, b) := petEdge i
  let (c0, d0) := petEdge j
  let (c, d) := if flip then (d0, c0) else (c0, d0)
  rem ++ [(10, 11), (11, 12), (12, 13), (13, 10), (10, a), (11, b), (12, c), (13, d)]

private def baseG6 : List (Fin 14 × Fin 14) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13)]

private def cntB (r6 r7 r8 : Fin 6) (b : Fin 14) : Nat :=
  let f (p : Fin 6) : Nat := (if (pairsB p).1 == b then 1 else 0) + (if (pairsB p).2 == b then 1 else 0)
  f r6 + f r7 + f r8

private def validG6 (r6 r7 r8 : Fin 6) : Bool :=
  ([10, 11, 12, 13] : List (Fin 14)).all (fun b => let c := cntB r6 r7 r8 b; c == 1 || c == 2) &&
  (([10, 11, 12, 13] : List (Fin 14)).filter (fun b => cntB r6 r7 r8 b == 1)).length == 2

private def edgesG6 (r6 r7 r8 : Fin 6) : List (Fin 14 × Fin 14) :=
  let n9 := ([10, 11, 12, 13] : List (Fin 14)).filter (fun b => cntB r6 r7 r8 b == 1)
  baseG6 ++
  [(6, (pairsB r6).1), (6, (pairsB r6).2),
   (7, (pairsB r7).1), (7, (pairsB r7).2),
   (8, (pairsB r8).1), (8, (pairsB r8).2)] ++
  n9.map (fun b => (9, b))

private def base10 : List (Fin 14 × Fin 14) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9)]

private def isAdjList (es : List (Fin 14 × Fin 14)) (u v : Fin 14) : Bool :=
  es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def isGirth5CubicList (es : List (Fin 14 × Fin 14)) : Bool :=
  (es.length == 21) &&
  (List.finRange 14).all (fun u => ((List.finRange 14).filter (fun v => isAdjList es u v)).length == 3) &&
  es.all (fun e =>
    let u := e.1
    let v := e.2
    let nu := (List.finRange 14).filter (fun x => isAdjList es u x)
    let nv := (List.finRange 14).filter (fun y => isAdjList es v y)
    nu.all (fun x =>
      !isAdjList es v x &&
      (if x != v then nv.all (fun y => !(y != u && isAdjList es x y)) else true)))

private def edgesC0 (a : Fin 3) (p : Fin 6) : List (Fin 14 × Fin 14) :=
  let v12 : Fin 14 := ⟨7 + a.1, by omega⟩
  let n12 : List (Fin 14) := [6, v12]
  let n13 : List (Fin 14) := ([6, 7, 8, 9] : List (Fin 14)).filter (fun x => !(x == 6 || x == v12))
  let (q1, q2) := pairs4 p
  let n10 : List (Fin 14) := [q1, q2]
  let n11 : List (Fin 14) := ([6, 7, 8, 9] : List (Fin 14)).filter (fun x => !(x == q1 || x == q2))
  base10 ++ [(10,11),(5,12),(5,13)] ++
  n12.map (·, 12) ++ n13.map (·, 13) ++ n10.map (·, 10) ++ n11.map (·, 11)

private def w689 (i : Fin 3) : Fin 14 :=
  match i.1 with
  | 0 => 6 | 1 => 8 | _ => 9

private def edgesC1 (a b c d : Fin 3) : List (Fin 14 × Fin 14) :=
  let n11 := ([0, 1, 2] : List (Fin 3)).filter (· != c) |>.map w689
  let n13 := ([0, 1, 2] : List (Fin 3)).filter (· != d) |>.map w689
  base10 ++ [(5,7),(10,11),(12,13),(5,10),(7,12),(w689 a, 10),(w689 b, 12)] ++
  n11.map (·, 11) ++ n13.map (·, 13)

private def needC2 (w11 : Fin 5) (p10 p12 : Fin 10) (i : Fin 5) : Int :=
  let base : Int := match i.1 with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 2 | _ => 2
  let w : Fin 14 := ⟨5 + i.1, by omega⟩
  let d1 : Int := if i == w11 then 1 else 0
  let d2 : Int := (if (pairs5 p10).1 == w then 1 else 0) + (if (pairs5 p10).2 == w then 1 else 0)
  let d3 : Int := (if (pairs5 p12).1 == w then 1 else 0) + (if (pairs5 p12).2 == w then 1 else 0)
  base - d1 - d2 - d3

private def validC2 (w11 : Fin 5) (p10 p12 : Fin 10) : Bool :=
  (List.finRange 5).all (fun i => let r := needC2 w11 p10 p12 i; r == 0 || r == 1)

private def edgesC2 (w11 : Fin 5) (p10 p12 : Fin 10) : List (Fin 14 × Fin 14) :=
  let w11v : Fin 14 := ⟨5 + w11.1, by omega⟩
  let n13 : List (Fin 14) := (List.finRange 5).filterMap fun i =>
    if needC2 w11 p10 p12 i == 1 then some ⟨5 + i.1, by omega⟩ else none
  base10 ++ [(5,7),(10,11),(11,12),(w11v, 11),
    ((pairs5 p10).1, 10), ((pairs5 p10).2, 10),
    ((pairs5 p12).1, 12), ((pairs5 p12).2, 12)] ++ n13.map (·, 13)

private def needC3 (mode : Bool) (w11 w12 : Fin 5) (p10 : Fin 10) (i : Fin 5) : Int :=
  let base : Int :=
    if !mode then (match i.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | _ => 1)
    else (match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 1)
  let w : Fin 14 := ⟨5 + i.1, by omega⟩
  let d1 : Int := if i == w11 then 1 else 0
  let d2 : Int := if i == w12 then 1 else 0
  let d3 : Int := (if (pairs5 p10).1 == w then 1 else 0) + (if (pairs5 p10).2 == w then 1 else 0)
  base - d1 - d2 - d3

private def validC3 (mode : Bool) (w11 w12 : Fin 5) (p10 : Fin 10) : Bool :=
  (List.finRange 5).all (fun i => let r := needC3 mode w11 w12 p10 i; r == 0 || r == 1)

private def edgesC3 (mode : Bool) (w11 w12 : Fin 5) (p10 : Fin 10) : List (Fin 14 × Fin 14) :=
  let ew := if !mode then [(5,7),(7,9)] else [(5,7),(9,6)]
  let w11v : Fin 14 := ⟨5 + w11.1, by omega⟩
  let w12v : Fin 14 := ⟨5 + w12.1, by omega⟩
  let n13 : List (Fin 14) := (List.finRange 5).filterMap fun i =>
    if needC3 mode w11 w12 p10 i == 1 then some ⟨5 + i.1, by omega⟩ else none
  base10 ++ ew ++ [(10,11),(11,12),(12,13),(w11v, 11),(w12v, 12),
    ((pairs5 p10).1, 10), ((pairs5 p10).2, 10)] ++ n13.map (·, 13)
private def certG6 (r6 r7 r8 : Fin 6) : Nat :=
  match r6.1, r7.1, r8.1 with
  | 0, 0, 5 => 705869980260
  | 0, 1, 4 => 709290959460
  | 0, 1, 5 => 2303585231460
  | 0, 2, 3 => 2358545818212
  | 0, 2, 5 => 2355137421924
  | 0, 3, 2 => 709091205732
  | 0, 3, 5 => 2303784985188
  | 0, 4, 1 => 2358346064484
  | 0, 4, 5 => 2355337175652
  | 0, 5, 0 => 662584756836
  | 0, 5, 1 => 2355137421924
  | 0, 5, 2 => 2355137421924
  | 0, 5, 3 => 2355337175652
  | 0, 5, 4 => 2355337175652
  | 0, 5, 5 => 1693376858724
  | 1, 0, 4 => 705869980260
  | 1, 0, 5 => 709290959460
  | 1, 1, 4 => 709290959460
  | 1, 2, 3 => 2355137421924
  | 1, 2, 4 => 2355137421924
  | 1, 3, 2 => 2303786558052
  | 1, 3, 4 => 709292532324
  | 1, 4, 0 => 2307007783524
  | 1, 4, 1 => 2303799140964
  | 1, 4, 2 => 2355137421924
  | 1, 4, 3 => 2303797568100
  | 1, 4, 4 => 709279949412
  | 1, 4, 5 => 706071306852
  | 1, 5, 0 => 2303799140964
  | 1, 5, 4 => 706071306852
  | 2, 0, 3 => 2355124839012
  | 2, 0, 5 => 657738768996
  | 2, 1, 3 => 2355124839012
  | 2, 1, 4 => 2355124839012
  | 2, 2, 3 => 709278376548
  | 2, 3, 0 => 657752924772
  | 2, 3, 1 => 2355124839012
  | 2, 3, 2 => 2303786558052
  | 2, 3, 3 => 709292532324
  | 2, 3, 4 => 2303784985188
  | 2, 3, 5 => 654519116388
  | 2, 4, 1 => 2303799140964
  | 2, 4, 3 => 709279949412
  | 2, 5, 0 => 2303799140964
  | 2, 5, 3 => 706071306852
  | 3, 0, 2 => 2303786558052
  | 3, 0, 5 => 706071306852
  | 3, 1, 2 => 2303786558052
  | 3, 1, 4 => 2303784985188
  | 3, 2, 0 => 2358545818212
  | 3, 2, 1 => 2303799140964
  | 3, 2, 2 => 709278376548
  | 3, 2, 3 => 2303797568100
  | 3, 2, 4 => 2355135849060
  | 3, 2, 5 => 706071306852
  | 3, 3, 2 => 709292532324
  | 3, 4, 1 => 2355135849060
  | 3, 4, 2 => 709279949412
  | 3, 5, 0 => 2355337175652
  | 3, 5, 2 => 706071306852
  | 4, 0, 1 => 654531699300
  | 4, 0, 5 => 654519116388
  | 4, 1, 0 => 709290959460
  | 4, 1, 1 => 709290959460
  | 4, 1, 2 => 2303786558052
  | 4, 1, 3 => 2355123266148
  | 4, 1, 4 => 2303784985188
  | 4, 1, 5 => 654519116388
  | 4, 2, 1 => 2303799140964
  | 4, 2, 3 => 2303797568100
  | 4, 3, 1 => 709292532324
  | 4, 3, 2 => 2355123266148
  | 4, 4, 1 => 709279949412
  | 4, 5, 0 => 2355337175652
  | 4, 5, 1 => 706071306852
  | 5, 0, 0 => 654531699300
  | 5, 0, 1 => 709290959460
  | 5, 0, 2 => 709077049956
  | 5, 0, 3 => 706071306852
  | 5, 0, 4 => 705857397348
  | 5, 0, 5 => 1685323801188
  | 5, 1, 0 => 2303585231460
  | 5, 1, 4 => 705857397348
  | 5, 2, 0 => 2303799140964
  | 5, 2, 3 => 706071306852
  | 5, 3, 0 => 2355123266148
  | 5, 3, 2 => 705857397348
  | 5, 4, 0 => 2355337175652
  | 5, 4, 1 => 706071306852
  | 5, 5, 0 => 705885708708
  | _, _, _ => 0

private def certPetInf (i j : Fin 15) (flip : Bool) : Nat :=
  match i.1, j.1, flip with
  | 0, 2, false => 2581852619856
  | 0, 2, true => 2581855749264
  | 0, 3, false => 1812780704004
  | 0, 3, true => 2581848494340
  | 0, 5, false => 350218752324
  | 0, 5, true => 2581856797764
  | 0, 6, false => 350218765380
  | 0, 6, true => 350218752324
  | 0, 7, false => 350218752324
  | 0, 7, true => 696970003524
  | 0, 8, false => 696970003524
  | 0, 8, true => 350218752324
  | 0, 9, false => 2581856784708
  | 0, 9, true => 350218765380
  | 0, 12, false => 1812770923140
  | 0, 12, true => 2581856326212
  | 0, 13, false => 696969167940
  | 0, 13, true => 2581856391492
  | 0, 14, false => 696969143364
  | 0, 14, true => 1812754695204
  | 1, 3, false => 2581823113488
  | 1, 3, true => 1812754744848
  | 1, 4, false => 1812754744848
  | 1, 4, true => 2581823113488
  | 1, 5, false => 1119286346820
  | 1, 5, true => 1812787237188
  | 1, 6, false => 1812787237188
  | 1, 6, true => 1119286346820
  | 1, 7, false => 2235105166404
  | 1, 7, true => 1119286333764
  | 1, 8, false => 1119286333764
  | 1, 8, true => 2235105166404
  | 1, 9, false => 2581823038608
  | 1, 9, true => 1812754667664
  | 1, 10, false => 2581823038608
  | 1, 10, true => 1812754667664
  | 1, 13, false => 1812751325328
  | 1, 13, true => 2581822055568
  | 1, 14, false => 1812780828996
  | 1, 14, true => 2235104306244
  | 2, 4, false => 2581854753156
  | 2, 4, true => 2581838041668
  | 2, 5, false => 2581854818628
  | 2, 5, true => 350218765380
  | 2, 6, false => 350218765380
  | 2, 6, true => 2581854818628
  | 2, 7, false => 350218752324
  | 2, 7, true => 350218765380
  | 2, 8, false => 350218765380
  | 2, 8, true => 696966058308
  | 2, 9, false => 696966058308
  | 2, 9, true => 350218765380
  | 2, 10, false => 696966058308
  | 2, 10, true => 2581854701124
  | 2, 11, false => 696965960004
  | 2, 11, true => 2235069392532
  | 2, 14, false => 2581848147588
  | 2, 14, true => 2581848410436
  | 3, 5, false => 1119286346820
  | 3, 5, true => 1119286333764
  | 3, 6, false => 1119286333764
  | 3, 6, true => 1812755792964
  | 3, 7, false => 1812755792964
  | 3, 7, true => 1119286333764
  | 3, 8, false => 2235101221188
  | 3, 8, true => 1119286346820
  | 3, 9, false => 1119286346820
  | 3, 9, true => 2235101221188
  | 3, 10, false => 696930408804
  | 3, 10, true => 2235101221188
  | 3, 11, false => 1812755719236
  | 3, 11, true => 2235101122884
  | 3, 12, false => 1812755716164
  | 3, 12, true => 2581818906756
  | 4, 5, false => 696970187076
  | 4, 5, true => 350218765380
  | 4, 6, false => 2581823374404
  | 4, 6, true => 350218752324
  | 4, 7, false => 350218752324
  | 4, 7, true => 2581823374404
  | 4, 8, false => 350218765380
  | 4, 8, true => 350218752324
  | 4, 9, false => 350218752324
  | 4, 9, true => 696970200132
  | 4, 11, false => 1812751328388
  | 4, 11, true => 2581823300676
  | 4, 12, false => 696969872964
  | 4, 12, true => 2581823297604
  | 4, 13, false => 696970003524
  | 4, 13, true => 1812780566052
  | 5, 7, false => 696926180964
  | 5, 7, true => 2235071796804
  | 5, 8, false => 2581833779748
  | 5, 8, true => 1812783039780
  | 5, 11, false => 1812782941476
  | 5, 11, true => 2235071489604
  | 5, 13, false => 2581831371300
  | 5, 13, true => 1812780827940
  | 5, 14, false => 2235105035844
  | 5, 14, true => 696928061028
  | 6, 8, false => 2581850621220
  | 6, 8, true => 696932504964
  | 6, 9, false => 1812751585668
  | 6, 9, true => 1812755714628
  | 6, 10, false => 1812751585668
  | 6, 10, true => 1812755714628
  | 6, 11, false => 696932406660
  | 6, 11, true => 2581850522916
  | 6, 13, false => 1812755518020
  | 6, 13, true => 1812755714436
  | 7, 9, false => 2581823296068
  | 7, 9, true => 2581819167108
  | 7, 10, false => 2581823296068
  | 7, 10, true => 2581819167108
  | 7, 12, false => 2235063226980
  | 7, 12, true => 2235071486532
  | 7, 13, false => 2581823295876
  | 7, 13, true => 2581823099460
  | 8, 10, false => 1812782913828
  | 8, 10, true => 1812766139940
  | 8, 12, false => 696932394372
  | 8, 12, true => 696965940516
  | 8, 14, false => 1812764042532
  | 8, 14, true => 696953357700
  | 9, 11, false => 1812755419716
  | 9, 11, true => 2581819068804
  | 9, 12, false => 1812755407428
  | 9, 12, true => 2581819056516
  | 9, 14, false => 2235088520580
  | 9, 14, true => 696969925188
  | 10, 11, false => 1812755419716
  | 10, 11, true => 2581819068804
  | 10, 12, false => 1812755407428
  | 10, 12, true => 2581819056516
  | 10, 13, false => 2581847939364
  | 10, 13, true => 1812763584036
  | 10, 14, false => 2235088520580
  | 10, 14, true => 2235080140068
  | 11, 12, false => 2235100710180
  | 11, 12, true => 2235070257732
  | 11, 13, false => 2581823000964
  | 11, 13, true => 2581822214724
  | 11, 14, false => 2235088127364
  | 11, 14, true => 2581831230756
  | 12, 13, false => 2581822988676
  | 12, 13, true => 2581822202436
  | 12, 14, false => 2235103779396
  | 12, 14, true => 696935584356
  | 13, 14, false => 2235104301636
  | 13, 14, true => 1812754143780
  | _, _, _ => 0

private def certC0 (a : Fin 3) (p : Fin 6) : Nat :=
  match a.1, p.1 with
  | 0, 1 => 1126634268228
  | 0, 2 => 353338828356
  | 0, 3 => 1126432941636
  | 0, 4 => 353540154948
  | 1, 0 => 1126634268228
  | 1, 2 => 1177972549188
  | 1, 3 => 1177972549188
  | 1, 5 => 353540154948
  | 2, 0 => 1173165876804
  | 2, 1 => 1169944651332
  | 2, 4 => 1169944651332
  | 2, 5 => 1173165876804
  | _, _ => 0

private def certC1 (a b c d : Fin 3) : Nat :=
  match a.1, b.1, c.1, d.1 with
  | 0, 1, 0, 1 => 1255640573508
  | 0, 2, 0, 2 => 2551554615684
  | 1, 0, 1, 0 => 1255640573508
  | 1, 2, 1, 2 => 2551554615684
  | 2, 0, 2, 0 => 1256647141764
  | 2, 1, 2, 1 => 1256647141764
  | _, _, _, _ => 0

private def certC2 (w11 : Fin 5) (p10 p12 : Fin 10) : Nat :=
  match w11.1, p10.1, p12.1 with
  | 1, 2, 8 => 1688266189188
  | 1, 3, 7 => 2479907579460
  | 1, 7, 3 => 2500015072836
  | 1, 8, 2 => 1656079100292
  | 3, 0, 8 => 1684727245188
  | 3, 3, 4 => 2286634051140
  | 3, 4, 3 => 2294661948996
  | 3, 8, 0 => 1668633700740
  | 4, 0, 7 => 2479907579460
  | 4, 2, 4 => 2286634051140
  | 4, 4, 2 => 2294661948996
  | 4, 7, 0 => 2500015072836
  | _, _, _ => 0

private def certC3 (mode : Bool) (w11 w12 : Fin 5) (p10 : Fin 10) : Nat :=
  match mode, w11.1, w12.1, p10.1 with
  | true, 0, 1, 9 => 432252560964
  | true, 0, 4, 5 => 687620040996
  | true, 1, 0, 7 => 2499775997508
  | true, 1, 2, 2 => 2512711231044
  | true, 2, 1, 9 => 705855399492
  | true, 2, 4, 5 => 628445324868
  | true, 4, 0, 7 => 2233808267556
  | true, 4, 2, 2 => 1140871833156
  | _, _, _, _ => 0
set_option maxHeartbeats 800000 in
private lemma all_g6_ok :
    ∀ r6 r7 r8 : Fin 6, validG6 r6 r7 r8 = true →
      checkColList (edgesG6 r6 r7 r8) (certG6 r6 r7 r8) = true := by
  decide

set_option maxHeartbeats 800000 in
private lemma all_petInf_ok :
    ∀ (i j : Fin 15) (flip : Bool), i.1 < j.1 → petDisj i j = true →
      checkColList (edgesPetInf i j flip) (certPetInf i j flip) = true := by
  decide

set_option maxHeartbeats 800000 in
private lemma all_c0_ok :
    ∀ (a : Fin 3) (p : Fin 6), isGirth5CubicList (edgesC0 a p) = true →
      checkColList (edgesC0 a p) (certC0 a p) = true := by
  decide

set_option maxHeartbeats 800000 in
private lemma all_c1_ok :
    ∀ (a b c d : Fin 3), isGirth5CubicList (edgesC1 a b c d) = true →
      checkColList (edgesC1 a b c d) (certC1 a b c d) = true := by
  decide

set_option maxHeartbeats 1200000 in
private lemma all_c2_ok :
    ∀ (w11 : Fin 5) (p10 p12 : Fin 10), validC2 w11 p10 p12 = true →
      isGirth5CubicList (edgesC2 w11 p10 p12) = true →
      checkColList (edgesC2 w11 p10 p12) (certC2 w11 p10 p12) = true := by
  decide

set_option maxHeartbeats 1200000 in
private lemma all_c3_ok :
    ∀ (mode : Bool) (w11 w12 : Fin 5) (p10 : Fin 10), validC3 mode w11 w12 p10 = true →
      isGirth5CubicList (edgesC3 mode w11 w12 p10) = true →
      checkColList (edgesC3 mode w11 w12 p10) (certC3 mode w11 w12 p10) = true := by
  decide

private lemma isGirth5CubicList_of_graph (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (hno4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (es : List (Fin 14 × Fin 14)) (hlen : es.length = 21)
    (hiff : ∀ u v, G.Adj u v ↔ isAdjList es u v = true) :
    isGirth5CubicList es = true := by
  have hno3 : ∀ u v x : Fin 14, G.Adj u v → G.Adj u x → ¬ G.Adj v x := by
    intro u v x huv hux hvx
    have hne1 : u ≠ v := G.ne_of_adj huv
    have hne2 : u ≠ x := G.ne_of_adj hux
    have hne3 : v ≠ x := G.ne_of_adj hvx
    have hclq : G.IsNClique 3 ({u, v, x} : Finset (Fin 14)) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact hux
        · exact huv.symm
        · exact absurd rfl hab
        · exact hvx
        · exact hux.symm
        · exact hvx.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    exact htri _ hclq
  unfold isGirth5CubicList
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨⟨hlen, ?_⟩, ?_⟩
  · intro u
    have hlen_f : ((List.finRange 14).filter (fun v => isAdjList es u v)).length =
        (Finset.univ.filter (G.Adj u)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 14).filter _)]
      congr 1; ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ]
      exact (hiff u v).symm
    rw [hlen_f]
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg u
  · intro e he
    have huv : G.Adj e.1 e.2 := by
      rw [hiff]
      unfold isAdjList
      rw [List.any_eq_true]
      exact ⟨e, he, by simp⟩
    intro x hx
    simp only [List.mem_filter, List.mem_finRange, true_and] at hx
    have hux : G.Adj e.1 x := (hiff e.1 x).mpr hx
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · cases hvx : isAdjList es e.2 x
      · rfl
      · exact absurd ((hiff e.2 x).mpr hvx) (hno3 e.1 e.2 x huv hux)
    · by_cases hxv : (x != e.2) = true
      · rw [if_pos hxv, List.all_eq_true]
        simp only [bne_iff_ne] at hxv
        intro y hy
        simp only [List.mem_filter, List.mem_finRange, true_and] at hy
        have hvy : G.Adj e.2 y := (hiff e.2 y).mpr hy
        cases hcy : ((y != e.1) && isAdjList es x y)
        · simp
        · simp only [Bool.and_eq_true, bne_iff_ne] at hcy
          exfalso
          have hxy : G.Adj x y := (hiff x y).mpr hcy.2
          exact hno4 e.1 x y e.2 hcy.1.symm hxv hux hxy hvy.symm huv.symm
      · rw [if_neg hxv]

private lemma colorable_of_isAdjList_iff (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (es : List (Fin 14 × Fin 14)) (cert : Nat)
    (hiff : ∀ u v, G.Adj u v ↔ isAdjList es u v = true)
    (hchk : checkColList es cert = true) : ColorableG G := by
  apply colorable_of_checkColList G es cert _ hchk
  intro u v huv
  have h := (hiff u v).mp huv
  unfold isAdjList at h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b⟩, hmem, heq⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hmem
  · exact Or.inr hmem
/- ### Part 3: Bridgeless cubic multigraphs of order <= 10 -/

private structure CubicMulti (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  u : E → V
  v : E → V
  loopless : ∀ e, u e ≠ v e
  deg3 : ∀ x : V, (Finset.univ.filter fun e => u e = x ∨ v e = x).card = 3

private def CubicMulti.inc {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (x : V) (e : E) : Prop :=
  M.u e = x ∨ M.v e = x

private instance {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (x : V) : DecidablePred (M.inc x) :=
  fun e => inferInstanceAs (Decidable (M.u e = x ∨ M.v e = x))

private def CubicMulti.cutEdges {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => (M.u e ∈ S ∧ M.v e ∉ S) ∨ (M.v e ∈ S ∧ M.u e ∉ S)

private def CubicMulti.Bridgeless {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (M.cutEdges S).card

private def CubicMulti.Colorable3 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) : Prop :=
  ∃ c : E → Fin 3, ∀ x : V, ∀ e1 e2 : E, M.inc x e1 → M.inc x e2 → e1 ≠ e2 → c e1 ≠ c e2

private lemma fin3_perm_triple :
    ∀ a1 a2 a3 b1 b2 b3 : Fin 3,
      a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      ∃ σ : Fin 3 → Fin 3, (∀ x y, σ x = σ y → x = y) ∧ σ b1 = a1 ∧ σ b2 = a2 ∧ σ b3 = a3 := by
  intro a1 a2 a3 b1 b2 b3 ha12 ha13 ha23 hb12 hb13 hb23
  refine ⟨fun x => if x = b1 then a1 else if x = b2 then a2 else a3, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hfin : ∀ z : Fin 3, z = b1 ∨ z = b2 ∨ z = b3 := by
      intro z; fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases z <;> simp_all
    rcases hfin x with rfl | rfl | rfl <;> rcases hfin y with rfl | rfl | rfl <;>
      simp [hb12, hb13, hb23, hb12.symm, hb13.symm, hb23.symm] at hxy ⊢
    all_goals first | rfl | exact absurd hxy ha12 | exact absurd hxy ha13 | exact absurd hxy ha23 |
      exact absurd hxy.symm ha12 | exact absurd hxy.symm ha13 | exact absurd hxy.symm ha23
  · simp
  · simp [hb12.symm]
  · simp [hb13.symm, hb23.symm]

private lemma fin3_third (c1 c2 : Fin 3) (h : c1 ≠ c2) :
    ∃ c3 : Fin 3, c3 ≠ c1 ∧ c3 ≠ c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private lemma fin3_two_others (c : Fin 3) :
    ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma CubicMulti.sum_deg_eq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (S : Finset V) :
    3 * S.card =
      2 * (Finset.univ.filter fun e : E => M.u e ∈ S ∧ M.v e ∈ S).card + (M.cutEdges S).card := by
  have h1 : 3 * S.card = ∑ x ∈ S, (Finset.univ.filter fun e : E => M.u e = x ∨ M.v e = x).card := by
    simp [M.deg3, mul_comm]
  rw [h1]
  have h2 : ∀ x ∈ S, (Finset.univ.filter fun e : E => M.u e = x ∨ M.v e = x).card =
      ∑ e : E, (if M.u e = x then 1 else 0) + ∑ e : E, (if M.v e = x then 1 else 0) := by
    intro x _
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hu : M.u e = x
    · have hv : M.v e ≠ x := fun h => M.loopless e (hu.trans h.symm)
      simp [hu, hv]
    · by_cases hv : M.v e = x <;> simp [hu, hv]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := S)]
  rw [← Finset.sum_add_distrib]
  have h3 : ∀ e : E,
      (∑ x ∈ S, if M.u e = x then 1 else 0) + (∑ x ∈ S, if M.v e = x then 1 else 0) =
      (if M.u e ∈ S ∧ M.v e ∈ S then 2 else 0) +
      (if (M.u e ∈ S ∧ M.v e ∉ S) ∨ (M.v e ∈ S ∧ M.u e ∉ S) then 1 else 0) := by
    intro e
    have hu : (∑ x ∈ S, if M.u e = x then 1 else 0) = if M.u e ∈ S then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have hv : (∑ x ∈ S, if M.v e = x then 1 else 0) = if M.v e ∈ S then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hu, hv]
    by_cases h1 : M.u e ∈ S <;> by_cases h2 : M.v e ∈ S <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => h3 e), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  · simp [CubicMulti.cutEdges]

private lemma CubicMulti.card_even {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) : 2 * Fintype.card E = 3 * Fintype.card V := by
  have h := M.sum_deg_eq Finset.univ
  have hcut : M.cutEdges Finset.univ = ∅ := by ext e; simp [CubicMulti.cutEdges]
  have hall : (Finset.univ.filter fun e : E => M.u e ∈ (Finset.univ : Finset V) ∧ M.v e ∈ (Finset.univ : Finset V)) = Finset.univ := by
    ext e; simp
  rw [hcut, hall, Finset.card_empty, add_zero, Finset.card_univ, Finset.card_univ] at h
  omega

private lemma CubicMulti.cutEdges_compl {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (S : Finset V) :
    M.cutEdges (Finset.univ \ S) = M.cutEdges S := by
  ext e; simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
  tauto

private lemma CubicMulti.cutEdges_singleton {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (x : V) :
    (M.cutEdges {x}).card = 3 := by
  have h := M.sum_deg_eq {x}
  have hint : (Finset.univ.filter fun e : E => M.u e ∈ ({x} : Finset V) ∧ M.v e ∈ ({x} : Finset V)) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact M.loopless e (h1.trans h2.symm)
  rw [hint, Finset.card_empty, Finset.card_singleton] at h
  omega

private lemma CubicMulti.colorable_of_two_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (S : Finset V)
    (hSlo : 2 ≤ S.card) (hShi : S.card + 2 ≤ Fintype.card V)
    (hcut2 : (M.cutEdges S).card = 2)
    (hIH : ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card W < Fintype.card V → ∀ N : CubicMulti W F, N.Bridgeless → N.Colorable3) :
    M.Colorable3 := by
  obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2
  have he1_mem : e1 ∈ M.cutEdges S := by rw [hcut_eq]; simp
  have he2_mem : e2 ∈ M.cutEdges S := by rw [hcut_eq]; simp
  let inS (e : E) : V := if M.u e ∈ S then M.u e else M.v e
  let outS (e : E) : V := if M.u e ∈ S then M.v e else M.u e
  have hinS : ∀ e ∈ M.cutEdges S, inS e ∈ S ∧ outS e ∉ S ∧ M.inc (inS e) e ∧ M.inc (outS e) e := by
    intro e he
    simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨by simp [inS, hu], by simp [outS, hu, hv], Or.inl (by simp [inS, hu]), Or.inr (by simp [outS, hu])⟩
    · exact ⟨by simp [inS, hu, hv], by simp [outS, hu], Or.inr (by simp [inS, hu]), Or.inl (by simp [outS, hu])⟩
  have h1 := hinS e1 he1_mem
  have h2 := hinS e2 he2_mem
  have ha_ne : inS e1 ≠ inS e2 := by
    intro heq
    let S' := S.erase (inS e1)
    have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one h1.1
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hS'nu : S' ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    have hcutS' : (M.cutEdges S').card ≤ 1 := by
      have hsub : M.cutEdges S' ⊆ (Finset.univ.filter fun e => M.inc (inS e1) e) \ {e1, e2} := by
        intro e he
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S', Finset.mem_erase] at he ⊢
        have hinc_a : M.inc (inS e1) e := by
          by_contra hnot
          have he_cut : e ∈ M.cutEdges S := by
            simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases he with ⟨⟨hu1, hu2⟩, hv⟩ | ⟨⟨hv1, hv2⟩, hu⟩
            · exact Or.inl ⟨hu2, fun h => hv ⟨fun h' => hnot (Or.inr h'), h⟩⟩
            · exact Or.inr ⟨hv2, fun h => hu ⟨fun h' => hnot (Or.inl h'), h⟩⟩
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he_cut
          rcases he_cut with rfl | rfl
          · exact hnot h1.2.2.1
          · exact hnot (heq ▸ h2.2.2.1)
        refine ⟨hinc_a, ?_⟩
        rintro (he_eq | he_eq)
        · rw [he_eq] at he
          rcases he with ⟨⟨hu1, huS⟩, _⟩ | ⟨⟨hv1, hvS⟩, _⟩
          · exact hu1 (by dsimp only [inS]; rw [if_pos huS])
          · have : M.u e1 ∉ S := by
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1_mem
              rcases he1_mem with ⟨_, hv'⟩ | ⟨_, hu'⟩
              · exact absurd hvS hv'
              · exact hu'
            exact hv1 (by dsimp only [inS]; rw [if_neg this])
        · rw [he_eq] at he
          have he2_in : inS e2 = inS e1 := heq.symm
          rcases he with ⟨⟨hu1, hu2⟩, _⟩ | ⟨⟨hv1, hv2⟩, _⟩
          · have : M.u e2 = inS e2 := by dsimp only [inS]; rw [if_pos hu2]
            exact hu1 (this.trans he2_in)
          · have : M.v e2 = inS e2 := by
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he2_mem
              rcases he2_mem with ⟨_, hvS⟩ | ⟨_, huS⟩
              · exact absurd hv2 hvS
              · dsimp only [inS]; rw [if_neg huS]
            exact hv1 (this.trans he2_in)
      have hcard_le := Finset.card_le_card hsub
      have hinc3 : (Finset.univ.filter fun e => M.inc (inS e1) e).card = 3 := M.deg3 (inS e1)
      have hsub12 : ({e1, e2} : Finset E) ⊆ Finset.univ.filter fun e => M.inc (inS e1) e := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl
        · exact h1.2.2.1
        · exact heq ▸ h2.2.2.1
      rw [Finset.card_sdiff_of_subset hsub12, hinc3, Finset.card_pair he12] at hcard_le
      omega
    have := hB S' hS'ne hS'nu
    omega
  have hb_ne : outS e1 ≠ outS e2 := by
    intro heq
    let Sc := Finset.univ \ S
    have hSc_card : Sc.card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h1out : outS e1 ∈ Sc := by simp [Sc, h1.2.1]
    let S' := Sc.erase (outS e1)
    have hS'card : S'.card + 1 = Sc.card := Finset.card_erase_add_one h1out
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hS'nu : S' ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    have hcutS' : (M.cutEdges S').card ≤ 1 := by
      have hsub : M.cutEdges S' ⊆ (Finset.univ.filter fun e => M.inc (outS e1) e) \ {e1, e2} := by
        intro e he
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S', Finset.mem_erase, Sc] at he ⊢
        have hinc_b : M.inc (outS e1) e := by
          by_contra hnot
          have he_cut : e ∈ M.cutEdges S := by
            rw [← M.cutEdges_compl S]
            simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            rcases he with ⟨⟨_, huSc⟩, hv⟩ | ⟨⟨_, hvSc⟩, hu⟩
            · exact Or.inl ⟨huSc, fun h => hv ⟨fun h' => hnot (Or.inr h'), h⟩⟩
            · exact Or.inr ⟨hvSc, fun h => hu ⟨fun h' => hnot (Or.inl h'), h⟩⟩
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he_cut
          rcases he_cut with rfl | rfl
          · exact hnot h1.2.2.2
          · exact hnot (heq ▸ h2.2.2.2)
        refine ⟨hinc_b, ?_⟩
        rintro (he_eq | he_eq)
        · rw [he_eq] at he
          rcases he with ⟨⟨hu1, huSc⟩, _⟩ | ⟨⟨hv1, hvSc⟩, _⟩
          · exact hu1 (by dsimp only [outS]; rw [if_neg huSc])
          · have : M.u e1 ∈ S := by
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1_mem
              rcases he1_mem with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hvSc
            exact hv1 (by dsimp only [outS]; rw [if_pos this])
        · rw [he_eq] at he
          rcases he with ⟨⟨hu1, huSc⟩, _⟩ | ⟨⟨hv1, hvSc⟩, _⟩
          · exact hu1 ((by dsimp only [outS]; rw [if_neg huSc] : M.u e2 = outS e2).trans heq.symm)
          · have : M.u e2 ∈ S := by
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he2_mem
              rcases he2_mem with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hvSc
            exact hv1 ((by dsimp only [outS]; rw [if_pos this] : M.v e2 = outS e2).trans heq.symm)
      have hcard_le := Finset.card_le_card hsub
      have hinc3 : (Finset.univ.filter fun e => M.inc (outS e1) e).card = 3 := M.deg3 (outS e1)
      have hsub12 : ({e1, e2} : Finset E) ⊆ Finset.univ.filter fun e => M.inc (outS e1) e := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl
        · exact h1.2.2.2
        · exact heq ▸ h2.2.2.2
      rw [Finset.card_sdiff_of_subset hsub12, hinc3, Finset.card_pair he12] at hcard_le
      omega
    have := hB S' hS'ne hS'nu
    omega
  -- Build half-multigraph helper for any side P with 2 cut endpoints p1 ≠ p2!
  have mkHalf : ∀ (P : Finset V) (p1 p2 : V),
      P.card < Fintype.card V → M.cutEdges P = {e1, e2} →
      p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      M.inc p1 e1 → M.inc p2 e2 →
      (∀ e ∈ M.cutEdges P, (M.u e ∈ P → M.u e = (if e = e1 then p1 else p2)) ∧
                           (M.v e ∈ P → M.v e = (if e = e1 then p1 else p2))) →
      ∃ cP : Option {e : E // M.u e ∈ P ∧ M.v e ∈ P} → Fin 3,
        ∀ x : ↥P, ∀ f1 f2 : Option {e : E // M.u e ∈ P ∧ M.v e ∈ P},
          (match f1 with | none => x.1 = p1 ∨ x.1 = p2 | some e => M.u e.1 = x.1 ∨ M.v e.1 = x.1) →
          (match f2 with | none => x.1 = p1 ∨ x.1 = p2 | some e => M.u e.1 = x.1 ∨ M.v e.1 = x.1) →
          f1 ≠ f2 → cP f1 ≠ cP f2 := by
    intro P p1 p2 hPlt hPcut hp1 hp2 hp12 hinc1 hinc2 hcutEnd
    let EP := Option {e : E // M.u e ∈ P ∧ M.v e ∈ P}
    let uP : EP → ↥P := fun f => match f with
      | none => ⟨p1, hp1⟩
      | some e => ⟨M.u e.1, e.2.1⟩
    let vP : EP → ↥P := fun f => match f with
      | none => ⟨p2, hp2⟩
      | some e => ⟨M.v e.1, e.2.2⟩
    let MP : CubicMulti ↥P EP := {
      u := uP
      v := vP
      loopless := fun f => by
        cases f with
        | none => exact fun h => hp12 (congrArg Subtype.val h)
        | some e => exact fun h => M.loopless e.1 (congrArg Subtype.val h)
      deg3 := fun x => by
        have hbij : (Finset.univ.filter fun f : EP => uP f = x ∨ vP f = x).card =
            (Finset.univ.filter fun e : E => M.u e = x.1 ∨ M.v e = x.1).card := by
          refine Finset.card_bij
            (fun f _ => match f with
              | none => if x.1 = p1 then e1 else e2
              | some e => e.1) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            cases f with
            | none =>
              dsimp [uP, vP] at hf
              by_cases hx1 : x.1 = p1
              · simp [hx1]; exact hx1 ▸ hinc1
              · have hx2 : x.1 = p2 := by
                  rcases hf with h | h
                  · exact absurd (congrArg Subtype.val h).symm hx1
                  · exact (congrArg Subtype.val h).symm
                simp [hx1]; exact hx2 ▸ hinc2
            | some e =>
              dsimp [uP, vP] at hf
              rcases hf with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (congrArg Subtype.val h)
          · intro f1 hf1 f2 hf2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
            cases f1 with
            | none =>
              cases f2 with
              | none => rfl
              | some e =>
                exfalso
                have he_cut : e.1 ∈ M.cutEdges P := by
                  rw [hPcut]; by_cases hx1 : x.1 = p1 <;> simp [hx1] at heq <;> simp [heq.symm]
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_cut
                rcases he_cut with ⟨_, hv⟩ | ⟨_, hu⟩
                · exact hv e.2.2
                · exact hu e.2.1
            | some e =>
              cases f2 with
              | none =>
                exfalso
                have he_cut : e.1 ∈ M.cutEdges P := by
                  rw [hPcut]; by_cases hx1 : x.1 = p1 <;> simp [hx1] at heq <;> simp [heq]
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_cut
                rcases he_cut with ⟨_, hv⟩ | ⟨_, hu⟩
                · exact hv e.2.2
                · exact hu e.2.1
              | some e' => exact congrArg some (Subtype.ext heq)
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            by_cases hboth : M.u e ∈ P ∧ M.v e ∈ P
            · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP, vP]
              rcases he with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (Subtype.ext h)
            · have he_cut : e ∈ M.cutEdges P := by
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he with h | h
                · exact Or.inl ⟨h ▸ x.2, fun hv => hboth ⟨h ▸ x.2, hv⟩⟩
                · exact Or.inr ⟨h ▸ x.2, fun hu => hboth ⟨hu, h ▸ x.2⟩⟩
              have he12' : e = e1 ∨ e = e2 := by
                rw [hPcut, Finset.mem_insert, Finset.mem_singleton] at he_cut; exact he_cut
              have hx_end : x.1 = (if e = e1 then p1 else p2) := by
                have hce := hcutEnd e he_cut
                rcases he with h | h
                · rw [← h]; exact hce.1 (h ▸ x.2)
                · rw [← h]; exact hce.2 (h ▸ x.2)
              refine ⟨none, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP, vP]
                rcases he12' with rfl | rfl
                · simp at hx_end; exact Or.inl (Subtype.ext hx_end.symm)
                · simp [he12.symm] at hx_end; exact Or.inr (Subtype.ext hx_end.symm)
              · rcases he12' with rfl | rfl
                · simp at hx_end; simp [hx_end]
                · simp [he12.symm] at hx_end; simp [hx_end, hp12.symm]
        rw [hbij]; exact M.deg3 x.1
    }
    have hMP_B : MP.Bridgeless := by
      intro T0 hT0ne hT0nu
      -- Choose T ∈ {T0, univ \ T0} so that NOT both p1, p2 are in T!
      have hswap : ∃ T : Finset ↥P, T.Nonempty ∧ T ≠ Finset.univ ∧
          (MP.cutEdges T).card = (MP.cutEdges T0).card ∧
          ¬ (⟨p1, hp1⟩ ∈ T ∧ ⟨p2, hp2⟩ ∈ T) := by
        by_cases hboth : ⟨p1, hp1⟩ ∈ T0 ∧ ⟨p2, hp2⟩ ∈ T0
        · refine ⟨Finset.univ \ T0, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sdiff_nonempty]; intro h; exact hT0nu (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
          · intro h; obtain ⟨x, hx⟩ := hT0ne
            have : x ∈ Finset.univ \ T0 := h.symm ▸ Finset.mem_univ x
            exact (Finset.mem_sdiff.mp this).2 hx
          · rw [MP.cutEdges_compl]
          · rintro ⟨h1, _⟩; exact (Finset.mem_sdiff.mp h1).2 hboth.1
        · exact ⟨T0, hT0ne, hT0nu, rfl, hboth⟩
      rcases hswap with ⟨T, hTne, hTnu, hTcard, hnotBoth⟩
      rw [← hTcard]
      let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT'sub : T' ⊆ P := by
        intro x hx; simp only [T', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        rcases hx with ⟨y, _, rfl⟩; exact y.2
      have hT'ne : T'.Nonempty := hTne.map
      have hT'nu : T' ≠ Finset.univ := by
        intro h; have := congrArg Finset.card h; rw [Finset.card_univ] at this
        have hle := Finset.card_le_card hT'sub; omega
      have hmemT' : ∀ (y : ↥P), y ∈ T ↔ y.1 ∈ T' := fun y => by
        simp only [T', Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ => by rwa [Subtype.ext hzy] at hz⟩
      have hnotBoth' : ¬ (p1 ∈ T' ∧ p2 ∈ T') := by
        rintro ⟨h1t, h2t⟩
        exact hnotBoth ⟨(hmemT' ⟨p1, hp1⟩).mpr h1t, (hmemT' ⟨p2, hp2⟩).mpr h2t⟩
      have hcut_eq' : (MP.cutEdges T).card = (M.cutEdges T').card := by
        refine Finset.card_bij
          (fun f _ => match f with
            | none => if p1 ∈ T' then e1 else e2
            | some e => e.1) ?_ ?_ ?_
        · intro f hf
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          cases f with
          | none =>
            dsimp [MP, uP, vP] at hf
            rw [hmemT' ⟨p1, hp1⟩, hmemT' ⟨p2, hp2⟩] at hf
            rcases hf with ⟨h1t, _⟩ | ⟨h2t, h1nt⟩
            · rw [if_pos h1t]
              have he1P : e1 ∈ M.cutEdges P := by rw [hPcut]; simp
              have hce := hcutEnd e1 he1P
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1P
              rcases he1P with ⟨huP, hvP⟩ | ⟨hvP, huP⟩
              · have : M.u e1 = p1 := by simpa using hce.1 huP
                exact Or.inl ⟨this ▸ h1t, fun h => hvP (hT'sub h)⟩
              · have : M.v e1 = p1 := by simpa using hce.2 hvP
                exact Or.inr ⟨this ▸ h1t, fun h => huP (hT'sub h)⟩
            · rw [if_neg h1nt]
              have he2P : e2 ∈ M.cutEdges P := by rw [hPcut]; simp
              have hce := hcutEnd e2 he2P
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he2P
              rcases he2P with ⟨huP, hvP⟩ | ⟨hvP, huP⟩
              · have : M.u e2 = p2 := by simpa [he12.symm] using hce.1 huP
                exact Or.inl ⟨this ▸ h2t, fun h => hvP (hT'sub h)⟩
              · have : M.v e2 = p2 := by simpa [he12.symm] using hce.2 hvP
                exact Or.inr ⟨this ▸ h2t, fun h => huP (hT'sub h)⟩
          | some e =>
            dsimp [MP, uP, vP] at hf
            rwa [hmemT' ⟨M.u e.1, e.2.1⟩, hmemT' ⟨M.v e.1, e.2.2⟩] at hf
        · intro f1 _ f2 _ heq
          cases f1 with
          | none =>
            cases f2 with
            | none => rfl
            | some e =>
              exfalso
              have heP : e.1 ∈ M.cutEdges P := by
                rw [hPcut]; by_cases h : p1 ∈ T' <;> simp [h] at heq <;> simp [heq.symm]
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heP
              rcases heP with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv e.2.2
              · exact hu e.2.1
          | some e =>
            cases f2 with
            | none =>
              exfalso
              have heP : e.1 ∈ M.cutEdges P := by
                rw [hPcut]; by_cases h : p1 ∈ T' <;> simp [h] at heq <;> simp [heq]
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heP
              rcases heP with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv e.2.2
              · exact hu e.2.1
            | some e' => exact congrArg some (Subtype.ext heq)
        · intro e he
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          by_cases hboth : M.u e ∈ P ∧ M.v e ∈ P
          · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
            simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MP, uP, vP]
            rwa [hmemT' ⟨M.u e, hboth.1⟩, hmemT' ⟨M.v e, hboth.2⟩]
          · have heP : e ∈ M.cutEdges P := by
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases he with ⟨huT', _⟩ | ⟨hvT', _⟩
              · exact Or.inl ⟨hT'sub huT', fun hvP => hboth ⟨hT'sub huT', hvP⟩⟩
              · exact Or.inr ⟨hT'sub hvT', fun huP => hboth ⟨huP, hT'sub hvT'⟩⟩
            have hce := hcutEnd e heP
            have he12' : e = e1 ∨ e = e2 := by rw [hPcut, Finset.mem_insert, Finset.mem_singleton] at heP; exact heP
            rcases he12' with h | h
            · rw [h] at he hce ⊢
              have hp1in : p1 ∈ T' := by
                rcases he with ⟨huT', _⟩ | ⟨hvT', _⟩
                · have : M.u e1 = p1 := by simpa using hce.1 (hT'sub huT')
                  exact this ▸ huT'
                · have : M.v e1 = p1 := by simpa using hce.2 (hT'sub hvT')
                  exact this ▸ hvT'
              have hp2out : p2 ∉ T' := fun h2t => hnotBoth' ⟨hp1in, h2t⟩
              refine ⟨none, ?_, by simp [hp1in]⟩
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MP, uP, vP,
                hmemT' ⟨p1, hp1⟩, hmemT' ⟨p2, hp2⟩]
              exact Or.inl ⟨hp1in, hp2out⟩
            · rw [h] at he hce ⊢
              have hp2in : p2 ∈ T' := by
                rcases he with ⟨huT', _⟩ | ⟨hvT', _⟩
                · have : M.u e2 = p2 := by simpa [he12.symm] using hce.1 (hT'sub huT')
                  exact this ▸ huT'
                · have : M.v e2 = p2 := by simpa [he12.symm] using hce.2 (hT'sub hvT')
                  exact this ▸ hvT'
              have hp1out : p1 ∉ T' := fun h1t => hnotBoth' ⟨h1t, hp2in⟩
              refine ⟨none, ?_, by simp [hp1out]⟩
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MP, uP, vP,
                hmemT' ⟨p1, hp1⟩, hmemT' ⟨p2, hp2⟩]
              exact Or.inr ⟨hp2in, hp1out⟩
      exact hcut_eq' ▸ hB T' hT'ne hT'nu
    obtain ⟨cP, hcP⟩ := hIH ↥P EP (by rw [Fintype.card_coe]; exact hPlt) MP hMP_B
    refine ⟨cP, ?_⟩
    intro x f1 f2 hf1 hf2 hne
    apply hcP x f1 f2
    · cases f1 with
      | none =>
        rcases hf1 with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext h.symm)
      | some e =>
        rcases hf1 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
    · cases f2 with
      | none =>
        rcases hf2 with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext h.symm)
      | some e =>
        rcases hf2 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
    · exact hne
  let Sc := Finset.univ \ S
  have hSc_card : Sc.card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨cS, hcS⟩ := mkHalf S (inS e1) (inS e2) (by omega) hcut_eq h1.1 h2.1 ha_ne h1.2.2.1 h2.2.2.1 (by
    intro e he
    have he12' : e = e1 ∨ e = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he; exact he
    rcases he12' with rfl | rfl
    · exact ⟨fun hu => by simp [inS, hu], fun hv => by
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · exact absurd hv hv'
        · simp [inS, hu']⟩
    · exact ⟨fun hu => by simp [he12.symm, inS, hu], fun hv => by
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · exact absurd hv hv'
        · simp [he12.symm, inS, hu']⟩)
  obtain ⟨cSc, hcSc⟩ := mkHalf Sc (outS e1) (outS e2) (by omega) (by rw [M.cutEdges_compl, hcut_eq])
    (by simp [Sc, h1.2.1]) (by simp [Sc, h2.2.1]) hb_ne h1.2.2.2 h2.2.2.2 (by
    intro e he
    rw [M.cutEdges_compl] at he
    have he12' : e = e1 ∨ e = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he; exact he
    rcases he12' with rfl | rfl
    · exact ⟨fun hu => by simp [Sc] at hu; simp [outS, hu], fun hv => by
        simp [Sc] at hv
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨huS, _⟩ | ⟨hvS, _⟩
        · simp [outS, huS]
        · exact absurd hvS hv⟩
    · exact ⟨fun hu => by simp [Sc] at hu; simp [he12.symm, outS, hu], fun hv => by
        simp [Sc] at hv
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨huS, _⟩ | ⟨hvS, _⟩
        · simp [he12.symm, outS, huS]
        · exact absurd hvS hv⟩)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (cSc none) (cS none)
  let c : E → Fin 3 := fun e =>
    if h : M.u e ∈ S ∧ M.v e ∈ S then cS (some ⟨e, h⟩)
    else if h' : M.u e ∈ Sc ∧ M.v e ∈ Sc then σ (cSc (some ⟨e, h'⟩))
    else cS none
  refine ⟨c, ?_⟩
  intro x f1 f2 hf1 hf2 hne
  by_cases hxS : x ∈ S
  · have hf_val : ∀ f : E, M.inc x f →
        (∃ h : M.u f ∈ S ∧ M.v f ∈ S, c f = cS (some ⟨f, h⟩)) ∨
        (f ∈ M.cutEdges S ∧ c f = cS none ∧ (x = inS e1 ∨ x = inS e2)) := by
      intro f hf
      by_cases hboth : M.u f ∈ S ∧ M.v f ∈ S
      · exact Or.inl ⟨hboth, by simp [c, hboth]⟩
      · have hnotSc : ¬ (M.u f ∈ Sc ∧ M.v f ∈ Sc) := by
          rintro ⟨hu, hv⟩; simp [Sc] at hu hv
          rcases hf with rfl | rfl <;> contradiction
        have hcutf : f ∈ M.cutEdges S := by
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hf with rfl | rfl
          · exact Or.inl ⟨hxS, fun hv => hboth ⟨hxS, hv⟩⟩
          · exact Or.inr ⟨hxS, fun hu => hboth ⟨hu, hxS⟩⟩
        have hfe12 : f = e1 ∨ f = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hcutf; exact hcutf
        have hx_in : x = inS e1 ∨ x = inS e2 := by
          rcases hfe12 with rfl | rfl
          · left; rcases hf with rfl | rfl
            · simp [inS, hxS]
            · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hcutf
              rcases hcutf with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact absurd hxS hv
              · simp [inS, hu]
          · right; rcases hf with rfl | rfl
            · simp [inS, hxS]
            · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hcutf
              rcases hcutf with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact absurd hxS hv
              · simp [inS, hu]
        exact Or.inr ⟨hcutf, by simp [c, hboth, hnotSc], hx_in⟩
    rcases hf_val f1 hf1 with ⟨h1b, hc1⟩ | ⟨h1c, hc1, hx1⟩ <;>
    rcases hf_val f2 hf2 with ⟨h2b, hc2⟩ | ⟨h2c, hc2, hx2⟩
    · rw [hc1, hc2]; exact hcS ⟨x, hxS⟩ (some ⟨f1, h1b⟩) (some ⟨f2, h2b⟩) hf1 hf2 (fun h => hne (by simpa using h))
    · rw [hc1, hc2]; exact hcS ⟨x, hxS⟩ (some ⟨f1, h1b⟩) none hf1 hx2 (by simp)
    · rw [hc1, hc2]; exact hcS ⟨x, hxS⟩ none (some ⟨f2, h2b⟩) hx1 hf2 (by simp)
    · exfalso
      have h1e : f1 = e1 ∨ f1 = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h1c; exact h1c
      have h2e : f2 = e1 ∨ f2 = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h2c; exact h2c
      have hxe1 : M.inc x e1 → x = inS e1 := fun hi => by
        rcases hi with rfl | rfl
        · simp [inS, hxS]
        · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1_mem
          rcases he1_mem with ⟨_, hv⟩ | ⟨_, hu⟩
          · exact absurd hxS hv
          · simp [inS, hu]
      have hxe2 : M.inc x e2 → x = inS e2 := fun hi => by
        rcases hi with rfl | rfl
        · simp [inS, hxS]
        · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he2_mem
          rcases he2_mem with ⟨_, hv⟩ | ⟨_, hu⟩
          · exact absurd hxS hv
          · simp [inS, hu]
      rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl
      · exact hne rfl
      · exact ha_ne ((hxe1 hf1).symm.trans (hxe2 hf2))
      · exact ha_ne ((hxe1 hf2).symm.trans (hxe2 hf1))
      · exact hne rfl
  · have hxSc : x ∈ Sc := by simp [Sc, hxS]
    have hf_val : ∀ f : E, M.inc x f →
        (∃ h : M.u f ∈ Sc ∧ M.v f ∈ Sc, c f = σ (cSc (some ⟨f, h⟩))) ∨
        (f ∈ M.cutEdges S ∧ c f = σ (cSc none) ∧ (x = outS e1 ∨ x = outS e2)) := by
      intro f hf
      have hnotS : ¬ (M.u f ∈ S ∧ M.v f ∈ S) := by
        rintro ⟨hu, hv⟩; rcases hf with rfl | rfl <;> contradiction
      by_cases hboth : M.u f ∈ Sc ∧ M.v f ∈ Sc
      · exact Or.inl ⟨hboth, by simp [c, hnotS, hboth]⟩
      · have hcutf : f ∈ M.cutEdges S := by
          rw [← M.cutEdges_compl S]
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hf with rfl | rfl
          · exact Or.inl ⟨hxSc, fun hv => hboth ⟨hxSc, hv⟩⟩
          · exact Or.inr ⟨hxSc, fun hu => hboth ⟨hu, hxSc⟩⟩
        have hfe12 : f = e1 ∨ f = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hcutf; exact hcutf
        have hx_out : x = outS e1 ∨ x = outS e2 := by
          rcases hfe12 with rfl | rfl
          · left; rcases hf with rfl | rfl
            · simp [outS, hxS]
            · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hcutf
              rcases hcutf with ⟨hu, _⟩ | ⟨hv, _⟩
              · simp [outS, hu]
              · exact absurd hv hxS
          · right; rcases hf with rfl | rfl
            · simp [outS, hxS]
            · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hcutf
              rcases hcutf with ⟨hu, _⟩ | ⟨hv, _⟩
              · simp [outS, hu]
              · exact absurd hv hxS
        exact Or.inr ⟨hcutf, by simp [c, hnotS, hboth, σ], hx_out⟩
    rcases hf_val f1 hf1 with ⟨h1b, hc1⟩ | ⟨h1c, hc1, hx1⟩ <;>
    rcases hf_val f2 hf2 with ⟨h2b, hc2⟩ | ⟨h2c, hc2, hx2⟩
    · rw [hc1, hc2]; exact fun h => hcSc ⟨x, hxSc⟩ (some ⟨f1, h1b⟩) (some ⟨f2, h2b⟩) hf1 hf2 (fun h' => hne (by simpa using h')) (σ.injective h)
    · rw [hc1, hc2]; exact fun h => hcSc ⟨x, hxSc⟩ (some ⟨f1, h1b⟩) none hf1 hx2 (by simp) (σ.injective h)
    · rw [hc1, hc2]; exact fun h => hcSc ⟨x, hxSc⟩ none (some ⟨f2, h2b⟩) hx1 hf2 (by simp) (σ.injective h)
    · exfalso
      have h1e : f1 = e1 ∨ f1 = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h1c; exact h1c
      have h2e : f2 = e1 ∨ f2 = e2 := by rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h2c; exact h2c
      have hxe1 : M.inc x e1 → x = outS e1 := fun hi => by
        rcases hi with rfl | rfl
        · simp [outS, hxS]
        · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1_mem
          rcases he1_mem with ⟨hu, _⟩ | ⟨hv, _⟩
          · simp [outS, hu]
          · exact absurd hv hxS
      have hxe2 : M.inc x e2 → x = outS e2 := fun hi => by
        rcases hi with rfl | rfl
        · simp [outS, hxS]
        · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he2_mem
          rcases he2_mem with ⟨hu, _⟩ | ⟨hv, _⟩
          · simp [outS, hu]
          · exact absurd hv hxS
      rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl
      · exact hne rfl
      · exact hb_ne ((hxe1 hf1).symm.trans (hxe2 hf2))
      · exact hb_ne ((hxe1 hf2).symm.trans (hxe2 hf1))
      · exact hne rfl

private lemma CubicMulti.colorable_of_three_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (S : Finset V)
    (hSlo : 3 ≤ S.card) (hShi : S.card + 3 ≤ Fintype.card V)
    (hcut3 : (M.cutEdges S).card = 3)
    (hIH : ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card W < Fintype.card V → ∀ N : CubicMulti W F, N.Bridgeless → N.Colorable3) :
    M.Colorable3 := by
  obtain ⟨e1, e2, e3, he12, he13, he23, hcut_eq⟩ := Finset.card_eq_three.mp hcut3
  have mkHalf3 : ∀ (P : Finset V), P.card + 1 < Fintype.card V → (M.cutEdges P).card = 3 →
      ∃ cP : {e : E // M.u e ∈ P ∨ M.v e ∈ P} → Fin 3,
        (∀ x ∈ P, ∀ f1 f2 : {e : E // M.u e ∈ P ∨ M.v e ∈ P},
          M.inc x f1.1 → M.inc x f2.1 → f1 ≠ f2 → cP f1 ≠ cP f2) ∧
        (∀ f1 f2 : {e : E // M.u e ∈ P ∨ M.v e ∈ P},
          f1.1 ∈ M.cutEdges P → f2.1 ∈ M.cutEdges P → f1 ≠ f2 → cP f1 ≠ cP f2) := by
    intro P hPlt hPcut
    let EP := {e : E // M.u e ∈ P ∨ M.v e ∈ P}
    let uP : EP → Option ↥P := fun e => if h : M.u e.1 ∈ P then some ⟨M.u e.1, h⟩ else none
    let vP : EP → Option ↥P := fun e => if h : M.v e.1 ∈ P then some ⟨M.v e.1, h⟩ else none
    let MP : CubicMulti (Option ↥P) EP := {
      u := uP
      v := vP
      loopless := fun e => by
        dsimp [uP, vP]
        by_cases hu : M.u e.1 ∈ P <;> by_cases hv : M.v e.1 ∈ P
        · simp [hu, hv]; intro h; exact M.loopless e.1 h
        · simp [hu, hv]
        · simp [hu, hv]
        · exfalso; rcases e.2 with h | h <;> contradiction
      deg3 := fun ox => by
        cases ox with
        | none =>
          have hbij : (Finset.univ.filter fun e : EP => uP e = none ∨ vP e = none).card = (M.cutEdges P).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP, vP, CubicMulti.cutEdges] at he ⊢
              rcases he with hu | hv
              · have huP : M.u e.1 ∉ P := by by_contra h; simp [h] at hu
                exact Or.inr ⟨e.2.resolve_left huP, huP⟩
              · have hvP : M.v e.1 ∉ P := by by_contra h; simp [h] at hv
                exact Or.inl ⟨e.2.resolve_right hvP, hvP⟩
            · intro e1 _ e2 _ h; exact Subtype.ext h
            · intro e he
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with ⟨huP, hvP⟩ | ⟨hvP, huP⟩
              · exact ⟨⟨e, Or.inl huP⟩, by simp [uP, vP, huP, hvP], rfl⟩
              · exact ⟨⟨e, Or.inr hvP⟩, by simp [uP, vP, huP, hvP], rfl⟩
          rw [hbij, hPcut]
        | some x =>
          have hbij : (Finset.univ.filter fun e : EP => uP e = some x ∨ vP e = some x).card =
              (Finset.univ.filter fun e : E => M.u e = x.1 ∨ M.v e = x.1).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP, vP] at he ⊢
              rcases he with hu | hv
              · by_cases h : M.u e.1 ∈ P
                · simp [h] at hu; exact Or.inl (congrArg Subtype.val hu)
                · simp [h] at hu
              · by_cases h : M.v e.1 ∈ P
                · simp [h] at hv; exact Or.inr (congrArg Subtype.val hv)
                · simp [h] at hv
            · intro e1 _ e2 _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with hu | hv
              · exact ⟨⟨e, Or.inl (hu ▸ x.2)⟩, by simp [uP, hu, x.2], rfl⟩
              · exact ⟨⟨e, Or.inr (hv ▸ x.2)⟩, by simp [vP, hv, x.2], rfl⟩
          rw [hbij]; exact M.deg3 x.1
    }
    have hMP_B : MP.Bridgeless := by
      intro T0 hT0ne hT0nu
      have hswap : ∃ T : Finset (Option ↥P), T.Nonempty ∧ T ≠ Finset.univ ∧
          (MP.cutEdges T).card = (MP.cutEdges T0).card ∧ none ∉ T := by
        by_cases hn : none ∈ T0
        · refine ⟨Finset.univ \ T0, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sdiff_nonempty]; intro h; exact hT0nu (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
          · intro h; obtain ⟨x, hx⟩ := hT0ne
            have : x ∈ Finset.univ \ T0 := h.symm ▸ Finset.mem_univ x
            exact (Finset.mem_sdiff.mp this).2 hx
          · rw [MP.cutEdges_compl]
          · intro h; exact (Finset.mem_sdiff.mp h).2 hn
        · exact ⟨T0, hT0ne, hT0nu, rfl, hn⟩
      rcases hswap with ⟨T, hTne, hTnu, hTcard, hnone⟩
      rw [← hTcard]
      let T' : Finset V := Finset.univ.filter fun v : V => ∃ hv : v ∈ P, some ⟨v, hv⟩ ∈ T
      have hT'sub : T' ⊆ P := by
        intro v hv; simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv.1
      have hT'ne : T'.Nonempty := by
        obtain ⟨ox, hox⟩ := hTne
        cases ox with
        | none => exact absurd hox hnone
        | some x => exact ⟨x.1, by simp [T', x.2, hox]⟩
      have hT'nu : T' ≠ Finset.univ := by
        intro h; have := congrArg Finset.card h; rw [Finset.card_univ] at this
        have hle := Finset.card_le_card hT'sub; omega
      have hmemT : ∀ (e : EP), (uP e ∈ T ↔ M.u e.1 ∈ T') ∧ (vP e ∈ T ↔ M.v e.1 ∈ T') := by
        intro e
        constructor
        · dsimp [uP]; by_cases h : M.u e.1 ∈ P
          · simp [h, T']
          · simp [h, hnone, T']
        · dsimp [vP]; by_cases h : M.v e.1 ∈ P
          · simp [h, T']
          · simp [h, hnone, T']
      have hbij : (MP.cutEdges T).card = (M.cutEdges T').card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MP] at he ⊢
          rw [(hmemT e).1, (hmemT e).2] at he; exact he
        · intro e1 _ e2 _ h; exact Subtype.ext h
        · intro e he
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have heP : M.u e ∈ P ∨ M.v e ∈ P := by
            rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
            · exact Or.inl (hT'sub hu)
            · exact Or.inr (hT'sub hv)
          refine ⟨⟨e, heP⟩, ?_, rfl⟩
          simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MP]
          rw [(hmemT ⟨e, heP⟩).1, (hmemT ⟨e, heP⟩).2]; exact he
      rw [hbij]; exact hB T' hT'ne hT'nu
    have hcard : Fintype.card (Option ↥P) < Fintype.card V := by
      rw [Fintype.card_option, Fintype.card_coe]; omega
    obtain ⟨cP, hcP⟩ := hIH (Option ↥P) EP hcard MP hMP_B
    refine ⟨cP, ?_, ?_⟩
    · intro x hxP f1 f2 hf1 hf2 hne
      apply hcP (some ⟨x, hxP⟩) f1 f2
      · rcases hf1 with h | h
        · exact Or.inl (by dsimp [MP, uP]; simp [h, hxP])
        · exact Or.inr (by dsimp [MP, vP]; simp [h, hxP])
      · rcases hf2 with h | h
        · exact Or.inl (by dsimp [MP, uP]; simp [h, hxP])
        · exact Or.inr (by dsimp [MP, vP]; simp [h, hxP])
      · exact hne
    · intro f1 f2 hf1 hf2 hne
      apply hcP none f1 f2
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hf1
        rcases hf1 with ⟨_, hv⟩ | ⟨_, hu⟩
        · exact Or.inr (by dsimp [MP, vP]; simp [hv])
        · exact Or.inl (by dsimp [MP, uP]; simp [hu])
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hf2
        rcases hf2 with ⟨_, hv⟩ | ⟨_, hu⟩
        · exact Or.inr (by dsimp [MP, vP]; simp [hv])
        · exact Or.inl (by dsimp [MP, uP]; simp [hu])
      · exact hne
  let Sc := Finset.univ \ S
  have hSc_card : Sc.card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨cS, hcS_in, hcS_cut⟩ := mkHalf3 S (by omega) hcut3
  obtain ⟨cSc, hcSc_in, hcSc_cut⟩ := mkHalf3 Sc (by omega) (by rw [M.cutEdges_compl]; exact hcut3)
  have hcut_inS : ∀ e ∈ M.cutEdges S, M.u e ∈ S ∨ M.v e ∈ S := by
    intro e he; simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
    · exact Or.inl hu
    · exact Or.inr hv
  have hcut_inSc : ∀ e ∈ M.cutEdges S, M.u e ∈ Sc ∨ M.v e ∈ Sc := by
    intro e he; simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨_, hv⟩ | ⟨_, hu⟩
    · exact Or.inr (by simp [Sc, hv])
    · exact Or.inl (by simp [Sc, hu])
  have he1S : e1 ∈ M.cutEdges S := by rw [hcut_eq]; simp
  have he2S : e2 ∈ M.cutEdges S := by rw [hcut_eq]; simp
  have he3S : e3 ∈ M.cutEdges S := by rw [hcut_eq]; simp
  let s1 : {e : E // M.u e ∈ S ∨ M.v e ∈ S} := ⟨e1, hcut_inS e1 he1S⟩
  let s2 : {e : E // M.u e ∈ S ∨ M.v e ∈ S} := ⟨e2, hcut_inS e2 he2S⟩
  let s3 : {e : E // M.u e ∈ S ∨ M.v e ∈ S} := ⟨e3, hcut_inS e3 he3S⟩
  let t1 : {e : E // M.u e ∈ Sc ∨ M.v e ∈ Sc} := ⟨e1, hcut_inSc e1 he1S⟩
  let t2 : {e : E // M.u e ∈ Sc ∨ M.v e ∈ Sc} := ⟨e2, hcut_inSc e2 he2S⟩
  let t3 : {e : E // M.u e ∈ Sc ∨ M.v e ∈ Sc} := ⟨e3, hcut_inSc e3 he3S⟩
  obtain ⟨σ, hσ_inj, hσ1, hσ2, hσ3⟩ := fin3_perm_triple
    (cS s1) (cS s2) (cS s3) (cSc t1) (cSc t2) (cSc t3)
    (hcS_cut s1 s2 he1S he2S (fun h => he12 (congrArg Subtype.val h)))
    (hcS_cut s1 s3 he1S he3S (fun h => he13 (congrArg Subtype.val h)))
    (hcS_cut s2 s3 he2S he3S (fun h => he23 (congrArg Subtype.val h)))
    (hcSc_cut t1 t2 (by rw [M.cutEdges_compl]; exact he1S) (by rw [M.cutEdges_compl]; exact he2S) (fun h => he12 (congrArg Subtype.val h)))
    (hcSc_cut t1 t3 (by rw [M.cutEdges_compl]; exact he1S) (by rw [M.cutEdges_compl]; exact he3S) (fun h => he13 (congrArg Subtype.val h)))
    (hcSc_cut t2 t3 (by rw [M.cutEdges_compl]; exact he2S) (by rw [M.cutEdges_compl]; exact he3S) (fun h => he23 (congrArg Subtype.val h)))
  let c : E → Fin 3 := fun e =>
    if h : M.u e ∈ S ∨ M.v e ∈ S then cS ⟨e, h⟩
    else σ (cSc ⟨e, Or.inl (by simp [Sc]; intro hu; exact h (Or.inl hu))⟩)
  have hc_Sc : ∀ e (h : M.u e ∈ Sc ∨ M.v e ∈ Sc), c e = σ (cSc ⟨e, h⟩) := by
    intro e h
    by_cases hS : M.u e ∈ S ∨ M.v e ∈ S
    · have he_cut : e ∈ M.cutEdges S := by
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hS with huS | hvS <;> rcases h with huSc | hvSc
        · simp [Sc] at huSc; exact absurd huS huSc
        · simp [Sc] at hvSc; exact Or.inl ⟨huS, hvSc⟩
        · simp [Sc] at huSc; exact Or.inr ⟨hvS, huSc⟩
        · simp [Sc] at hvSc; exact absurd hvS hvSc
      have h123 : e = e1 ∨ e = e2 ∨ e = e3 := by rw [hcut_eq] at he_cut; simpa using he_cut
      simp only [c, dif_pos hS]
      rcases h123 with rfl | rfl | rfl
      · exact hσ1.symm
      · exact hσ2.symm
      · exact hσ3.symm
    · simp only [c, dif_neg hS]
  refine ⟨c, ?_⟩
  intro x f1 f2 hf1 hf2 hne
  by_cases hxS : x ∈ S
  · have h1 : M.u f1 ∈ S ∨ M.v f1 ∈ S := by rcases hf1 with rfl | rfl <;> tauto
    have h2 : M.u f2 ∈ S ∨ M.v f2 ∈ S := by rcases hf2 with rfl | rfl <;> tauto
    simp only [c, dif_pos h1, dif_pos h2]
    exact hcS_in x hxS ⟨f1, h1⟩ ⟨f2, h2⟩ hf1 hf2 (fun h => hne (congrArg Subtype.val h))
  · have hxSc : x ∈ Sc := by simp [Sc, hxS]
    have h1 : M.u f1 ∈ Sc ∨ M.v f1 ∈ Sc := by rcases hf1 with rfl | rfl <;> tauto
    have h2 : M.u f2 ∈ Sc ∨ M.v f2 ∈ Sc := by rcases hf2 with rfl | rfl <;> tauto
    rw [hc_Sc f1 h1, hc_Sc f2 h2]
    intro heq
    exact hcSc_in x hxSc ⟨f1, h1⟩ ⟨f2, h2⟩ hf1 hf2 (fun h => hne (congrArg Subtype.val h)) (hσ_inj _ _ heq)
private def CubicMulti.adj {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (x y : V) : Prop :=
  ∃ e : E, (M.u e = x ∧ M.v e = y) ∨ (M.u e = y ∧ M.v e = x)

private lemma CubicMulti.adj_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) {x y : V} (h : M.adj x y) : M.adj y x := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

private lemma CubicMulti.ne_of_adj {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) {x y : V} (h : M.adj x y) : x ≠ y := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact M.loopless e
  · exact (M.loopless e).symm

private def CubicMulti.IsSimple {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) : Prop :=
  ∀ e1 e2 : E, (M.u e1 = M.u e2 ∧ M.v e1 = M.v e2) ∨ (M.u e1 = M.v e2 ∧ M.v e1 = M.u e2) → e1 = e2

private lemma CubicMulti.simple_of_no_two_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (h4 : 4 ≤ Fintype.card V)
    (hno2 : ∀ S : Finset V, 2 ≤ S.card → S.card + 2 ≤ Fintype.card V → (M.cutEdges S).card ≠ 2) :
    M.IsSimple := by
  intro e1 e2 hsame
  by_contra hne
  let S : Finset V := {M.u e1, M.v e1}
  have hScard : S.card = 2 := Finset.card_pair (M.loopless e1)
  have hsub : ({e1, e2} : Finset E) ⊆ Finset.univ.filter fun e => M.u e ∈ S ∧ M.v e ∈ S := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    rcases he with rfl | rfl
    · exact ⟨by simp, by simp⟩
    · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hint : 2 ≤ (Finset.univ.filter fun e => M.u e ∈ S ∧ M.v e ∈ S).card := by
    calc 2 = ({e1, e2} : Finset E).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum := M.sum_deg_eq S
  have hSne : S.Nonempty := ⟨M.u e1, by simp [S]⟩
  have hSnu : S ≠ Finset.univ := fun h => by have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
  have hB2 := hB S hSne hSnu
  exact hno2 S (by omega) (by omega) (by omega)

private lemma CubicMulti.triFree_of_no_three_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (h6 : 6 ≤ Fintype.card V)
    (hno3 : ∀ S : Finset V, 3 ≤ S.card → S.card + 3 ≤ Fintype.card V → (M.cutEdges S).card ≠ 3) :
    ∀ a b c : V, M.adj a b → M.adj b c → ¬ M.adj c a := by
  intro a b c hab hbc hca
  rcases hab with ⟨e1, he1⟩
  rcases hbc with ⟨e2, he2⟩
  rcases hca with ⟨e3, he3⟩
  have hab_ne : a ≠ b := M.ne_of_adj ⟨e1, he1⟩
  have hbc_ne : b ≠ c := M.ne_of_adj ⟨e2, he2⟩
  have hca_ne : c ≠ a := M.ne_of_adj ⟨e3, he3⟩
  have he12 : e1 ≠ e2 := by
    intro h; subst h
    rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  have he13 : e1 ≠ e3 := by
    intro h; subst h
    rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  have he23 : e2 ≠ e3 := by
    intro h; subst h
    rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  let S : Finset V := {a, b, c}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
        Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
  have hsub : ({e1, e2, e3} : Finset E) ⊆ Finset.univ.filter fun e => M.u e ∈ S ∧ M.v e ∈ S := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    rcases he with rfl | rfl | rfl
    · rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rcases he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have h3card : ({e1, e2, e3} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he12, he13]),
        Finset.card_insert_of_notMem (by simp [he23]), Finset.card_singleton]
  have hint : 3 ≤ (Finset.univ.filter fun e => M.u e ∈ S ∧ M.v e ∈ S).card :=
    h3card ▸ Finset.card_le_card hsub
  have hsum := M.sum_deg_eq S
  have hSne : S.Nonempty := ⟨a, by simp [S]⟩
  have hSnu : S ≠ Finset.univ := fun h => by have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
  have hB2 := hB S hSne hSnu
  exact hno3 S (by omega) (by omega) (by omega)

private lemma CubicMulti.other_end {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) {x : V} {e : E} (h : M.inc x e) :
    let y := if M.u e = x then M.v e else M.u e
    y ≠ x ∧ ((M.u e = x ∧ M.v e = y) ∨ (M.u e = y ∧ M.v e = x)) := by
  rcases h with hu | hv
  · exact ⟨by simp [hu]; exact fun h => M.loopless e (hu.trans h.symm), Or.inl ⟨hu, by simp [hu]⟩⟩
  · have hu : M.u e ≠ x := fun h => M.loopless e (h.trans hv.symm)
    exact ⟨by simp [hu], Or.inr ⟨by simp [hu], hv⟩⟩

private instance instDecidableCubicMultiAdj {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (x y : V) : Decidable (M.adj x y) := by
  unfold CubicMulti.adj; infer_instance

private lemma CubicMulti.adj_card_eq_three {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hS : M.IsSimple) (x : V) :
    (Finset.univ.filter fun y : V => M.adj x y).card = 3 := by
  have hbij : (Finset.univ.filter fun e : E => M.u e = x ∨ M.v e = x).card =
      (Finset.univ.filter fun y : V => M.adj x y).card := by
    refine Finset.card_bij (fun e _ => if M.u e = x then M.v e else M.u e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨e, (M.other_end he).2⟩
    · intro e1 he1 e2 he2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      have h1 := (M.other_end he1).2
      have h2 := (M.other_end he2).2
      apply hS e1 e2
      rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact Or.inl ⟨hu1.trans hu2.symm, hv1.trans (heq.trans hv2.symm)⟩
      · exact Or.inr ⟨hu1.trans hv2.symm, hv1.trans (heq.trans hu2.symm)⟩
      · exact Or.inr ⟨hu1.trans (heq.trans hv2.symm), hv1.trans hu2.symm⟩
      · exact Or.inl ⟨hu1.trans (heq.trans hu2.symm), hv1.trans hv2.symm⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨e, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩, by rw [if_pos hu, hv]⟩
      · have hne : M.u e ≠ x := fun h => M.loopless e (h.trans hv.symm)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩, by rw [if_neg hne, hu]⟩
  rw [← hbij]; exact M.deg3 x

set_option maxHeartbeats 400000 in
private lemma CubicMulti.c4_reduce {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (hS : M.IsSimple)
    (hTF : ∀ a b c : V, M.adj a b → M.adj b c → ¬ M.adj c a)
    (hno3 : ∀ S : Finset V, 3 ≤ S.card → S.card + 3 ≤ Fintype.card V → (M.cutEdges S).card ≠ 3)
    (h8 : 8 ≤ Fintype.card V) (h10 : Fintype.card V ≤ 10)
    (q0 q1 q2 q3 : V) (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (ha01 : M.adj q0 q1) (ha12 : M.adj q1 q2) (ha23 : M.adj q2 q3) (ha30 : M.adj q3 q0)
    (hIH : ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card W < Fintype.card V → ∀ N : CubicMulti W F, N.Bridgeless → N.Colorable3) :
    M.Colorable3 := by
  classical
  let Q : Finset V := {q0, q1, q2, q3}
  have hQcard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hq01, hq02, hq03]),
        Finset.card_insert_of_notMem (by simp [hq12, hq13]),
        Finset.card_insert_of_notMem (by simp [hq23]), Finset.card_singleton]
  -- Each q_i has a unique edge out of Q!
  have hno_diag02 : ¬ M.adj q0 q2 := fun h => hTF q0 q1 q2 ha01 ha12 (M.adj_symm h)
  have hno_diag13 : ¬ M.adj q1 q3 := fun h => hTF q1 q2 q3 ha12 ha23 (M.adj_symm h)
  have hex_spoke : ∀ (q a b : V), q ∈ Q → a ∈ Q → b ∈ Q → a ≠ b → M.adj q a → M.adj q b →
      (∀ z ∈ Q, M.adj q z → z = a ∨ z = b) →
      ∃ (f : E) (w : V), w ∉ Q ∧ ((M.u f = q ∧ M.v f = w) ∨ (M.u f = w ∧ M.v f = q)) ∧
        ∀ e : E, M.inc q e → (M.u e ∈ Q ∧ M.v e ∈ Q) ∨ e = f := by
    intro q a b hq ha hb hab hqa hqb honly
    rcases hqa with ⟨ea, hea⟩
    rcases hqb with ⟨eb, heb⟩
    have heab : ea ≠ eb := by
      intro h; subst h
      have hne := M.loopless ea
      rcases hea with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
    have hsub : ({ea, eb} : Finset E) ⊆ Finset.univ.filter fun e => M.u e = q ∨ M.v e = q := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he with rfl | rfl
      · rcases hea with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases heb with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
    have hrem : ((Finset.univ.filter fun e => M.u e = q ∨ M.v e = q) \ {ea, eb}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, M.deg3 q, Finset.card_pair heab]
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hrem
    have hf_mem : f ∈ (Finset.univ.filter fun e => M.u e = q ∨ M.v e = q) \ {ea, eb} := by rw [hf_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hf_mem
    have hf_inc : M.inc q f := hf_mem.1.2
    have hfa : f ≠ ea := fun h => hf_mem.2 (Or.inl h)
    have hfb : f ≠ eb := fun h => hf_mem.2 (Or.inr h)
    let w := if M.u f = q then M.v f else M.u f
    have hw_end := (M.other_end hf_inc).2
    have hw_notQ : w ∉ Q := by
      intro hwQ
      rcases honly w hwQ ⟨f, hw_end⟩ with rfl | rfl
      · apply hfa; apply hS f ea
        rcases hw_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hea with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
        · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
        · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
        · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
      · apply hfb; apply hS f eb
        rcases hw_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heb with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
        · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
        · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
        · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    refine ⟨f, w, hw_notQ, hw_end, ?_⟩
    intro e he
    by_cases h1 : e = ea
    · subst h1; left; rcases hea with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hq, ha]
    · by_cases h2 : e = eb
      · subst h2; left; rcases heb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hq, hb]
      · right
        have hm : e ∈ (Finset.univ.filter fun e => M.u e = q ∨ M.v e = q) \ {ea, eb} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, by simp [h1, h2]⟩
        rw [hf_eq, Finset.mem_singleton] at hm; exact hm
  obtain ⟨f0, w0, hw0Q, hf0_end, hf0_all⟩ := hex_spoke q0 q1 q3 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq13 ha01 (M.adj_symm ha30) (by
    intro z hz haz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd rfl (M.ne_of_adj haz)
    · exact Or.inl rfl
    · exact absurd haz hno_diag02
    · exact Or.inr rfl)
  obtain ⟨f1, w1, hw1Q, hf1_end, hf1_all⟩ := hex_spoke q1 q0 q2 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq02 (M.adj_symm ha01) ha12 (by
    intro z hz haz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl (M.ne_of_adj haz)
    · exact Or.inr rfl
    · exact absurd haz hno_diag13)
  obtain ⟨f2, w2, hw2Q, hf2_end, hf2_all⟩ := hex_spoke q2 q1 q3 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq13 (M.adj_symm ha12) ha23 (by
    intro z hz haz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd (M.adj_symm haz) hno_diag02
    · exact Or.inl rfl
    · exact absurd rfl (M.ne_of_adj haz)
    · exact Or.inr rfl)
  obtain ⟨f3, w3, hw3Q, hf3_end, hf3_all⟩ := hex_spoke q3 q0 q2 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq02 ha30 (M.adj_symm ha23) (by
    intro z hz haz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (M.adj_symm haz) hno_diag13
    · exact Or.inr rfl
    · exact absurd rfl (M.ne_of_adj haz))
  have hw01 : w0 ≠ w1 := fun h => hTF q0 q1 w0 ha01 (h ▸ ⟨f1, hf1_end⟩) (M.adj_symm ⟨f0, hf0_end⟩)
  have hw12 : w1 ≠ w2 := fun h => hTF q1 q2 w1 ha12 (h ▸ ⟨f2, hf2_end⟩) (M.adj_symm ⟨f1, hf1_end⟩)
  have hw23 : w2 ≠ w3 := fun h => hTF q2 q3 w2 ha23 (h ▸ ⟨f3, hf3_end⟩) (M.adj_symm ⟨f2, hf2_end⟩)
  have hw30 : w3 ≠ w0 := fun h => hTF q3 q0 w3 ha30 (h ▸ ⟨f0, hf0_end⟩) (M.adj_symm ⟨f3, hf3_end⟩)
  have hw02 : w0 ≠ w2 := by
    intro heq
    let S := insert w0 Q
    have hScard : S.card = 5 := by rw [Finset.card_insert_of_notMem hw0Q, hQcard]
    have hf02_ne : f0 ≠ f2 := by
      intro h; subst h; rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf2_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq02 (h1.symm.trans h3)
      · exact hw0Q (by rw [← h2, h4]; simp [Q])
      · exact hw0Q (by rw [← h1, h3]; simp [Q])
      · exact hq02 (h2.symm.trans h4)
    have hcutS : (M.cutEdges S).card ≤ 3 := by
      -- Only f1, f3, and the 3rd edge at w0 can leave S!
      have hsub : M.cutEdges S ⊆ ({f1, f3} : Finset E) ∪ ((Finset.univ.filter fun e => M.u e = w0 ∨ M.v e = w0) \ {f0, f2}) := by
        intro e he
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hin : (M.u e ∈ S ∧ M.v e ∉ S) ∨ (M.v e ∈ S ∧ M.u e ∉ S) := he
        have hinc_one : ∀ x ∈ S, M.inc x e → (e = f1 ∨ e = f3) ∨ (M.inc w0 e ∧ ¬(e = f0 ∨ e = f2)) := by
          intro x hx hinc
          simp only [S, Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · right; refine ⟨hinc, ?_⟩
            rintro (rfl | rfl)
            · rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1])
            · rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, Q, h2, heq.symm])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1, heq.symm])
          · rcases hf0_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, h1])
            · exfalso; rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, h1])
          · rcases hf1_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, h1])
            · exact Or.inl (Or.inl rfl)
          · rcases hf2_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, h1])
            · exfalso; rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2, heq.symm])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, h1, heq.symm])
          · rcases hf3_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, h1])
            · exact Or.inl (Or.inr rfl)
        rcases hin with ⟨huS, _⟩ | ⟨hvS, _⟩
        · exact hinc_one (M.u e) huS (Or.inl rfl)
        · exact hinc_one (M.v e) hvS (Or.inr rfl)
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ({f1, f3} : Finset E) ((Finset.univ.filter fun e => M.u e = w0 ∨ M.v e = w0) \ {f0, f2})
      have hsub02 : ({f0, f2} : Finset E) ⊆ Finset.univ.filter fun e => M.u e = w0 ∨ M.v e = w0 := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl
        · rcases hf0_end with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        · rcases hf2_end with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (h2.trans heq.symm)
          · exact Or.inl (h1.trans heq.symm)
      have h1_rem : ((Finset.univ.filter fun e => M.u e = w0 ∨ M.v e = w0) \ {f0, f2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub02, M.deg3 w0, Finset.card_pair hf02_ne]
      have h2_le : ({f1, f3} : Finset E).card ≤ 2 := Finset.card_le_two
      omega
    have hSne : S.Nonempty := ⟨w0, by simp [S]⟩
    have hSnu : S ≠ Finset.univ := fun h => by have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    have hB2 := hB S hSne hSnu
    have hpar := M.sum_deg_eq S
    exact hno3 S (by omega) (by omega) (by omega)
  have hw13 : w1 ≠ w3 := by
    intro heq
    let S := insert w1 Q
    have hScard : S.card = 5 := by rw [Finset.card_insert_of_notMem hw1Q, hQcard]
    have hf13_ne : f1 ≠ f3 := by
      intro h; subst h; rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf3_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq13 (h1.symm.trans h3)
      · exact hw1Q (by rw [← h2, h4]; simp [Q])
      · exact hw1Q (by rw [← h1, h3]; simp [Q])
      · exact hq13 (h2.symm.trans h4)
    have hcutS : (M.cutEdges S).card ≤ 3 := by
      have hsub : M.cutEdges S ⊆ ({f0, f2} : Finset E) ∪ ((Finset.univ.filter fun e => M.u e = w1 ∨ M.v e = w1) \ {f1, f3}) := by
        intro e he
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hin : (M.u e ∈ S ∧ M.v e ∉ S) ∨ (M.v e ∈ S ∧ M.u e ∉ S) := he
        have hinc_one : ∀ x ∈ S, M.inc x e → (e = f0 ∨ e = f2) ∨ (M.inc w1 e ∧ ¬(e = f1 ∨ e = f3)) := by
          intro x hx hinc
          simp only [S, Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · right; refine ⟨hinc, ?_⟩
            rintro (rfl | rfl)
            · rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1])
            · rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, Q, h2, heq.symm])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, Q, h1, heq.symm])
          · rcases hf0_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩ <;> [exact hv (by simp [S, h2]); exact hu (by simp [S, h1])]
            · exact Or.inl (Or.inl rfl)
          · rcases hf1_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩ <;> [exact hv (by simp [S, h2]); exact hu (by simp [S, h1])]
            · exfalso; rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, h1])
          · rcases hf2_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩ <;> [exact hv (by simp [S, h2]); exact hu (by simp [S, h1])]
            · exact Or.inl (Or.inr rfl)
          · rcases hf3_all e hinc with ⟨h1, h2⟩ | rfl
            · exfalso; rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩ <;> [exact hv (by simp [S, h2]); exact hu (by simp [S, h1])]
            · exfalso; rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hin with ⟨_, hv⟩ | ⟨_, hu⟩
              · exact hv (by simp [S, h2, heq.symm])
              · exact hu (by simp [S, Q, h1])
              · exact hv (by simp [S, Q, h2])
              · exact hu (by simp [S, h1, heq.symm])
        rcases hin with ⟨huS, _⟩ | ⟨hvS, _⟩
        · exact hinc_one (M.u e) huS (Or.inl rfl)
        · exact hinc_one (M.v e) hvS (Or.inr rfl)
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ({f0, f2} : Finset E) ((Finset.univ.filter fun e => M.u e = w1 ∨ M.v e = w1) \ {f1, f3})
      have hsub13 : ({f1, f3} : Finset E) ⊆ Finset.univ.filter fun e => M.u e = w1 ∨ M.v e = w1 := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl
        · rcases hf1_end with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        · rcases hf3_end with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (h2.trans heq.symm)
          · exact Or.inl (h1.trans heq.symm)
      have h1_rem : ((Finset.univ.filter fun e => M.u e = w1 ∨ M.v e = w1) \ {f1, f3}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub13, M.deg3 w1, Finset.card_pair hf13_ne]
      have h2_le : ({f0, f2} : Finset E).card ≤ 2 := Finset.card_le_two
      omega
    have hSne : S.Nonempty := ⟨w1, by simp [S]⟩
    have hSnu : S ≠ Finset.univ := fun h => by have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    have hB2 := hB S hSne hSnu
    have hpar := M.sum_deg_eq S
    exact hno3 S (by omega) (by omega) (by omega)
  -- Build reduced CubicMulti on V' = {x : V // x ∉ Q}, E' = Fin 2 ⊕ {e : E // M.u e ∉ Q ∧ M.v e ∉ Q}
  let V' := {x : V // x ∉ Q}
  let E' := Fin 2 ⊕ {e : E // M.u e ∉ Q ∧ M.v e ∉ Q}
  let u' : E' → V' := fun e => match e with
    | Sum.inl 0 => ⟨w0, hw0Q⟩
    | Sum.inl 1 => ⟨w2, hw2Q⟩
    | Sum.inr ed => ⟨M.u ed.1, ed.2.1⟩
  let v' : E' → V' := fun e => match e with
    | Sum.inl 0 => ⟨w1, hw1Q⟩
    | Sum.inl 1 => ⟨w3, hw3Q⟩
    | Sum.inr ed => ⟨M.v ed.1, ed.2.2⟩
  have hcutQ : ∀ e : E, e ∈ M.cutEdges Q ↔ e = f0 ∨ e = f1 ∨ e = f2 ∨ e = f3 := by
    intro e
    constructor
    · intro he
      simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hfrom : ∀ q ∈ Q, M.inc q e → e = f0 ∨ e = f1 ∨ e = f2 ∨ e = f3 := by
        intro q hq hinc
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rcases hf0_all e hinc with ⟨h1, h2⟩ | rfl
          · exfalso; rcases he with ⟨_, hv⟩ | ⟨_, hu⟩ <;> contradiction
          · exact Or.inl rfl
        · rcases hf1_all e hinc with ⟨h1, h2⟩ | rfl
          · exfalso; rcases he with ⟨_, hv⟩ | ⟨_, hu⟩ <;> contradiction
          · exact Or.inr (Or.inl rfl)
        · rcases hf2_all e hinc with ⟨h1, h2⟩ | rfl
          · exfalso; rcases he with ⟨_, hv⟩ | ⟨_, hu⟩ <;> contradiction
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hf3_all e hinc with ⟨h1, h2⟩ | rfl
          · exfalso; rcases he with ⟨_, hv⟩ | ⟨_, hu⟩ <;> contradiction
          · exact Or.inr (Or.inr (Or.inr rfl))
      rcases he with ⟨huQ, _⟩ | ⟨hvQ, _⟩
      · exact hfrom (M.u e) huQ (Or.inl rfl)
      · exact hfrom (M.v e) hvQ (Or.inr rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [Q, h1], h2 ▸ hw0Q⟩
        · exact Or.inr ⟨by simp [Q, h2], h1 ▸ hw0Q⟩
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [Q, h1], h2 ▸ hw1Q⟩
        · exact Or.inr ⟨by simp [Q, h2], h1 ▸ hw1Q⟩
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [Q, h1], h2 ▸ hw2Q⟩
        · exact Or.inr ⟨by simp [Q, h2], h1 ▸ hw2Q⟩
      · simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [Q, h1], h2 ▸ hw3Q⟩
        · exact Or.inr ⟨by simp [Q, h2], h1 ▸ hw3Q⟩
  obtain ⟨c', hc'⟩ : ∃ c' : E' → Fin 3,
      ∀ (x : V') (e1 e2 : E'), (u' e1 = x ∨ v' e1 = x) → (u' e2 = x ∨ v' e2 = x) → e1 ≠ e2 → c' e1 ≠ c' e2 := by
    let M' : CubicMulti V' E' := {
      u := u'
      v := v'
      loopless := fun e => by
        rcases e with i | ed
        · fin_cases i
          · exact fun h => hw01 (congrArg Subtype.val h)
          · exact fun h => hw23 (congrArg Subtype.val h)
        · exact fun h => M.loopless ed.1 (congrArg Subtype.val h)
      deg3 := fun x => by
        have hbij : (Finset.univ.filter fun e : E' => u' e = x ∨ v' e = x).card =
            (Finset.univ.filter fun e : E => M.u e = x.1 ∨ M.v e = x.1).card := by
          refine Finset.card_bij
            (fun e _ => match e with
              | Sum.inl 0 => if x.1 = w0 then f0 else f1
              | Sum.inl 1 => if x.1 = w2 then f2 else f3
              | Sum.inr ed => ed.1) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            rcases e with i | ed
            · fin_cases i
              · dsimp [u', v'] at he
                by_cases hx0 : x.1 = w0
                · rw [if_pos hx0]; subst hx0; rcases hf0_end with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                · rw [if_neg hx0]
                  have hx1 : x.1 = w1 := by
                    rcases he with h | h
                    · exact absurd (congrArg Subtype.val h).symm hx0
                    · exact (congrArg Subtype.val h).symm
                  subst hx1; rcases hf1_end with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
              · dsimp [u', v'] at he
                by_cases hx2 : x.1 = w2
                · rw [if_pos hx2]; subst hx2; rcases hf2_end with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                · rw [if_neg hx2]
                  have hx3 : x.1 = w3 := by
                    rcases he with h | h
                    · exact absurd (congrArg Subtype.val h).symm hx2
                    · exact (congrArg Subtype.val h).symm
                  subst hx3; rcases hf3_end with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
            · dsimp [u', v'] at he
              rcases he with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
          · intro e1 he1 e2 he2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
            have hnot_in_cut : ∀ (ed : {e : E // M.u e ∉ Q ∧ M.v e ∉ Q}), ed.1 ∉ M.cutEdges Q := by
              intro ed h; simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
              rcases h with ⟨hu, _⟩ | ⟨hv, _⟩ <;> [exact ed.2.1 hu; exact ed.2.2 hv]
            rcases e1 with i1 | ed1 <;> rcases e2 with i2 | ed2
            · fin_cases i1 <;> fin_cases i2
              · rfl
              · exfalso
                dsimp [u', v'] at he1 he2
                rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
                · exact hw02 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw30.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw12 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw13 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
              · exfalso
                dsimp [u', v'] at he1 he2
                rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
                · exact hw02.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw12.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw30 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw13.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
              · rfl
            · exfalso; apply hnot_in_cut ed2; rw [hcutQ]
              fin_cases i1
              · by_cases h : x.1 = w0 <;> simp [h] at heq <;> simp [heq.symm]
              · by_cases h : x.1 = w2 <;> simp [h] at heq <;> simp [heq.symm]
            · exfalso; apply hnot_in_cut ed1; rw [hcutQ]
              fin_cases i2
              · by_cases h : x.1 = w0 <;> simp [h] at heq <;> simp [heq]
              · by_cases h : x.1 = w2 <;> simp [h] at heq <;> simp [heq]
            · exact congrArg Sum.inr (Subtype.ext heq)
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            by_cases hboth : M.u e ∉ Q ∧ M.v e ∉ Q
            · exact ⟨Sum.inr ⟨e, hboth⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', v']
                rcases he with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)], rfl⟩
            · have he_cut : e ∈ M.cutEdges Q := by
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he with h | h
                · have hvQ : M.v e ∈ Q := by by_contra hv; exact hboth ⟨h ▸ x.2, hv⟩
                  exact Or.inr ⟨hvQ, h ▸ x.2⟩
                · have huQ : M.u e ∈ Q := by by_contra hu; exact hboth ⟨hu, h ▸ x.2⟩
                  exact Or.inl ⟨huQ, h ▸ x.2⟩
              rw [hcutQ] at he_cut
              rcases he_cut with heq | heq | heq | heq
              · rw [heq] at he ⊢
                have hxw : x.1 = w0 := by
                  rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
                  · exact absurd (h1 ▸ (by simp [Q]) : M.u f0 ∈ Q) (h3 ▸ x.2)
                  · exact h3.symm.trans h2
                  · exact h3.symm.trans h1
                  · exact absurd (h2 ▸ (by simp [Q]) : M.v f0 ∈ Q) (h3 ▸ x.2)
                exact ⟨Sum.inl 0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', v']; exact Or.inl (Subtype.ext hxw.symm), by simp [hxw]⟩
              · rw [heq] at he ⊢
                have hxw : x.1 = w1 := by
                  rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
                  · exact absurd (h1 ▸ (by simp [Q]) : M.u f1 ∈ Q) (h3 ▸ x.2)
                  · exact h3.symm.trans h2
                  · exact h3.symm.trans h1
                  · exact absurd (h2 ▸ (by simp [Q]) : M.v f1 ∈ Q) (h3 ▸ x.2)
                exact ⟨Sum.inl 0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', v']; exact Or.inr (Subtype.ext hxw.symm), by simp [hxw, hw01.symm]⟩
              · rw [heq] at he ⊢
                have hxw : x.1 = w2 := by
                  rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
                  · exact absurd (h1 ▸ (by simp [Q]) : M.u f2 ∈ Q) (h3 ▸ x.2)
                  · exact h3.symm.trans h2
                  · exact h3.symm.trans h1
                  · exact absurd (h2 ▸ (by simp [Q]) : M.v f2 ∈ Q) (h3 ▸ x.2)
                exact ⟨Sum.inl 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', v']; exact Or.inl (Subtype.ext hxw.symm), by simp [hxw]⟩
              · rw [heq] at he ⊢
                have hxw : x.1 = w3 := by
                  rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
                  · exact absurd (h1 ▸ (by simp [Q]) : M.u f3 ∈ Q) (h3 ▸ x.2)
                  · exact h3.symm.trans h2
                  · exact h3.symm.trans h1
                  · exact absurd (h2 ▸ (by simp [Q]) : M.v f3 ∈ Q) (h3 ▸ x.2)
                exact ⟨Sum.inl 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', v']; exact Or.inr (Subtype.ext hxw.symm), by simp [hxw, hw23.symm]⟩
        rw [hbij]; exact M.deg3 x.1
    }
    have hV'card : Fintype.card V' = Fintype.card V - 4 := by
      have : Fintype.card V' = (Finset.univ \ Q).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hQcard]
    have hM'_B : M'.Bridgeless := by
      intro T0 hT0ne hT0nu
      by_contra hlt2
      push Not at hlt2
      -- Swap T0 to T so T.card <= 3 (since |V'| <= 6!)
      have hswap : ∃ T : Finset V', T.Nonempty ∧ T.card ≤ 3 ∧ (M'.cutEdges T).card ≤ 1 := by
        by_cases hle3 : T0.card ≤ 3
        · exact ⟨T0, hT0ne, hle3, by omega⟩
        · refine ⟨Finset.univ \ T0, ?_, ?_, ?_⟩
          · rw [Finset.sdiff_nonempty]; intro h; exact hT0nu (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
          · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV'card]; omega
          · rw [M'.cutEdges_compl]; omega
      rcases hswap with ⟨T, hTne, hTle3, hTcut1⟩
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
      by_cases hT1 : T.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT1
        have := M'.cutEdges_singleton x; omega
      · by_cases hT2 : T.card = 2
        · -- At most 2 edges between any 2 vertices of M' (M is simple + 2 disjoint new edges)!
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT2
          have hint_le2 : (Finset.univ.filter fun e : E' => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V')).card ≤ 2 := by
            have hsub : (Finset.univ.filter fun e : E' => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V')) ⊆
                (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V') | Sum.inr _ => False) ∪
                (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => False | Sum.inr _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V')) := by
              intro e he; rcases e with i | ed <;> simp_all
            have h1 : (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V') | Sum.inr _ => False).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              rcases a with i | _ <;> rcases b with j | _
              · fin_cases i <;> fin_cases j
                · rfl
                · exfalso
                  dsimp [u', v'] at ha hb
                  have h4sub : ({w0, w1, w2, w3} : Finset V) ⊆ {x.1, y.1} := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ha hb ⊢
                    rcases hz with rfl | rfl | rfl | rfl
                    · rcases ha.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                  have hc4 : ({w0, w1, w2, w3} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hw01, hw02, hw30.symm]),
                        Finset.card_insert_of_notMem (by simp [hw12, hw13]),
                        Finset.card_insert_of_notMem (by simp [hw23]), Finset.card_singleton]
                  have hc2 : ({x.1, y.1} : Finset V).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_le_card h4sub; omega
                · exfalso
                  dsimp [u', v'] at ha hb
                  have h4sub : ({w0, w1, w2, w3} : Finset V) ⊆ {x.1, y.1} := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ha hb ⊢
                    rcases hz with rfl | rfl | rfl | rfl
                    · rcases hb.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                  have hc4 : ({w0, w1, w2, w3} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hw01, hw02, hw30.symm]),
                        Finset.card_insert_of_notMem (by simp [hw12, hw13]),
                        Finset.card_insert_of_notMem (by simp [hw23]), Finset.card_singleton]
                  have hc2 : ({x.1, y.1} : Finset V).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_le_card h4sub; omega
                · rfl
              · exact False.elim hb
              · exact False.elim ha
              · exact False.elim ha
            have h2 : (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => False | Sum.inr _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V')).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              rcases a with _ | ed1 <;> rcases b with _ | ed2
              · exact False.elim ha
              · exact False.elim ha
              · exact False.elim hb
              · apply congrArg Sum.inr; apply Subtype.ext; apply hS ed1.1 ed2.1
                dsimp [u', v'] at ha hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                have hne1 : M.u ed1.1 ≠ M.v ed1.1 := M.loopless ed1.1
                have hne2 : M.u ed2.1 ≠ M.v ed2.1 := M.loopless ed2.1
                have hp1 : (M.u ed1.1 = x.1 ∧ M.v ed1.1 = y.1) ∨ (M.u ed1.1 = y.1 ∧ M.v ed1.1 = x.1) := by
                  rcases ha.1 with h1 | h1 <;> rcases ha.2 with h2 | h2
                  · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hne1
                  · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                  · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                  · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hne1
                have hp2 : (M.u ed2.1 = x.1 ∧ M.v ed2.1 = y.1) ∨ (M.u ed2.1 = y.1 ∧ M.v ed2.1 = x.1) := by
                  rcases hb.1 with h3 | h3 <;> rcases hb.2 with h4 | h4
                  · exact absurd (congrArg Subtype.val (h3.trans h4.symm)) hne2
                  · exact Or.inl ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩
                  · exact Or.inr ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩
                  · exact absurd (congrArg Subtype.val (h3.trans h4.symm)) hne2
                rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
                · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
                · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
                · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
            have := Finset.card_le_card hsub
            have := Finset.card_union_le
              (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V') | Sum.inr _ => False)
              (Finset.univ.filter fun e : E' => match e with | Sum.inl _ => False | Sum.inr _ => u' e ∈ ({x, y} : Finset V') ∧ v' e ∈ ({x, y} : Finset V'))
            omega
          have hsum := M'.sum_deg_eq {x, y}
          rw [Finset.card_pair hxy] at hsum
          change (Finset.univ.filter fun e : E' => M'.u e ∈ ({x, y} : Finset V') ∧ M'.v e ∈ ({x, y} : Finset V')).card ≤ 2 at hint_le2
          omega
        · -- T.card = 3: if |V'| = 4 then |univ \ T| = 1 -> contradiction; else |V'| = 6!
          have hT3 : T.card = 3 := by omega
          have hev := M.card_even
          have hV'6 : Fintype.card V' = 6 := by
            by_cases hV'4 : Fintype.card V' = 4
            · exfalso
              have hcompl1 : (Finset.univ \ T).card = 1 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV'4, hT3]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl1
              have hc1 : (M'.cutEdges {z}).card = 3 := M'.cutEdges_singleton z
              rw [← hz, M'.cutEdges_compl] at hc1; omega
            · omega
          -- Swap T with univ \ T so at most 2 of {w0, w1, w2, w3} are in T!
          let w0' : V' := ⟨w0, hw0Q⟩
          let w1' : V' := ⟨w1, hw1Q⟩
          let w2' : V' := ⟨w2, hw2Q⟩
          let w3' : V' := ⟨w3, hw3Q⟩
          have hT3_le : ∃ T1 : Finset V', T1.card = 3 ∧ (M'.cutEdges T1).card ≤ 1 ∧
              (if w0' ∈ T1 then 1 else 0) + (if w1' ∈ T1 then 1 else 0) +
              (if w2' ∈ T1 then 1 else 0) + (if w3' ∈ T1 then 1 else 0) ≤ 2 := by
            by_cases hc : (if w0' ∈ T then 1 else 0) + (if w1' ∈ T then 1 else 0) +
                (if w2' ∈ T then 1 else 0) + (if w3' ∈ T then 1 else 0) ≤ 2
            · exact ⟨T, hT3, hTcut1, hc⟩
            · refine ⟨Finset.univ \ T, ?_, ?_, ?_⟩
              · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV'6, hT3]
              · rw [M'.cutEdges_compl]; exact hTcut1
              · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                have hfl : ∀ (p : Prop) [Decidable p], (if ¬p then 1 else 0) + (if p then 1 else 0) = 1 :=
                  fun p _ => by split_ifs <;> rfl
                have f0' := hfl (w0' ∈ T)
                have f1' := hfl (w1' ∈ T)
                have f2' := hfl (w2' ∈ T)
                have f3' := hfl (w3' ∈ T)
                omega
          rcases hT3_le with ⟨T1, hT1card, hT1cut, hT1w⟩
          let T1V : Finset V := T1.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT1Vcard : T1V.card = 3 := by rw [Finset.card_map, hT1card]
          have hT1V_disjQ : ∀ x ∈ T1V, x ∉ Q := by
            intro x hx; simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
            rcases hx with ⟨y, _, rfl⟩; exact y.2
          -- Check how many of f0,f1,f2,f3 touch T1V:
          -- Note: if w0'∈T1 and w1'∉T1 (or vice versa), Sum.inl 0 ∈ cutEdges M' T1!
          -- Same for w2', w3' and Sum.inl 1!
          -- Since hT1cut <= 1 and hT1w <= 2, we can directly bound (M.cutEdges T1V).card <= 3!
          have hcut_le3 : (M.cutEdges T1V).card ≤ 3 := by
            -- Every edge in M.cutEdges T1V is either in {f0,f1,f2,f3} (and touches T1V) OR is an inr edge in M'.cutEdges T1!
            let E_inr : Finset E := (M'.cutEdges T1).biUnion fun e => match e with
              | Sum.inl _ => ∅
              | Sum.inr ed => {ed.1}
            let E_sp : Finset E := Finset.univ.filter fun e =>
              (e = f0 ∧ w0' ∈ T1) ∨ (e = f1 ∧ w1' ∈ T1) ∨ (e = f2 ∧ w2' ∈ T1) ∨ (e = f3 ∧ w3' ∈ T1)
            have hsub : M.cutEdges T1V ⊆ E_inr ∪ E_sp := by
              intro e he
              simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
              by_cases hboth : M.u e ∉ Q ∧ M.v e ∉ Q
              · apply Finset.mem_union_left
                simp only [E_inr, Finset.mem_biUnion]
                refine ⟨Sum.inr ⟨e, hboth⟩, ?_, by simp⟩
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, M', u', v']
                have hmemT1V : ∀ (z : V'), z ∈ T1 ↔ z.1 ∈ T1V := fun z => by
                  simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk]
                  exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, hy, hyEq⟩ => by convert hy using 1; exact Subtype.ext hyEq.symm⟩
                have huT : (⟨M.u e, hboth.1⟩ : V') ∈ T1 ↔ M.u e ∈ T1V := hmemT1V ⟨M.u e, hboth.1⟩
                have hvT : (⟨M.v e, hboth.2⟩ : V') ∈ T1 ↔ M.v e ∈ T1V := hmemT1V ⟨M.v e, hboth.2⟩
                rwa [huT, hvT]
              · apply Finset.mem_union_right
                have heQ : e ∈ M.cutEdges Q := by
                  simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases he with ⟨huT, _⟩ | ⟨hvT, _⟩
                  · exact Or.inr ⟨by by_contra hv; exact hboth ⟨hT1V_disjQ _ huT, hv⟩, hT1V_disjQ _ huT⟩
                  · exact Or.inl ⟨by by_contra hu; exact hboth ⟨hu, hT1V_disjQ _ hvT⟩, hT1V_disjQ _ hvT⟩
                rw [hcutQ] at heQ
                simp only [E_sp, Finset.mem_filter, Finset.mem_univ, true_and]
                have hmemT1V : ∀ (z : V'), z ∈ T1 ↔ z.1 ∈ T1V := fun z => by
                  simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk]
                  exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, hy, hyEq⟩ => by convert hy using 1; exact Subtype.ext hyEq.symm⟩
                rcases heQ with heq | heq | heq | heq
                · left; refine ⟨heq, (hmemT1V w0').mpr ?_⟩
                  rw [heq] at he
                  rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact absurd (by rw [h1]; simp [Q] : M.u f0 ∈ Q) (hT1V_disjQ _ hu)
                  · change w0 ∈ T1V; rw [← h2]; exact hv
                  · change w0 ∈ T1V; rw [← h1]; exact hu
                  · exact absurd (by rw [h2]; simp [Q] : M.v f0 ∈ Q) (hT1V_disjQ _ hv)
                · right; left; refine ⟨heq, (hmemT1V w1').mpr ?_⟩
                  rw [heq] at he
                  rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact absurd (by rw [h1]; simp [Q] : M.u f1 ∈ Q) (hT1V_disjQ _ hu)
                  · change w1 ∈ T1V; rw [← h2]; exact hv
                  · change w1 ∈ T1V; rw [← h1]; exact hu
                  · exact absurd (by rw [h2]; simp [Q] : M.v f1 ∈ Q) (hT1V_disjQ _ hv)
                · right; right; left; refine ⟨heq, (hmemT1V w2').mpr ?_⟩
                  rw [heq] at he
                  rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact absurd (by rw [h1]; simp [Q] : M.u f2 ∈ Q) (hT1V_disjQ _ hu)
                  · change w2 ∈ T1V; rw [← h2]; exact hv
                  · change w2 ∈ T1V; rw [← h1]; exact hu
                  · exact absurd (by rw [h2]; simp [Q] : M.v f2 ∈ Q) (hT1V_disjQ _ hv)
                · right; right; right; refine ⟨heq, (hmemT1V w3').mpr ?_⟩
                  rw [heq] at he
                  rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact absurd (by rw [h1]; simp [Q] : M.u f3 ∈ Q) (hT1V_disjQ _ hu)
                  · change w3 ∈ T1V; rw [← h2]; exact hv
                  · change w3 ∈ T1V; rw [← h1]; exact hu
                  · exact absurd (by rw [h2]; simp [Q] : M.v f3 ∈ Q) (hT1V_disjQ _ hv)
            have hEinr_le : E_inr.card ≤ (M'.cutEdges T1).card := by
              calc E_inr.card ≤ ∑ e ∈ M'.cutEdges T1, (match e with | Sum.inl _ => (∅ : Finset E) | Sum.inr ed => {ed.1}).card := Finset.card_biUnion_le
                _ ≤ ∑ _e ∈ M'.cutEdges T1, 1 := Finset.sum_le_sum (f := fun e : E' => (match e with | Sum.inl _ => (∅ : Finset E) | Sum.inr ed => {ed.1}).card) fun e _ => by rcases e with _ | _ <;> simp
                _ = (M'.cutEdges T1).card := by simp
            have hEsp_le : E_sp.card ≤ (if w0' ∈ T1 then 1 else 0) + (if w1' ∈ T1 then 1 else 0) +
                (if w2' ∈ T1 then 1 else 0) + (if w3' ∈ T1 then 1 else 0) := by
              have hsub' : E_sp ⊆ (if w0' ∈ T1 then {f0} else ∅) ∪ (if w1' ∈ T1 then {f1} else ∅) ∪
                  (if w2' ∈ T1 then {f2} else ∅) ∪ (if w3' ∈ T1 then {f3} else ∅) := by
                intro e he; simp only [E_sp, Finset.mem_filter, Finset.mem_univ, true_and] at he
                rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
              have h1 := Finset.card_le_card hsub'
              have h2 := Finset.card_union_le ((if w0' ∈ T1 then {f0} else ∅) ∪ (if w1' ∈ T1 then {f1} else ∅) ∪ (if w2' ∈ T1 then {f2} else ∅)) (if w3' ∈ T1 then {f3} else ∅)
              have h3 := Finset.card_union_le ((if w0' ∈ T1 then {f0} else ∅) ∪ (if w1' ∈ T1 then {f1} else ∅)) (if w2' ∈ T1 then {f2} else ∅)
              have h4 := Finset.card_union_le (if w0' ∈ T1 then {f0} else ∅) (if w1' ∈ T1 then {f1} else ∅)
              have h5 : ∀ (p : Prop) [Decidable p] (f : E), (if p then ({f} : Finset E) else ∅).card = if p then 1 else 0 := fun p _ f => by split_ifs <;> simp
              rw [h5] at h2; rw [h5] at h3; rw [h5, h5] at h4
              omega
            have := Finset.card_le_card hsub
            have := Finset.card_union_le E_inr E_sp
            omega
          have hT1Vne : T1V.Nonempty := Finset.card_pos.mp (by omega)
          have hT1Vnu : T1V ≠ Finset.univ := fun h => by have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
          have hB2 := hB T1V hT1Vne hT1Vnu
          have hpar := M.sum_deg_eq T1V
          exact hno3 T1V (by omega) (by omega) (by omega)
    exact hIH V' E' (by omega) M' hM'_B
  -- Lift the 3-edge-coloring c' to M!
  let col0 := c' (Sum.inl 0)
  let col1 := c' (Sum.inl 1)
  -- Pick colors for the 4 edges of Q!
  obtain ⟨q_c01, q_c12, q_c23, q_c30, hq0_ok, hq1_ok, hq2_ok, hq3_ok⟩ :
      ∃ c01 c12 c23 c30 : Fin 3,
        (col0 ≠ c01 ∧ col0 ≠ c30 ∧ c01 ≠ c30) ∧
        (col0 ≠ c01 ∧ col0 ≠ c12 ∧ c01 ≠ c12) ∧
        (col1 ≠ c12 ∧ col1 ≠ c23 ∧ c12 ≠ c23) ∧
        (col1 ≠ c23 ∧ col1 ≠ c30 ∧ c23 ≠ c30) := by
    by_cases hEq : col0 = col1
    · obtain ⟨a, b, ha, hb, hab⟩ := fin3_two_others col0
      exact ⟨a, b, a, b, ⟨ha.symm, hb.symm, hab⟩, ⟨ha.symm, hb.symm, hab⟩,
        ⟨by rw [← hEq]; exact hb.symm, by rw [← hEq]; exact ha.symm, hab.symm⟩,
        ⟨by rw [← hEq]; exact ha.symm, by rw [← hEq]; exact hb.symm, hab⟩⟩
    · obtain ⟨c3, hc30, hc31⟩ := fin3_third col0 col1 hEq
      exact ⟨col1, c3, col0, c3, ⟨hEq, hc30.symm, hc31.symm⟩, ⟨hEq, hc30.symm, hc31.symm⟩,
        ⟨hc31.symm, Ne.symm hEq, hc30⟩, ⟨Ne.symm hEq, hc31.symm, hc30.symm⟩⟩
  rcases ha01 with ⟨e01, he01⟩
  rcases ha12 with ⟨e12, he12⟩
  rcases ha23 with ⟨e23, he23⟩
  rcases ha30 with ⟨e30, he30⟩
  let c : E → Fin 3 := fun e =>
    if h : M.u e ∉ Q ∧ M.v e ∉ Q then c' (Sum.inr ⟨e, h⟩)
    else if e = f0 ∨ e = f1 then col0
    else if e = f2 ∨ e = f3 then col1
    else if e = e01 then q_c01
    else if e = e12 then q_c12
    else if e = e23 then q_c23
    else q_c30
  -- Verify c is a valid 3-edge-coloring at every vertex x : V!
  -- First note e01, e12, e23, e30, f0, f1, f2, f3 are the exact edges touching Q, all distinct!
  have hQ_edges : ∀ e : E, (M.u e ∈ Q ∧ M.v e ∈ Q) → e = e01 ∨ e = e12 ∨ e = e23 ∨ e = e30 := by
    intro e ⟨huQ, hvQ⟩
    have h_eq_pair : ∀ {a b : V} {ed : E}, ((M.u ed = a ∧ M.v ed = b) ∨ (M.u ed = b ∧ M.v ed = a)) →
        ((M.u e = a ∧ M.v e = b) ∨ (M.u e = b ∧ M.v e = a)) → e = ed := by
      intro a b ed hed he'
      apply hS e ed
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hed with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
      · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
      · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
      · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ hvQ
    rcases huQ with hu | hu | hu | hu <;> rcases hvQ with hv | hv | hv | hv
    · exact absurd (hu.trans hv.symm) (M.loopless e)
    · exact Or.inl (h_eq_pair he01 (Or.inl ⟨hu, hv⟩))
    · exact absurd ⟨e, Or.inl ⟨hu, hv⟩⟩ hno_diag02
    · exact Or.inr (Or.inr (Or.inr (h_eq_pair he30 (Or.inr ⟨hu, hv⟩))))
    · exact Or.inl (h_eq_pair he01 (Or.inr ⟨hu, hv⟩))
    · exact absurd (hu.trans hv.symm) (M.loopless e)
    · exact Or.inr (Or.inl (h_eq_pair he12 (Or.inl ⟨hu, hv⟩)))
    · exact absurd ⟨e, Or.inl ⟨hu, hv⟩⟩ hno_diag13
    · exact absurd ⟨e, Or.inr ⟨hu, hv⟩⟩ hno_diag02
    · exact Or.inr (Or.inl (h_eq_pair he12 (Or.inr ⟨hu, hv⟩)))
    · exact absurd (hu.trans hv.symm) (M.loopless e)
    · exact Or.inr (Or.inr (Or.inl (h_eq_pair he23 (Or.inl ⟨hu, hv⟩))))
    · exact Or.inr (Or.inr (Or.inr (h_eq_pair he30 (Or.inl ⟨hu, hv⟩))))
    · exact absurd ⟨e, Or.inr ⟨hu, hv⟩⟩ hno_diag13
    · exact Or.inr (Or.inr (Or.inl (h_eq_pair he23 (Or.inr ⟨hu, hv⟩))))
    · exact absurd (hu.trans hv.symm) (M.loopless e)
  have he_not_f : ∀ e : E, (M.u e ∈ Q ∧ M.v e ∈ Q) → e ≠ f0 ∧ e ≠ f1 ∧ e ≠ f2 ∧ e ≠ f3 := by
    intro e ⟨huQ, hvQ⟩
    have hnc : e ∉ M.cutEdges Q := by
      simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> contradiction
    rw [hcutQ] at hnc; push Not at hnc; exact hnc
  have hf_disj : f0 ≠ f2 ∧ f0 ≠ f3 ∧ f1 ≠ f2 ∧ f1 ≠ f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst h; rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf2_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq02 (h1.symm.trans h3)
      · exact hw0Q (by rw [← h2, h4]; simp [Q])
      · exact hw0Q (by rw [← h1, h3]; simp [Q])
      · exact hq02 (h2.symm.trans h4)
    · intro h; subst h; rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf3_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq03 (h1.symm.trans h3)
      · exact hw0Q (by rw [← h2, h4]; simp [Q])
      · exact hw0Q (by rw [← h1, h3]; simp [Q])
      · exact hq03 (h2.symm.trans h4)
    · intro h; subst h; rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf2_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq12 (h1.symm.trans h3)
      · exact hw1Q (by rw [← h2, h4]; simp [Q])
      · exact hw1Q (by rw [← h1, h3]; simp [Q])
      · exact hq12 (h2.symm.trans h4)
    · intro h; subst h; rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf3_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hq13 (h1.symm.trans h3)
      · exact hw1Q (by rw [← h2, h4]; simp [Q])
      · exact hw1Q (by rw [← h1, h3]; simp [Q])
      · exact hq13 (h2.symm.trans h4)
  have hQ_distinct : e01 ≠ e12 ∧ e01 ≠ e23 ∧ e01 ≠ e30 ∧ e12 ≠ e23 ∧ e12 ≠ e30 ∧ e23 ≠ e30 := by
    have hne_pair : ∀ {a b c d : V} {e1 e2 : E},
        ((M.u e1 = a ∧ M.v e1 = b) ∨ (M.u e1 = b ∧ M.v e1 = a)) →
        ((M.u e2 = c ∧ M.v e2 = d) ∨ (M.u e2 = d ∧ M.v e2 = c)) →
        (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) → e1 ≠ e2 := by
      intro a b c d e1 e2 h1 h2 hcd hdc heq
      rw [heq] at h1
      rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases h2 with ⟨r3, r4⟩ | ⟨r3, r4⟩
      · rcases hcd with h | h <;> [exact h (r1.symm.trans r3); exact h (r2.symm.trans r4)]
      · rcases hdc with h | h <;> [exact h (r1.symm.trans r3); exact h (r2.symm.trans r4)]
      · rcases hdc with h | h <;> [exact h (r2.symm.trans r4); exact h (r1.symm.trans r3)]
      · rcases hcd with h | h <;> [exact h (r2.symm.trans r4); exact h (r1.symm.trans r3)]
    exact ⟨
      hne_pair he01 he12 (Or.inl hq01) (Or.inl hq02),
      hne_pair he01 he23 (Or.inl hq02) (Or.inl hq03),
      hne_pair he01 he30 (Or.inl hq03) (Or.inr hq13),
      hne_pair he12 he23 (Or.inl hq12) (Or.inl hq13),
      hne_pair he12 he30 (Or.inl hq13) (Or.inl hq01.symm),
      hne_pair he23 he30 (Or.inl hq23) (Or.inl hq02.symm)⟩
  have hc_f0 : c f0 = col0 := by
    have hnot : ¬ (M.u f0 ∉ Q ∧ M.v f0 ∉ Q) := by
      rintro ⟨h1, h2⟩; rcases hf0_end with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [exact h1 (by simp [Q, ha]); exact h2 (by simp [Q, hb])]
    simp [c, hnot]
  have hc_f1 : c f1 = col0 := by
    have hnot : ¬ (M.u f1 ∉ Q ∧ M.v f1 ∉ Q) := by
      rintro ⟨h1, h2⟩; rcases hf1_end with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [exact h1 (by simp [Q, ha]); exact h2 (by simp [Q, hb])]
    simp [c, hnot]
  have hc_f2 : c f2 = col1 := by
    have hnot : ¬ (M.u f2 ∉ Q ∧ M.v f2 ∉ Q) := by
      rintro ⟨h1, h2⟩; rcases hf2_end with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [exact h1 (by simp [Q, ha]); exact h2 (by simp [Q, hb])]
    simp [c, hnot, hf_disj.1.symm, hf_disj.2.2.1.symm]
  have hc_f3 : c f3 = col1 := by
    have hnot : ¬ (M.u f3 ∉ Q ∧ M.v f3 ∉ Q) := by
      rintro ⟨h1, h2⟩; rcases hf3_end with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [exact h1 (by simp [Q, ha]); exact h2 (by simp [Q, hb])]
    simp [c, hnot, hf_disj.2.1.symm, hf_disj.2.2.2.symm]
  have he_inQ : ∀ {a b : V} {ed : E}, a ∈ Q → b ∈ Q → ((M.u ed = a ∧ M.v ed = b) ∨ (M.u ed = b ∧ M.v ed = a)) →
      M.u ed ∈ Q ∧ M.v ed ∈ Q := by
    intro a b ed ha hb h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha, hb]
  have h01Q := he_inQ (by simp [Q]) (by simp [Q]) he01
  have h12Q := he_inQ (by simp [Q]) (by simp [Q]) he12
  have h23Q := he_inQ (by simp [Q]) (by simp [Q]) he23
  have h30Q := he_inQ (by simp [Q]) (by simp [Q]) he30
  have hc_e01 : c e01 = q_c01 := by
    have hn := he_not_f e01 h01Q
    simp [c, h01Q.1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  have hc_e12 : c e12 = q_c12 := by
    have hn := he_not_f e12 h12Q
    simp [c, h12Q.1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hQ_distinct.1.symm]
  have hc_e23 : c e23 = q_c23 := by
    have hn := he_not_f e23 h23Q
    simp [c, h23Q.1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hQ_distinct.2.1.symm, hQ_distinct.2.2.2.1.symm]
  have hc_e30 : c e30 = q_c30 := by
    have hn := he_not_f e30 h30Q
    simp [c, h30Q.1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hQ_distinct.2.2.1.symm, hQ_distinct.2.2.2.2.1.symm, hQ_distinct.2.2.2.2.2.symm]
  refine ⟨c, ?_⟩
  intro x ea eb hea heb hne
  by_cases hxQ : x ∈ Q
  · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
    rcases hxQ with hx | hx | hx | hx
    · rw [hx] at hea heb
      have hmem : ∀ e, M.inc q0 e → e = f0 ∨ e = e01 ∨ e = e30 := fun e he => by
        rcases hf0_all e he with hQ' | hf0
        · rcases hQ_edges e hQ' with he' | he' | he' | he'
          · exact Or.inr (Or.inl he')
          · exfalso; rw [he'] at he; rcases he12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq01 (h3.symm.trans h1)
            · exact hq02 (h3.symm.trans h2)
            · exact hq02 (h3.symm.trans h1)
            · exact hq01 (h3.symm.trans h2)
          · exfalso; rw [he'] at he; rcases he23 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq02 (h3.symm.trans h1)
            · exact hq03 (h3.symm.trans h2)
            · exact hq03 (h3.symm.trans h1)
            · exact hq02 (h3.symm.trans h2)
          · exact Or.inr (Or.inr he')
        · exact Or.inl hf0
      rcases hmem ea hea with ha | ha | ha <;> rcases hmem eb heb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · rw [hc_f0, hc_e01]; exact hq0_ok.1
      · rw [hc_f0, hc_e30]; exact hq0_ok.2.1
      · rw [hc_e01, hc_f0]; exact hq0_ok.1.symm
      · exact absurd rfl hne
      · rw [hc_e01, hc_e30]; exact hq0_ok.2.2
      · rw [hc_e30, hc_f0]; exact hq0_ok.2.1.symm
      · rw [hc_e30, hc_e01]; exact hq0_ok.2.2.symm
      · exact absurd rfl hne
    · rw [hx] at hea heb
      have hmem : ∀ e, M.inc q1 e → e = f1 ∨ e = e01 ∨ e = e12 := fun e he => by
        rcases hf1_all e he with hQ' | hf1
        · rcases hQ_edges e hQ' with he' | he' | he' | he'
          · exact Or.inr (Or.inl he')
          · exact Or.inr (Or.inr he')
          · exfalso; rw [he'] at he; rcases he23 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq12 (h3.symm.trans h1)
            · exact hq13 (h3.symm.trans h2)
            · exact hq13 (h3.symm.trans h1)
            · exact hq12 (h3.symm.trans h2)
          · exfalso; rw [he'] at he; rcases he30 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq13 (h3.symm.trans h1)
            · exact hq01.symm (h3.symm.trans h2)
            · exact hq01.symm (h3.symm.trans h1)
            · exact hq13 (h3.symm.trans h2)
        · exact Or.inl hf1
      rcases hmem ea hea with ha | ha | ha <;> rcases hmem eb heb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · rw [hc_f1, hc_e01]; exact hq1_ok.1
      · rw [hc_f1, hc_e12]; exact hq1_ok.2.1
      · rw [hc_e01, hc_f1]; exact hq1_ok.1.symm
      · exact absurd rfl hne
      · rw [hc_e01, hc_e12]; exact hq1_ok.2.2
      · rw [hc_e12, hc_f1]; exact hq1_ok.2.1.symm
      · rw [hc_e12, hc_e01]; exact hq1_ok.2.2.symm
      · exact absurd rfl hne
    · rw [hx] at hea heb
      have hmem : ∀ e, M.inc q2 e → e = f2 ∨ e = e12 ∨ e = e23 := fun e he => by
        rcases hf2_all e he with hQ' | hf2
        · rcases hQ_edges e hQ' with he' | he' | he' | he'
          · exfalso; rw [he'] at he; rcases he01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq02.symm (h3.symm.trans h1)
            · exact hq12.symm (h3.symm.trans h2)
            · exact hq12.symm (h3.symm.trans h1)
            · exact hq02.symm (h3.symm.trans h2)
          · exact Or.inr (Or.inl he')
          · exact Or.inr (Or.inr he')
          · exfalso; rw [he'] at he; rcases he30 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq23 (h3.symm.trans h1)
            · exact hq02.symm (h3.symm.trans h2)
            · exact hq02.symm (h3.symm.trans h1)
            · exact hq23 (h3.symm.trans h2)
        · exact Or.inl hf2
      rcases hmem ea hea with ha | ha | ha <;> rcases hmem eb heb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · rw [hc_f2, hc_e12]; exact hq2_ok.1
      · rw [hc_f2, hc_e23]; exact hq2_ok.2.1
      · rw [hc_e12, hc_f2]; exact hq2_ok.1.symm
      · exact absurd rfl hne
      · rw [hc_e12, hc_e23]; exact hq2_ok.2.2
      · rw [hc_e23, hc_f2]; exact hq2_ok.2.1.symm
      · rw [hc_e23, hc_e12]; exact hq2_ok.2.2.symm
      · exact absurd rfl hne
    · rw [hx] at hea heb
      have hmem : ∀ e, M.inc q3 e → e = f3 ∨ e = e23 ∨ e = e30 := fun e he => by
        rcases hf3_all e he with hQ' | hf3
        · rcases hQ_edges e hQ' with he' | he' | he' | he'
          · exfalso; rw [he'] at he; rcases he01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq03.symm (h3.symm.trans h1)
            · exact hq13.symm (h3.symm.trans h2)
            · exact hq13.symm (h3.symm.trans h1)
            · exact hq03.symm (h3.symm.trans h2)
          · exfalso; rw [he'] at he; rcases he12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
            · exact hq13.symm (h3.symm.trans h1)
            · exact hq23.symm (h3.symm.trans h2)
            · exact hq23.symm (h3.symm.trans h1)
            · exact hq13.symm (h3.symm.trans h2)
          · exact Or.inr (Or.inl he')
          · exact Or.inr (Or.inr he')
        · exact Or.inl hf3
      rcases hmem ea hea with ha | ha | ha <;> rcases hmem eb heb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
      · exact absurd rfl hne
      · rw [hc_f3, hc_e23]; exact hq3_ok.1
      · rw [hc_f3, hc_e30]; exact hq3_ok.2.1
      · rw [hc_e23, hc_f3]; exact hq3_ok.1.symm
      · exact absurd rfl hne
      · rw [hc_e23, hc_e30]; exact hq3_ok.2.2
      · rw [hc_e30, hc_f3]; exact hq3_ok.2.1.symm
      · rw [hc_e30, hc_e23]; exact hq3_ok.2.2.symm
      · exact absurd rfl hne
  · -- x ∉ Q: case-split on whether ea and eb are external to Q!
    have hsp_at : ∀ e : E, M.inc x e → ¬(M.u e ∉ Q ∧ M.v e ∉ Q) →
        (e = f0 ∧ x = w0) ∨ (e = f1 ∧ x = w1) ∨ (e = f2 ∧ x = w2) ∨ (e = f3 ∧ x = w3) := by
      intro e he hnot
      have he_cut : e ∈ M.cutEdges Q := by
        simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with h | h
        · exact Or.inr ⟨by by_contra hv; exact hnot ⟨h ▸ hxQ, hv⟩, h ▸ hxQ⟩
        · exact Or.inl ⟨by by_contra hu; exact hnot ⟨hu, h ▸ hxQ⟩, h ▸ hxQ⟩
      rcases (hcutQ e).mp he_cut with heq | heq | heq | heq
      · left; refine ⟨heq, ?_⟩; rw [heq] at he; rcases hf0_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
        · exact absurd (by rw [← h3, h1]; simp [Q] : x ∈ Q) hxQ
        · exact h3.symm.trans h2
        · exact h3.symm.trans h1
        · exact absurd (by rw [← h3, h2]; simp [Q] : x ∈ Q) hxQ
      · right; left; refine ⟨heq, ?_⟩; rw [heq] at he; rcases hf1_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
        · exact absurd (by rw [← h3, h1]; simp [Q] : x ∈ Q) hxQ
        · exact h3.symm.trans h2
        · exact h3.symm.trans h1
        · exact absurd (by rw [← h3, h2]; simp [Q] : x ∈ Q) hxQ
      · right; right; left; refine ⟨heq, ?_⟩; rw [heq] at he; rcases hf2_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
        · exact absurd (by rw [← h3, h1]; simp [Q] : x ∈ Q) hxQ
        · exact h3.symm.trans h2
        · exact h3.symm.trans h1
        · exact absurd (by rw [← h3, h2]; simp [Q] : x ∈ Q) hxQ
      · right; right; right; refine ⟨heq, ?_⟩; rw [heq] at he; rcases hf3_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h3 | h3
        · exact absurd (by rw [← h3, h1]; simp [Q] : x ∈ Q) hxQ
        · exact h3.symm.trans h2
        · exact h3.symm.trans h1
        · exact absurd (by rw [← h3, h2]; simp [Q] : x ∈ Q) hxQ
    by_cases ha_out : M.u ea ∉ Q ∧ M.v ea ∉ Q <;> by_cases hb_out : M.u eb ∉ Q ∧ M.v eb ∉ Q
    · dsimp only [c]; rw [dif_pos ha_out, dif_pos hb_out]
      exact hc' ⟨x, hxQ⟩ (Sum.inr ⟨ea, ha_out⟩) (Sum.inr ⟨eb, hb_out⟩)
        (by rcases hea with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
        (by rcases heb with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
        (fun h => hne (congrArg Subtype.val (Sum.inr.inj h)))
    · have hca : c ea = c' (Sum.inr ⟨ea, ha_out⟩) := by dsimp only [c]; rw [dif_pos ha_out]
      rw [hca]
      rcases hsp_at eb heb hb_out with ⟨hb, hxw⟩ | ⟨hb, hxw⟩ | ⟨hb, hxw⟩ | ⟨hb, hxw⟩
      · rw [hb, hc_f0]; exact hc' ⟨x, hxQ⟩ (Sum.inr ⟨ea, ha_out⟩) (Sum.inl 0)
          (by rcases hea with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
          (Or.inl (Subtype.ext hxw.symm)) (by simp)
      · rw [hb, hc_f1]; exact hc' ⟨x, hxQ⟩ (Sum.inr ⟨ea, ha_out⟩) (Sum.inl 0)
          (by rcases hea with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
          (Or.inr (Subtype.ext hxw.symm)) (by simp)
      · rw [hb, hc_f2]; exact hc' ⟨x, hxQ⟩ (Sum.inr ⟨ea, ha_out⟩) (Sum.inl 1)
          (by rcases hea with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
          (Or.inl (Subtype.ext hxw.symm)) (by simp)
      · rw [hb, hc_f3]; exact hc' ⟨x, hxQ⟩ (Sum.inr ⟨ea, ha_out⟩) (Sum.inl 1)
          (by rcases hea with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
          (Or.inr (Subtype.ext hxw.symm)) (by simp)
    · have hcb : c eb = c' (Sum.inr ⟨eb, hb_out⟩) := by dsimp only [c]; rw [dif_pos hb_out]
      rw [hcb]
      rcases hsp_at ea hea ha_out with ⟨ha, hxw⟩ | ⟨ha, hxw⟩ | ⟨ha, hxw⟩ | ⟨ha, hxw⟩
      · rw [ha, hc_f0]; exact hc' ⟨x, hxQ⟩ (Sum.inl 0) (Sum.inr ⟨eb, hb_out⟩)
          (Or.inl (Subtype.ext hxw.symm))
          (by rcases heb with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]) (by simp)
      · rw [ha, hc_f1]; exact hc' ⟨x, hxQ⟩ (Sum.inl 0) (Sum.inr ⟨eb, hb_out⟩)
          (Or.inr (Subtype.ext hxw.symm))
          (by rcases heb with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]) (by simp)
      · rw [ha, hc_f2]; exact hc' ⟨x, hxQ⟩ (Sum.inl 1) (Sum.inr ⟨eb, hb_out⟩)
          (Or.inl (Subtype.ext hxw.symm))
          (by rcases heb with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]) (by simp)
      · rw [ha, hc_f3]; exact hc' ⟨x, hxQ⟩ (Sum.inl 1) (Sum.inr ⟨eb, hb_out⟩)
          (Or.inr (Subtype.ext hxw.symm))
          (by rcases heb with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]) (by simp)
    · exfalso
      rcases hsp_at ea hea ha_out with ⟨ha, hx1⟩ | ⟨ha, hx1⟩ | ⟨ha, hx1⟩ | ⟨ha, hx1⟩ <;>
      rcases hsp_at eb heb hb_out with ⟨hb, hx2⟩ | ⟨hb, hx2⟩ | ⟨hb, hx2⟩ | ⟨hb, hx2⟩
      · exact hne (ha.trans hb.symm)
      · exact hw01 (hx1.symm.trans hx2)
      · exact hw02 (hx1.symm.trans hx2)
      · exact hw30.symm (hx1.symm.trans hx2)
      · exact hw01.symm (hx1.symm.trans hx2)
      · exact hne (ha.trans hb.symm)
      · exact hw12 (hx1.symm.trans hx2)
      · exact hw13 (hx1.symm.trans hx2)
      · exact hw02.symm (hx1.symm.trans hx2)
      · exact hw12.symm (hx1.symm.trans hx2)
      · exact hne (ha.trans hb.symm)
      · exact hw23 (hx1.symm.trans hx2)
      · exact hw30 (hx1.symm.trans hx2)
      · exact hw13.symm (hx1.symm.trans hx2)
      · exact hw23.symm (hx1.symm.trans hx2)
      · exact hne (ha.trans hb.symm)
private lemma fin5_add1_ne_sub1 : ∀ i : Fin 5, i + 1 ≠ i - 1 := by decide
private lemma fin5_ne_add2 : ∀ i : Fin 5, i ≠ i + 2 := by decide
private lemma fin5_ne_sub2 : ∀ i : Fin 5, i ≠ i - 2 := by decide
private lemma fin5_add2_ne_sub2 : ∀ i : Fin 5, i + 2 ≠ i - 2 := by decide
private lemma fin5_add1_ne : ∀ i : Fin 5, i + 1 ≠ i := by decide
private lemma fin5_add2_ne : ∀ i : Fin 5, i + 2 ≠ i := by decide
private lemma fin5_cases_2 : ∀ i j : Fin 5, j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 → j = i + 2 ∨ j = i - 2 := by decide
private lemma fin5_cases_3 : ∀ i j : Fin 5, ¬ (j = i + 2 ∨ j = i - 2) → j = i ∨ j = i + 1 ∨ j = i - 1 := by decide
private lemma fin5_cases_4 : ∀ i j : Fin 5, j ≠ i → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by decide
private lemma fin5_add1_add1 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
private lemma fin5_sub2_add1 : ∀ i : Fin 5, i - 2 + 1 = i - 1 := by decide
private lemma fin5_sub1_add1 : ∀ i : Fin 5, i - 1 + 1 = i := by decide
private lemma fin5_add2_sub2 : ∀ i : Fin 5, i + 2 - 2 = i := by decide
private lemma fin5_sub2_add2 : ∀ i : Fin 5, i - 2 + 2 = i := by decide
private lemma fin5_add_add1 : ∀ a b : Fin 5, a + b + 1 = a + (b + 1) := by decide
private lemma fin5_sub_add1 : ∀ a b : Fin 5, a - (b + 1) + 1 = a - b := by decide
private lemma fin5_add_sub2 : ∀ a b : Fin 5, a + b - 2 = a + (b - 2) := by decide
private lemma fin5_add_sub2_add2 : ∀ a b : Fin 5, a + (b - 2) + 2 = a + b := by decide
private lemma fin5_add_add2_ne : ∀ a b : Fin 5, a + b + 2 ≠ a + (b - 2) := by decide
private lemma fin5_add2_add2 : ∀ a : Fin 5, a + 2 + 2 = a + 4 := by decide
private lemma fin5_add4_add2 : ∀ a : Fin 5, a + 4 + 2 = a + 1 := by decide

private def isPet10 (x y : Fin 10) : Bool :=
  (List.finRange 15).any fun k =>
    let p := petEdge k
    (p.1.1 == x.1 && p.2.1 == y.1) || (p.1.1 == y.1 && p.2.1 == x.1)

private lemma CubicMulti.adj_iff_exists_unique_edge {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hS : M.IsSimple) {x y : V} (h : M.adj x y) :
    ∃! e : E, (M.u e = x ∧ M.v e = y) ∨ (M.u e = y ∧ M.v e = x) := by
  rcases h with ⟨e, he⟩
  exact ⟨e, he, fun e' he' => hS e' e (by
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
    · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
    · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩)⟩

private lemma CubicMulti.colorable_of_n4_simple {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hS : M.IsSimple) (h4 : Fintype.card V = 4) : M.Colorable3 := by
  have heq : Nonempty (Fin 4 ≃ V) := ⟨(Fintype.equivFinOfCardEq h4).symm⟩
  obtain ⟨e⟩ := heq
  let col4 : Fin 4 → Fin 4 → Fin 3 := fun a b =>
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
    else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
    else 2
  have hcol4_ok : ∀ x a b : Fin 4, a ≠ x → b ≠ x → a ≠ b → col4 x a ≠ col4 x b := by decide
  have hcol4_sym : ∀ a b : Fin 4, col4 a b = col4 b a := by decide
  refine ⟨fun ed => col4 (e.symm (M.u ed)) (e.symm (M.v ed)), ?_⟩
  intro x e1 e2 h1 h2 hne
  have ho1 := M.other_end h1
  have ho2 := M.other_end h2
  let y1 := if M.u e1 = x then M.v e1 else M.u e1
  let y2 := if M.u e2 = x then M.v e2 else M.u e2
  have hy12 : y1 ≠ y2 := by
    intro heq'
    apply hne; apply hS e1 e2
    rcases ho1.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases ho2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Or.inl ⟨a1.trans a2.symm, b1.trans (heq'.trans b2.symm)⟩
    · exact Or.inr ⟨a1.trans b2.symm, b1.trans (heq'.trans a2.symm)⟩
    · exact Or.inr ⟨a1.trans (heq'.trans b2.symm), b1.trans a2.symm⟩
    · exact Or.inl ⟨a1.trans (heq'.trans a2.symm), b1.trans b2.symm⟩
  have hce1 : col4 (e.symm (M.u e1)) (e.symm (M.v e1)) = col4 (e.symm x) (e.symm y1) := by
    have hp := ho1.2; change (M.u e1 = x ∧ M.v e1 = y1) ∨ (M.u e1 = y1 ∧ M.v e1 = x) at hp
    rcases hp with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · rw [a1, b1]
    · rw [a1, b1]; exact hcol4_sym _ _
  have hce2 : col4 (e.symm (M.u e2)) (e.symm (M.v e2)) = col4 (e.symm x) (e.symm y2) := by
    have hp := ho2.2; change (M.u e2 = x ∧ M.v e2 = y2) ∨ (M.u e2 = y2 ∧ M.v e2 = x) at hp
    rcases hp with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rw [a2, b2]
    · rw [a2, b2]; exact hcol4_sym _ _
  dsimp only
  rw [hce1, hce2]
  exact hcol4_ok (e.symm x) (e.symm y1) (e.symm y2)
    (fun h => ho1.1 (e.symm.injective h))
    (fun h => ho2.1 (e.symm.injective h))
    (fun h => hy12 (e.symm.injective h))

private lemma CubicMulti.colorable_of_n6_simple_tf {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hS : M.IsSimple)
    (hTF : ∀ a b c : V, M.adj a b → M.adj b c → ¬ M.adj c a)
    (h6 : Fintype.card V = 6) : M.Colorable3 := by
  classical
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hVne
  let A : Finset V := Finset.univ.filter fun y => M.adj v0 y
  have hA3 : A.card = 3 := M.adj_card_eq_three hS v0
  let B : Finset V := Finset.univ \ A
  have hB3 : B.card = 3 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h6, hA3]
  have hnoA : ∀ a1 ∈ A, ∀ a2 ∈ A, ¬ M.adj a1 a2 := by
    intro a1 ha1 a2 ha2 hadj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact hTF v0 a1 a2 ha1 hadj (M.adj_symm ha2)
  have hA_to_B : ∀ a ∈ A, ∀ b ∈ B, M.adj a b := by
    intro a ha b hb
    have hsub : Finset.univ.filter (fun y => M.adj a y) ⊆ B := by
      intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hyA; exact hnoA a ha y hyA hy
    have heq : Finset.univ.filter (fun y => M.adj a y) = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [M.adj_card_eq_three hS a, hB3])
    have : b ∈ Finset.univ.filter (fun y => M.adj a y) := heq ▸ hb
    exact (Finset.mem_filter.mp this).2
  have hnoB : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ M.adj b1 b2 := by
    intro b1 hb1 b2 hb2 hadj
    have hsub : A ⊆ Finset.univ.filter (fun y => M.adj b1 y) := by
      intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact M.adj_symm (hA_to_B a ha b1 hb1)
    have heq : A = Finset.univ.filter (fun y => M.adj b1 y) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [M.adj_card_eq_three hS b1, hA3])
    have : b2 ∈ A := heq ▸ (by simp [hadj])
    exact (Finset.mem_sdiff.mp hb2).2 this
  obtain ⟨eA⟩ : Nonempty (↥A ≃ Fin 3) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA3])⟩
  obtain ⟨eB⟩ : Nonempty (↥B ≃ Fin 3) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB3])⟩
  let idx (x : V) : Fin 3 :=
    if h : x ∈ A then eA ⟨x, h⟩ else eB ⟨x, by simp [B, h]⟩
  refine ⟨fun ed => idx (M.u ed) + idx (M.v ed), ?_⟩
  intro x e1 e2 h1 h2 hne
  have ho1 := M.other_end h1
  have ho2 := M.other_end h2
  let y1 := if M.u e1 = x then M.v e1 else M.u e1
  let y2 := if M.u e2 = x then M.v e2 else M.u e2
  have hy12 : y1 ≠ y2 := by
    intro heq'; apply hne; apply hS e1 e2
    rcases ho1.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases ho2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Or.inl ⟨a1.trans a2.symm, b1.trans (heq'.trans b2.symm)⟩
    · exact Or.inr ⟨a1.trans b2.symm, b1.trans (heq'.trans a2.symm)⟩
    · exact Or.inr ⟨a1.trans (heq'.trans b2.symm), b1.trans a2.symm⟩
    · exact Or.inl ⟨a1.trans (heq'.trans a2.symm), b1.trans b2.symm⟩
  have hsum1 : idx (M.u e1) + idx (M.v e1) = idx x + idx y1 := by
    have hp := ho1.2; change (M.u e1 = x ∧ M.v e1 = y1) ∨ (M.u e1 = y1 ∧ M.v e1 = x) at hp
    rcases hp with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · rw [a1, b1]
    · rw [a1, b1, add_comm]
  have hsum2 : idx (M.u e2) + idx (M.v e2) = idx x + idx y2 := by
    have hp := ho2.2; change (M.u e2 = x ∧ M.v e2 = y2) ∨ (M.u e2 = y2 ∧ M.v e2 = x) at hp
    rcases hp with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rw [a2, b2]
    · rw [a2, b2, add_comm]
  dsimp only
  rw [hsum1, hsum2]
  intro heq_sum
  have hidx_eq : idx y1 = idx y2 := add_left_cancel heq_sum
  by_cases hxA : x ∈ A
  · have hy1A : y1 ∉ A := fun h => hnoA x hxA y1 h ⟨e1, ho1.2⟩
    have hy2A : y2 ∉ A := fun h => hnoA x hxA y2 h ⟨e2, ho2.2⟩
    simp only [idx, dif_neg hy1A, dif_neg hy2A] at hidx_eq
    exact hy12 (congrArg Subtype.val (eB.injective hidx_eq))
  · have hxB : x ∈ B := by simp [B, hxA]
    have hy1A : y1 ∈ A := by by_contra h; exact hnoB x hxB y1 (by simp [B, h]) ⟨e1, ho1.2⟩
    have hy2A : y2 ∈ A := by by_contra h; exact hnoB x hxB y2 (by simp [B, h]) ⟨e2, ho2.2⟩
    simp only [idx, dif_pos hy1A, dif_pos hy2A] at hidx_eq
    exact hy12 (congrArg Subtype.val (eA.injective hidx_eq))

private lemma CubicMulti.colorable_le8 :
    ∀ (n : Nat), n ≤ 8 →
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
        Fintype.card V = n → ∀ (M : CubicMulti V E), M.Bridgeless → M.Colorable3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn8 V E _ _ _ _ hcard M hB
    classical
    have hev := M.card_even
    by_cases hn0 : n = 0
    · refine ⟨fun _ => 0, fun x => ?_⟩
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      exact this.elim x
    · by_cases hn2 : n = 2
      · have hE3 : Fintype.card E = 3 := by omega
        obtain ⟨eE⟩ : Nonempty (E ≃ Fin 3) := ⟨Fintype.equivFinOfCardEq hE3⟩
        exact ⟨eE, fun _ e1 e2 _ _ hne h => hne (eE.injective h)⟩
      · have hn4 : 4 ≤ n := by omega
        by_cases h2cut : ∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧ (M.cutEdges S).card = 2
        · rcases h2cut with ⟨S, hlo, hhi, hcut⟩
          exact M.colorable_of_two_cut hB S hlo hhi hcut (fun W F _ _ _ _ hlt N hNB =>
            ih (Fintype.card W) (by omega) (by omega) W F rfl N hNB)
        · push Not at h2cut
          have hS : M.IsSimple := M.simple_of_no_two_cut hB (by omega) h2cut
          by_cases hn4eq : n = 4
          · exact M.colorable_of_n4_simple hS (hcard.trans hn4eq)
          · have hn6 : 6 ≤ n := by omega
            by_cases h3cut : ∃ S : Finset V, 3 ≤ S.card ∧ S.card + 3 ≤ Fintype.card V ∧ (M.cutEdges S).card = 3
            · rcases h3cut with ⟨S, hlo, hhi, hcut⟩
              exact M.colorable_of_three_cut hB S hlo hhi hcut (fun W F _ _ _ _ hlt N hNB =>
                ih (Fintype.card W) (by omega) (by omega) W F rfl N hNB)
            · push Not at h3cut
              have hTF := M.triFree_of_no_three_cut hB (by omega) h3cut
              by_cases hn6eq : n = 6
              · exact M.colorable_of_n6_simple_tf hS hTF (hcard.trans hn6eq)
              · -- n = 8: must have a 4-cycle by pigeonhole!
                have hn8eq : n = 8 := by omega
                have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
                obtain ⟨v0⟩ := hVne
                let A : Finset V := Finset.univ.filter fun y => M.adj v0 y
                have hA3 : A.card = 3 := M.adj_card_eq_three hS v0
                have hv0A : v0 ∉ A := by simp [A]; exact fun h => M.ne_of_adj h rfl
                let B : Finset V := (Finset.univ \ A).erase v0
                have hB4 : B.card = 4 := by
                  have h1 : (Finset.univ \ A).card = 5 := by
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hn8eq, hA3]
                  have hv0in : v0 ∈ Finset.univ \ A := by simp [hv0A]
                  have := Finset.card_erase_add_one hv0in
                  dsimp only [B]; omega
                -- Each a ∈ A has 2 neighbors in B, so sum = 6 > 4 = B.card -> some b ∈ B has >= 2 neighbors in A!
                have hdeg_inB : ∀ a ∈ A, (B.filter fun b => M.adj a b).card = 2 := by
                  intro a ha
                  have hav0 : M.adj v0 a := (Finset.mem_filter.mp ha).2
                  have hsub : Finset.univ.filter (fun y => M.adj a y) ⊆ insert v0 B := by
                    intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                    by_cases hyv0 : y = v0
                    · simp [hyv0]
                    · simp only [Finset.mem_insert, B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
                      right; refine ⟨hyv0, fun hyA => ?_⟩
                      exact hTF v0 a y hav0 hy (M.adj_symm (Finset.mem_filter.mp hyA).2)
                  have heq : B.filter (fun b => M.adj a b) = (Finset.univ.filter fun y => M.adj a y).erase v0 := by
                    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨hyB, hay⟩; exact ⟨(Finset.mem_erase.mp hyB).1, hay⟩
                    · rintro ⟨hyne, hay⟩
                      have hyin := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩)
                      simp only [Finset.mem_insert] at hyin
                      exact ⟨hyin.resolve_left hyne, hay⟩
                  rw [heq]
                  have hv0mem : v0 ∈ Finset.univ.filter fun y => M.adj a y := by simp [M.adj_symm hav0]
                  have h3 := M.adj_card_eq_three hS a
                  have := Finset.card_erase_add_one hv0mem; omega
                have hsum6 : ∑ b ∈ B, (A.filter fun a => M.adj a b).card = 6 := by
                  have hswap : ∑ b ∈ B, (A.filter fun a => M.adj a b).card =
                      ∑ a ∈ A, (B.filter fun b => M.adj a b).card := by
                    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                    rw [Finset.sum_comm]
                  rw [hswap, Finset.sum_congr rfl hdeg_inB, Finset.sum_const, hA3]; rfl
                have hex_b : ∃ b ∈ B, 2 ≤ (A.filter fun a => M.adj a b).card := by
                  by_contra hall; push Not at hall
                  have hle : ∑ b ∈ B, (A.filter fun a => M.adj a b).card ≤ ∑ _b ∈ B, 1 :=
                    Finset.sum_le_sum fun b hb => by have := hall b hb; omega
                  simp [hB4] at hle; omega
                obtain ⟨b, hbB, hb2⟩ := hex_b
                obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter fun a => M.adj a b).card)
                simp only [Finset.mem_filter] at ha1 ha2
                have hv0a1 : M.adj v0 a1 := (Finset.mem_filter.mp ha1.1).2
                have hv0a2 : M.adj v0 a2 := (Finset.mem_filter.mp ha2.1).2
                have hbv0 : b ≠ v0 := (Finset.mem_erase.mp hbB).1
                have hbA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hbB).2).2
                exact M.c4_reduce hB hS hTF h3cut (by omega) (by omega)
                  v0 a1 b a2
                  (M.ne_of_adj hv0a1) hbv0.symm (M.ne_of_adj hv0a2)
                  (M.ne_of_adj ha1.2) ha12 (M.ne_of_adj ha2.2).symm
                  hv0a1 ha1.2 (M.adj_symm ha2.2) (M.adj_symm hv0a2)
                  (fun W F _ _ _ _ hlt N hNB => ih (Fintype.card W) (by omega) (by omega) W F rfl N hNB)

private lemma CubicMulti.colorable10_or_petersen {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : CubicMulti V E) (hB : M.Bridgeless) (h10 : Fintype.card V = 10) :
    M.Colorable3 ∨ (M.IsSimple ∧ ∃ e : Fin 10 ≃ V, ∀ x y : Fin 10, M.adj (e x) (e y) ↔ isPet10 x y = true) := by
  classical
  have hIH : ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card W < Fintype.card V → ∀ N : CubicMulti W F, N.Bridgeless → N.Colorable3 := by
    intro W F _ _ _ _ hlt N hNB
    have hev := N.card_even
    exact CubicMulti.colorable_le8 (Fintype.card W) (by omega) W F rfl N hNB
  by_cases h2cut : ∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧ (M.cutEdges S).card = 2
  · rcases h2cut with ⟨S, hlo, hhi, hcut⟩
    exact Or.inl (M.colorable_of_two_cut hB S hlo hhi hcut hIH)
  · push Not at h2cut
    have hS : M.IsSimple := M.simple_of_no_two_cut hB (by omega) h2cut
    by_cases h3cut : ∃ S : Finset V, 3 ≤ S.card ∧ S.card + 3 ≤ Fintype.card V ∧ (M.cutEdges S).card = 3
    · rcases h3cut with ⟨S, hlo, hhi, hcut⟩
      exact Or.inl (M.colorable_of_three_cut hB S hlo hhi hcut hIH)
    · push Not at h3cut
      have hTF := M.triFree_of_no_three_cut hB (by omega) h3cut
      by_cases hC4 : ∃ q0 q1 q2 q3 : V, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
          M.adj q0 q1 ∧ M.adj q1 q2 ∧ M.adj q2 q3 ∧ M.adj q3 q0
      · rcases hC4 with ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, ha30⟩
        exact Or.inl (M.c4_reduce hB hS hTF h3cut (by omega) (by omega) q0 q1 q2 q3 h01 h02 h03 h12 h13 h23 ha01 ha12 ha23 ha30 hIH)
      · -- Girth >= 5 on 10 vertices => unique Petersen graph!
        right; refine ⟨hS, ?_⟩
        have hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → M.adj a b → M.adj b c → M.adj c d → ¬ M.adj d a := by
          intro a b c d hac hbd hab hbc hcd hda
          exact hC4 ⟨a, b, c, d, M.ne_of_adj hab, hac, (M.ne_of_adj hda).symm,
            M.ne_of_adj hbc, hbd, M.ne_of_adj hcd, hab, hbc, hcd, hda⟩
        -- Step 1: find a 5-cycle (c0, c1, c2, c3, c4)
        have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v0⟩ := hVne
        have h3v0 : (Finset.univ.filter fun y : V => M.adj v0 y).card = 3 := M.adj_card_eq_three hS v0
        obtain ⟨a0, a1, a2, ha01, ha02, ha12, hA_eq⟩ := Finset.card_eq_three.mp h3v0
        have hv0a0 : M.adj v0 a0 := (Finset.mem_filter.mp (hA_eq.symm ▸ (by simp : a0 ∈ ({a0, a1, a2} : Finset V)))).2
        have hv0a1 : M.adj v0 a1 := (Finset.mem_filter.mp (hA_eq.symm ▸ (by simp : a1 ∈ ({a0, a1, a2} : Finset V)))).2
        have hv0a2 : M.adj v0 a2 := (Finset.mem_filter.mp (hA_eq.symm ▸ (by simp : a2 ∈ ({a0, a1, a2} : Finset V)))).2
        have hNa_other : ∀ a : V, M.adj v0 a →
            ∃ b1 b2 : V, b1 ≠ b2 ∧ b1 ≠ v0 ∧ b2 ≠ v0 ∧ M.adj a b1 ∧ M.adj a b2 ∧
              Finset.univ.filter (fun y => M.adj a y) = {v0, b1, b2} := by
          intro a ha
          have hv0in : v0 ∈ Finset.univ.filter fun y => M.adj a y := by simp [M.adj_symm ha]
          have h2 : ((Finset.univ.filter fun y => M.adj a y).erase v0).card = 2 := by
            have := Finset.card_erase_add_one hv0in; rw [M.adj_card_eq_three hS a] at this; omega
          obtain ⟨b1, b2, hb12, heq⟩ := Finset.card_eq_two.mp h2
          have hb1 : b1 ≠ v0 ∧ M.adj a b1 := by
            have := Finset.mem_erase.mp (heq ▸ by simp : b1 ∈ (Finset.univ.filter fun y => M.adj a y).erase v0)
            exact ⟨this.1, (Finset.mem_filter.mp this.2).2⟩
          have hb2 : b2 ≠ v0 ∧ M.adj a b2 := by
            have := Finset.mem_erase.mp (heq ▸ by simp : b2 ∈ (Finset.univ.filter fun y => M.adj a y).erase v0)
            exact ⟨this.1, (Finset.mem_filter.mp this.2).2⟩
          refine ⟨b1, b2, hb12, hb1.1, hb2.1, hb1.2, hb2.2, ?_⟩
          rw [← heq, Finset.insert_erase hv0in]
        obtain ⟨b00, b01, hb0_ne, hb00_v0, hb01_v0, ha0b00, ha0b01, hNa0⟩ := hNa_other a0 hv0a0
        obtain ⟨b10, b11, hb1_ne, hb10_v0, hb11_v0, ha1b10, ha1b11, hNa1⟩ := hNa_other a1 hv0a1
        obtain ⟨b20, b21, hb2_ne, hb20_v0, hb21_v0, ha2b20, ha2b21, hNa2⟩ := hNa_other a2 hv0a2
        -- All 10 vertices are in S10 = {v0,a0,a1,a2,b00,b01,b10,b11,b20,b21}, pairwise distinct -> covers univ!
        -- In particular b00 has a neighbor x ≠ a0, which MUST be in {b10, b11, b20, b21}!
        have hNb00 : ((Finset.univ.filter fun y => M.adj b00 y).erase a0).Nonempty := by
          rw [← Finset.card_pos]
          have ha0in : a0 ∈ Finset.univ.filter fun y => M.adj b00 y := by simp [M.adj_symm ha0b00]
          have := Finset.card_erase_add_one ha0in; rw [M.adj_card_eq_three hS b00] at this; omega
        obtain ⟨x, hx⟩ := hNb00
        rw [Finset.mem_erase, Finset.mem_filter] at hx
        have hxa0 : x ≠ a0 := hx.1
        have hb00x : M.adj b00 x := hx.2.2
        -- Every vertex y ∈ V is in S10 (since 10 distinct vertices in V of card 10)!
        let L10 : List V := [v0, a0, a1, a2, b00, b01, b10, b11, b20, b21]
        have hL10_nd : L10.Nodup := by
          have hv0a : ∀ a, M.adj v0 a → v0 ≠ a := fun a h => M.ne_of_adj h
          have ha_not_adj : ∀ u w, M.adj v0 u → M.adj v0 w → ¬ M.adj u w := fun u w hu hw h => hTF v0 u w hu h (M.adj_symm hw)
          have hb_ne_a : ∀ a b a', M.adj v0 a → M.adj a b → b ≠ v0 → M.adj v0 a' → b ≠ a' := by
            intro a b a' ha hab hbv0 ha' hba'
            rw [hba'] at hab
            by_cases h : a = a'
            · subst h; exact M.ne_of_adj hab rfl
            · exact ha_not_adj a a' ha ha' hab
          have hb_disj : ∀ a b a' b', M.adj v0 a → M.adj v0 a' → a ≠ a' → M.adj a b → M.adj a' b' → b ≠ v0 → b ≠ b' := by
            intro a b a' b' ha ha' hne hab ha'b' hbv0 hbb'
            rw [← hbb'] at ha'b'
            exact hno4 v0 a b a' hbv0.symm hne ha hab (M.adj_symm ha'b') (M.adj_symm ha')
          simp only [L10, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨hv0a a0 hv0a0, hv0a a1 hv0a1, hv0a a2 hv0a2, hb00_v0.symm, hb01_v0.symm, hb10_v0.symm, hb11_v0.symm, hb20_v0.symm, hb21_v0.symm⟩,
            ⟨ha01, ha02, (hb_ne_a a0 b00 a0 hv0a0 ha0b00 hb00_v0 hv0a0).symm, (hb_ne_a a0 b01 a0 hv0a0 ha0b01 hb01_v0 hv0a0).symm,
              (hb_ne_a a1 b10 a0 hv0a1 ha1b10 hb10_v0 hv0a0).symm, (hb_ne_a a1 b11 a0 hv0a1 ha1b11 hb11_v0 hv0a0).symm,
              (hb_ne_a a2 b20 a0 hv0a2 ha2b20 hb20_v0 hv0a0).symm, (hb_ne_a a2 b21 a0 hv0a2 ha2b21 hb21_v0 hv0a0).symm⟩,
            ⟨ha12, (hb_ne_a a0 b00 a1 hv0a0 ha0b00 hb00_v0 hv0a1).symm, (hb_ne_a a0 b01 a1 hv0a0 ha0b01 hb01_v0 hv0a1).symm,
              (hb_ne_a a1 b10 a1 hv0a1 ha1b10 hb10_v0 hv0a1).symm, (hb_ne_a a1 b11 a1 hv0a1 ha1b11 hb11_v0 hv0a1).symm,
              (hb_ne_a a2 b20 a1 hv0a2 ha2b20 hb20_v0 hv0a1).symm, (hb_ne_a a2 b21 a1 hv0a2 ha2b21 hb21_v0 hv0a1).symm⟩,
            ⟨(hb_ne_a a0 b00 a2 hv0a0 ha0b00 hb00_v0 hv0a2).symm, (hb_ne_a a0 b01 a2 hv0a0 ha0b01 hb01_v0 hv0a2).symm,
              (hb_ne_a a1 b10 a2 hv0a1 ha1b10 hb10_v0 hv0a2).symm, (hb_ne_a a1 b11 a2 hv0a1 ha1b11 hb11_v0 hv0a2).symm,
              (hb_ne_a a2 b20 a2 hv0a2 ha2b20 hb20_v0 hv0a2).symm, (hb_ne_a a2 b21 a2 hv0a2 ha2b21 hb21_v0 hv0a2).symm⟩,
            ⟨hb0_ne, hb_disj a0 b00 a1 b10 hv0a0 hv0a1 ha01 ha0b00 ha1b10 hb00_v0, hb_disj a0 b00 a1 b11 hv0a0 hv0a1 ha01 ha0b00 ha1b11 hb00_v0,
              hb_disj a0 b00 a2 b20 hv0a0 hv0a2 ha02 ha0b00 ha2b20 hb00_v0, hb_disj a0 b00 a2 b21 hv0a0 hv0a2 ha02 ha0b00 ha2b21 hb00_v0⟩,
            ⟨hb_disj a0 b01 a1 b10 hv0a0 hv0a1 ha01 ha0b01 ha1b10 hb01_v0, hb_disj a0 b01 a1 b11 hv0a0 hv0a1 ha01 ha0b01 ha1b11 hb01_v0,
              hb_disj a0 b01 a2 b20 hv0a0 hv0a2 ha02 ha0b01 ha2b20 hb01_v0, hb_disj a0 b01 a2 b21 hv0a0 hv0a2 ha02 ha0b01 ha2b21 hb01_v0⟩,
            ⟨hb1_ne, hb_disj a1 b10 a2 b20 hv0a1 hv0a2 ha12 ha1b10 ha2b20 hb10_v0, hb_disj a1 b10 a2 b21 hv0a1 hv0a2 ha12 ha1b10 ha2b21 hb10_v0⟩,
            ⟨hb_disj a1 b11 a2 b20 hv0a1 hv0a2 ha12 ha1b11 ha2b20 hb11_v0, hb_disj a1 b11 a2 b21 hv0a1 hv0a2 ha12 ha1b11 ha2b21 hb11_v0⟩,
            hb2_ne⟩
        have hx_mem : x ∈ L10 := by
          have hcardL : L10.toFinset.card = 10 := by rw [List.toFinset_card_of_nodup hL10_nd]; rfl
          have huniv : L10.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcardL, h10])
          exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
        -- Extract a 5-cycle (c : Fin 5 → V)!
        have hexC5 : ∃ c : Fin 5 → V, Function.Injective c ∧ ∀ i : Fin 5, M.adj (c i) (c (i + 1)) := by
          have hbuild : ∀ (a' : V), M.adj v0 a' → a' ≠ a0 → M.adj a' x →
              ∃ c : Fin 5 → V, Function.Injective c ∧ ∀ i : Fin 5, M.adj (c i) (c (i + 1)) := by
            intro a' ha' hne' ha'x
            let c : Fin 5 → V := fun i => match i with
              | 0 => v0 | 1 => a0 | 2 => b00 | 3 => x | 4 => a'
            have hx_v0 : x ≠ v0 := fun h => by rw [h] at hb00x; exact hTF v0 a0 b00 hv0a0 ha0b00 hb00x
            have hx_a' : x ≠ a' := (M.ne_of_adj ha'x).symm
            have hb00_a' : b00 ≠ a' := fun h => hTF v0 a0 a' hv0a0 (h ▸ ha0b00) (M.adj_symm ha')
            refine ⟨c, ?_, ?_⟩
            · intro i j hij
              fin_cases i <;> fin_cases j <;> dsimp only [c] at hij ⊢
              all_goals first | rfl | exact absurd hij (M.ne_of_adj hv0a0) | exact absurd hij.symm (M.ne_of_adj hv0a0) |
                exact absurd hij hb00_v0.symm | exact absurd hij.symm hb00_v0.symm |
                exact absurd hij hx_v0.symm | exact absurd hij.symm hx_v0.symm |
                exact absurd hij (M.ne_of_adj ha') | exact absurd hij.symm (M.ne_of_adj ha') |
                exact absurd hij (M.ne_of_adj ha0b00) | exact absurd hij.symm (M.ne_of_adj ha0b00) |
                exact absurd hij hxa0.symm | exact absurd hij.symm hxa0.symm |
                exact absurd hij hne'.symm | exact absurd hij.symm hne'.symm |
                exact absurd hij (M.ne_of_adj hb00x) | exact absurd hij.symm (M.ne_of_adj hb00x) |
                exact absurd hij hb00_a' | exact absurd hij.symm hb00_a' |
                exact absurd hij hx_a' | exact absurd hij.symm hx_a'
            · intro i; fin_cases i <;> dsimp only [c]
              · exact hv0a0
              · exact ha0b00
              · exact hb00x
              · exact M.adj_symm ha'x
              · exact M.adj_symm ha'
          simp only [L10, List.mem_cons, List.not_mem_nil, or_false] at hx_mem
          rcases hx_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
          · rw [hx] at hb00x; exact absurd hb00x (hTF v0 a0 b00 hv0a0 ha0b00)
          · exact absurd hx hxa0
          · rw [hx] at hb00x; exact absurd (M.adj_symm hv0a1) (hno4 v0 a0 b00 a1 hb00_v0.symm ha01 hv0a0 ha0b00 hb00x)
          · rw [hx] at hb00x; exact absurd (M.adj_symm hv0a2) (hno4 v0 a0 b00 a2 hb00_v0.symm ha02 hv0a0 ha0b00 hb00x)
          · rw [hx] at hb00x; exact absurd rfl (M.ne_of_adj hb00x)
          · rw [hx] at hb00x; exact absurd (M.adj_symm ha0b01) (hTF a0 b00 b01 ha0b00 hb00x)
          · exact hbuild a1 hv0a1 ha01.symm (hx.symm ▸ ha1b10)
          · exact hbuild a1 hv0a1 ha01.symm (hx.symm ▸ ha1b11)
          · exact hbuild a2 hv0a2 ha02.symm (hx.symm ▸ ha2b20)
          · exact hbuild a2 hv0a2 ha02.symm (hx.symm ▸ ha2b21)
        -- Step 2: From 5-cycle c : Fin 5 → V, get unique external neighbors w : Fin 5 → V -> exact Petersen!
        obtain ⟨c, hc_inj, hc_adj⟩ := hexC5
        have hcw : ∀ i : Fin 5, ∃ w : V, M.adj (c i) w ∧ w ≠ c (i + 1) ∧ w ≠ c (i - 1) := by
          intro i
          have hsub : ({c (i + 1), c (i - 1)} : Finset V) ⊆ Finset.univ.filter fun y => M.adj (c i) y := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hy with rfl | rfl
            · exact hc_adj i
            · have h1 := hc_adj (i - 1); simp at h1; exact M.adj_symm h1
          have hne_pm : c (i + 1) ≠ c (i - 1) := fun h => fin5_add1_ne_sub1 i (hc_inj h)
          have hrem : ((Finset.univ.filter fun y => M.adj (c i) y) \ {c (i + 1), c (i - 1)}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, M.adj_card_eq_three hS (c i), Finset.card_pair hne_pm]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
          have hw_mem : w ∈ (Finset.univ.filter fun y => M.adj (c i) y) \ {c (i + 1), c (i - 1)} := by rw [hw_eq]; simp
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw_mem
          exact ⟨w, hw_mem.1.2, fun h => hw_mem.2 (Or.inl h), fun h => hw_mem.2 (Or.inr h)⟩
        choose w hw_adj hw_ne1 hw_ne4 using hcw
        have hcw_disj : ∀ i j : Fin 5, w i ≠ c j := by
          intro i j heq
          have hadj : M.adj (c i) (c j) := heq ▸ hw_adj i
          have hdiff : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 := by
            refine ⟨fun h => M.ne_of_adj hadj (by rw [h]), fun h => hw_ne1 i (heq.trans (by rw [h])), fun h => hw_ne4 i (heq.trans (by rw [h]))⟩
          have hcases : j = i + 2 ∨ j = i - 2 := fin5_cases_2 i j hdiff
          rcases hcases with rfl | rfl
          · exact hTF (c i) (c (i + 1)) (c (i + 2)) (hc_adj i) (by rw [← fin5_add1_add1 i]; exact hc_adj (i + 1)) (M.adj_symm hadj)
          · have h1 := hc_adj (i - 2)
            have h2 := hc_adj (i - 1)
            rw [fin5_sub2_add1 i] at h1; rw [fin5_sub1_add1 i] at h2
            exact hTF (c (i - 2)) (c (i - 1)) (c i) h1 h2 hadj
        have hw_inj : Function.Injective w := by
          intro i j heq
          by_contra hne
          have hadj_i : M.adj (c i) (w i) := hw_adj i
          have hadj_j : M.adj (c j) (w i) := heq ▸ hw_adj j
          have hcases : j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := fin5_cases_4 i j (Ne.symm hne)
          rcases hcases with rfl | rfl | rfl | rfl
          · exact hTF (c i) (c (i + 1)) (w i) (hc_adj i) hadj_j (M.adj_symm hadj_i)
          · have h1 := hc_adj (i - 1); simp at h1
            exact hTF (c (i - 1)) (c i) (w i) h1 hadj_i (M.adj_symm hadj_j)
          · exact hno4 (c i) (c (i + 1)) (c (i + 2)) (w i)
              (fun h => fin5_ne_add2 i (hc_inj h))
              (hcw_disj i (i + 1)).symm
              (hc_adj i) (by rw [← fin5_add1_add1 i]; exact hc_adj (i + 1)) hadj_j (M.adj_symm hadj_i)
          · have h1 := hc_adj (i - 2); have h2 := hc_adj (i - 1)
            rw [fin5_sub2_add1 i] at h1; rw [fin5_sub1_add1 i] at h2
            exact hno4 (c (i - 2)) (c (i - 1)) (c i) (w i)
              (fun h => fin5_ne_sub2 i (hc_inj h).symm)
              (hcw_disj i (i - 1)).symm
              h1 h2 hadj_i (M.adj_symm hadj_j)
        let eFun : Fin 10 → V := fun x =>
          if h : x.1 < 5 then c ⟨x.1, h⟩ else w ⟨x.1 - 5, by omega⟩
        have heFun_inj : Function.Injective eFun := by
          intro x y hxy
          dsimp only [eFun] at hxy
          by_cases hx : x.1 < 5 <;> by_cases hy : y.1 < 5
          · rw [dif_pos hx, dif_pos hy] at hxy
            exact Fin.ext (by simpa using congrArg Fin.val (hc_inj hxy))
          · rw [dif_pos hx, dif_neg hy] at hxy
            exact absurd hxy.symm (hcw_disj _ _)
          · rw [dif_neg hx, dif_pos hy] at hxy
            exact absurd hxy (hcw_disj _ _)
          · rw [dif_neg hx, dif_neg hy] at hxy
            have := hw_inj hxy; have hval := congrArg Fin.val this; dsimp only at hval; exact Fin.ext (by omega)
        let e : Fin 10 ≃ V := Equiv.ofBijective eFun
          ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heFun_inj, by rw [Fintype.card_fin, h10]⟩)
        -- Every w_i is adjacent to c_i, w_{i+2}, w_{i-2} (and NOTHING else)!
        have hw_nbrs : ∀ i : Fin 5, Finset.univ.filter (fun y => M.adj (w i) y) = {c i, w (i + 2), w (i - 2)} := by
          intro i
          have hsub : Finset.univ.filter (fun y => M.adj (w i) y) ⊆ {c i, w (i + 2), w (i - 2)} := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            obtain ⟨z, rfl⟩ := e.surjective y
            by_cases hz : z.1 < 5
            · have hez : e z = c ⟨z.1, hz⟩ := by change eFun z = _; simp [eFun, hz]
              rw [hez] at hy ⊢
              by_cases hzi : (⟨z.1, hz⟩ : Fin 5) = i
              · simp [hzi]
              · exfalso
                let j : Fin 5 := ⟨z.1, hz⟩
                change M.adj (w i) (c j) at hy
                have hcases : j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := fin5_cases_4 i j hzi
                rcases hcases with hj | hj | hj | hj
                · rw [hj] at hy; exact hTF (c i) (c (i + 1)) (w i) (hc_adj i) (M.adj_symm hy) (M.adj_symm (hw_adj i))
                · rw [hj] at hy; have h1 := hc_adj (i - 1); simp at h1
                  exact hTF (c (i - 1)) (c i) (w i) h1 (hw_adj i) hy
                · rw [hj] at hy
                  exact hno4 (c i) (c (i + 1)) (c (i + 2)) (w i)
                    (fun h => fin5_ne_add2 i (hc_inj h))
                    (hcw_disj i (i + 1)).symm
                    (hc_adj i) (by rw [← fin5_add1_add1 i]; exact hc_adj (i + 1)) (M.adj_symm hy) (M.adj_symm (hw_adj i))
                · rw [hj] at hy
                  have h1 := hc_adj (i - 2); have h2 := hc_adj (i - 1)
                  rw [fin5_sub2_add1 i] at h1; rw [fin5_sub1_add1 i] at h2
                  exact hno4 (c (i - 2)) (c (i - 1)) (c i) (w i)
                    (fun h => fin5_ne_sub2 i (hc_inj h).symm)
                    (hcw_disj i (i - 1)).symm h1 h2 (hw_adj i) hy
            · let j : Fin 5 := ⟨z.1 - 5, by omega⟩
              have hez : e z = w j := by change eFun z = w j; simp [eFun, hz, j]
              rw [hez] at hy ⊢
              by_cases hj : j = i + 2 ∨ j = i - 2
              · rcases hj with hj' | hj' <;> simp [hj']
              · exfalso
                have hcases : j = i ∨ j = i + 1 ∨ j = i - 1 := fin5_cases_3 i j hj
                rcases hcases with hj' | hj' | hj'
                · rw [hj'] at hy; exact M.ne_of_adj hy rfl
                · rw [hj'] at hy; exact hno4 (c i) (c (i + 1)) (w (i + 1)) (w i)
                    (hcw_disj (i + 1) i).symm (hcw_disj i (i + 1)).symm
                    (hc_adj i) (hw_adj (i + 1)) (M.adj_symm hy) (M.adj_symm (hw_adj i))
                · rw [hj'] at hy; have h1 := hc_adj (i - 1); simp at h1
                  exact hno4 (c (i - 1)) (c i) (w i) (w (i - 1))
                    (hcw_disj i (i - 1)).symm (hcw_disj (i - 1) i).symm
                    h1 (hw_adj i) hy (M.adj_symm (hw_adj (i - 1)))
          apply Finset.eq_of_subset_of_card_le hsub
          have h3 : ({c i, w (i + 2), w (i - 2)} : Finset V).card ≤ 3 := by
            calc _ ≤ ({w (i + 2), w (i - 2)} : Finset V).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          rw [M.adj_card_eq_three hS (w i)]; exact h3
        have hc_nbrs : ∀ i : Fin 5, Finset.univ.filter (fun y => M.adj (c i) y) = {c (i + 1), c (i - 1), w i} := by
          intro i
          have hsub : {c (i + 1), c (i - 1), w i} ⊆ Finset.univ.filter (fun y => M.adj (c i) y) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hy with rfl | rfl | rfl
            · exact hc_adj i
            · have h1 := hc_adj (i - 1); simp at h1; exact M.adj_symm h1
            · exact hw_adj i
          have h3 : ({c (i + 1), c (i - 1), w i} : Finset V).card = 3 := by
            have hne1 : c (i + 1) ≠ c (i - 1) := fun h => fin5_add1_ne_sub1 i (hc_inj h)
            rw [Finset.card_insert_of_notMem (by simp [hne1, (hcw_disj i (i + 1)).symm]),
                Finset.card_insert_of_notMem (by simp [(hcw_disj i (i - 1)).symm]), Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [M.adj_card_eq_three hS (c i), h3])).symm
        refine ⟨e, ?_⟩
        intro x y
        have hpet_iff : ∀ a b : Fin 10, isPet10 a b = true ↔
            (a.1 < 5 ∧ ((b.1 < 5 ∧ ((b.1 = (a.1 + 1) % 5) ∨ (a.1 = (b.1 + 1) % 5))) ∨ b.1 = a.1 + 5)) ∨
            (5 ≤ a.1 ∧ (b.1 + 5 = a.1 ∨ (5 ≤ b.1 ∧ ((b.1 - 5 = (a.1 - 5 + 2) % 5) ∨ (b.1 - 5 = (a.1 - 5 + 3) % 5))))) := by
          decide
        rw [hpet_iff x y]
        by_cases hx : x.1 < 5
        · let i : Fin 5 := ⟨x.1, hx⟩
          have hex : e x = c i := by change eFun x = c i; simp [eFun, hx, i]
          have hmem : M.adj (e x) (e y) ↔ e y ∈ ({c (i + 1), c (i - 1), w i} : Finset V) := by
            rw [hex, ← hc_nbrs i]; simp
          rw [hmem]
          by_cases hy : y.1 < 5
          · let j : Fin 5 := ⟨y.1, hy⟩
            have hey : e y = c j := by change eFun y = c j; simp [eFun, hy, j]
            rw [hey]
            simp only [Finset.mem_insert, Finset.mem_singleton, hx, hy, true_and, false_and, or_false]
            have hno_w : c j ≠ w i := (hcw_disj i j).symm
            have hny5 : y.1 ≠ x.1 + 5 := by omega
            have hnx5 : ¬ 5 ≤ x.1 := by omega
            simp only [hno_w, or_false, hny5, hnx5, false_and]
            constructor
            · rintro (h | h)
              · left; have : ∀ a b : Fin 5, b = a + 1 → b.1 = (a.1 + 1) % 5 := by decide
                exact this i j (hc_inj h)
              · right; have : ∀ a b : Fin 5, b = a - 1 → a.1 = (b.1 + 1) % 5 := by decide
                exact this i j (hc_inj h)
            · rintro (h | h)
              · left; congr 1; have : ∀ a b : Fin 5, b.1 = (a.1 + 1) % 5 → b = a + 1 := by decide
                exact this i j h
              · right; congr 1; have : ∀ a b : Fin 5, a.1 = (b.1 + 1) % 5 → b = a - 1 := by decide
                exact this i j h
          · let j : Fin 5 := ⟨y.1 - 5, by omega⟩
            have hey : e y = w j := by change eFun y = w j; simp [eFun, hy, j]
            rw [hey]
            have hnx5 : ¬ 5 ≤ x.1 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton, hx, hy, hnx5, true_and, false_and, false_or, or_false,
              hcw_disj j (i + 1), hcw_disj j (i - 1)]
            constructor
            · intro h; have := congrArg Fin.val (hw_inj h); dsimp [i, j] at this; omega
            · intro h; congr 1; apply Fin.ext; dsimp [i, j]; omega
        · let i : Fin 5 := ⟨x.1 - 5, by omega⟩
          have hex : e x = w i := by change eFun x = w i; simp [eFun, hx, i]
          have hmem : M.adj (e x) (e y) ↔ e y ∈ ({c i, w (i + 2), w (i - 2)} : Finset V) := by
            rw [hex, ← hw_nbrs i]; simp
          rw [hmem]
          have hx5 : 5 ≤ x.1 := by omega
          by_cases hy : y.1 < 5
          · let j : Fin 5 := ⟨y.1, hy⟩
            have hey : e y = c j := by change eFun y = c j; simp [eFun, hy, j]
            rw [hey]
            have hny5 : ¬ 5 ≤ y.1 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton, hx, hx5, hny5, true_and, false_and, false_or, or_false,
              (hcw_disj (i + 2) j).symm, (hcw_disj (i - 2) j).symm]
            constructor
            · intro h; have := congrArg Fin.val (hc_inj h); dsimp [i, j] at this; omega
            · intro h; congr 1; apply Fin.ext; dsimp [i, j]; omega
          · let j : Fin 5 := ⟨y.1 - 5, by omega⟩
            have hey : e y = w j := by change eFun y = w j; simp [eFun, hy, j]
            rw [hey]
            have hy5 : 5 ≤ y.1 := by omega
            have hnyx : y.1 + 5 ≠ x.1 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton, hx, hx5, hy5, hnyx, true_and, false_and, false_or,
              hcw_disj j i]
            constructor
            · rintro (h | h)
              · left; have := congrArg Fin.val (hw_inj h); dsimp [i, j] at this; exact this
              · right; have := congrArg Fin.val (hw_inj h); dsimp [i, j] at this
                have : ∀ a b : Fin 5, b = a - 2 → b.1 = (a.1 + 3) % 5 := by decide
                exact this i j (hw_inj h)
            · rintro (h | h)
              · left; congr 1; apply Fin.ext; dsimp [i, j]; exact h
              · right; congr 1
                have : ∀ a b : Fin 5, b.1 = (a.1 + 3) % 5 → b = a - 2 := by decide
                exact this i j h
/- ### Part 4a: Case 1 — Girth >= 6 on Fin 14 -/

private lemma find_pairsB :
    ∀ x y : Fin 14, x ∈ ([10, 11, 12, 13] : List (Fin 14)) → y ∈ ([10, 11, 12, 13] : List (Fin 14)) →
      x ≠ y → ∃ p : Fin 6, (pairsB p = (x, y) ∨ pairsB p = (y, x)) := by
  decide

set_option maxHeartbeats 800000 in
private lemma case_girth6 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (hno4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hno5 : ∀ c : Fin 5 → Fin 14, Function.Injective c → ¬ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) :
    ColorableG G := by
  have hno3 : ∀ a b c : Fin 14, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c hab hbc hca
    have hclq : G.IsNClique 3 ({a, b, c} : Finset (Fin 14)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hca.symm
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hca
        · exact hbc.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]),
            Finset.card_insert_of_notMem (by simp [G.ne_of_adj hbc]), Finset.card_singleton]
    exact htri _ hclq
  have hdeg_f : ∀ v : Fin 14, (Finset.univ.filter (G.Adj v)).card = 3 := fun v => by
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg v
  have htwo_other : ∀ u v : Fin 14, G.Adj u v →
      ∃ x y : Fin 14, x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ G.Adj v x ∧ G.Adj v y ∧
        Finset.univ.filter (G.Adj v) = {u, x, y} := by
    intro u v huv
    have hu_in : u ∈ Finset.univ.filter (G.Adj v) := by simp [huv.symm]
    have h2 : ((Finset.univ.filter (G.Adj v)).erase u).card = 2 := by
      have := Finset.card_erase_add_one hu_in; rw [hdeg_f v] at this; omega
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_erase.mp (heq ▸ by simp : x ∈ (Finset.univ.filter (G.Adj v)).erase u)
    have hy := Finset.mem_erase.mp (heq ▸ by simp : y ∈ (Finset.univ.filter (G.Adj v)).erase u)
    refine ⟨x, y, hxy, hx.1, hy.1, (Finset.mem_filter.mp hx.2).2, (Finset.mem_filter.mp hy.2).2, ?_⟩
    rw [← heq, Finset.insert_erase hu_in]
  -- Pick edge (v0, v1)
  obtain ⟨v1, hv1_mem⟩ := Finset.card_pos.mp (by rw [hdeg_f 0]; decide : 0 < (Finset.univ.filter (G.Adj 0)).card)
  have hv01 : G.Adj 0 v1 := (Finset.mem_filter.mp hv1_mem).2
  obtain ⟨v2, v3, h23, h2_1, h3_1, hv02, hv03, hN0⟩ := htwo_other v1 0 hv01.symm
  obtain ⟨v4, v5, h45, h4_0, h5_0, hv14, hv15, hN1⟩ := htwo_other 0 v1 hv01
  obtain ⟨v6, v7, h67, h6_0, h7_0, hv26, hv27, hN2⟩ := htwo_other 0 v2 hv02
  obtain ⟨v8, v9, h89, h8_0, h9_0, hv38, hv39, hN3⟩ := htwo_other 0 v3 hv03
  obtain ⟨v10, v11, h1011, h10_1, h11_1, hv410, hv411, hN4⟩ := htwo_other v1 v4 hv14
  obtain ⟨v12, v13, h1213, h12_1, h13_1, hv512, hv513, hN5⟩ := htwo_other v1 v5 hv15
  let vec : Fin 14 → Fin 14 := ![0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  -- Depth / BFS tree distinctness from girth >= 6!
  have h5cyc : ∀ a b c d e : Fin 14, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde h1 h2 h3 h4 h5
    apply hno5 ![a, b, c, d, e]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
      all_goals first | rfl | exact absurd hij hab | exact absurd hij.symm hab |
        exact absurd hij hac | exact absurd hij.symm hac | exact absurd hij had | exact absurd hij.symm had |
        exact absurd hij hae | exact absurd hij.symm hae | exact absurd hij hbc | exact absurd hij.symm hbc |
        exact absurd hij hbd | exact absurd hij.symm hbd | exact absurd hij hbe | exact absurd hij.symm hbe |
        exact absurd hij hcd | exact absurd hij.symm hcd | exact absurd hij hce | exact absurd hij.symm hce |
        exact absurd hij hde | exact absurd hij.symm hde
    · intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5]
  -- Helper: any walk of length <= 5 in the BFS tree from 0-v1 cannot close!
  -- Specifically, define parent/level structure:
  -- Side A: 0 (d0), v4,v5 (d1 from v1), v6,v7,v8,v9 (d2 from 0)
  -- Side B: v1 (d0), v2,v3 (d1 from 0), v10,v11,v12,v13 (d2 from v1)
  have htree_edge : ∀ i : Fin 14, ∀ j : Fin 14, (i, j) ∈ baseG6 → G.Adj (vec i) (vec j) := by
    intro i j hij
    simp only [baseG6, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv01
    · exact hv02
    · exact hv03
    · exact hv14
    · exact hv15
    · exact hv26
    · exact hv27
    · exact hv38
    · exact hv39
    · exact hv410
    · exact hv411
    · exact hv512
    · exact hv513
  -- Prove vec is injective by checking pairwise distinctness of all 14 vertices!
  -- Group by levels:
  have h01 : (0 : Fin 14) ≠ v1 := G.ne_of_adj hv01
  have h02 : (0 : Fin 14) ≠ v2 := G.ne_of_adj hv02
  have h03 : (0 : Fin 14) ≠ v3 := G.ne_of_adj hv03
  have h04 : (0 : Fin 14) ≠ v4 := h4_0.symm
  have h05 : (0 : Fin 14) ≠ v5 := h5_0.symm
  have h06 : (0 : Fin 14) ≠ v6 := h6_0.symm
  have h07 : (0 : Fin 14) ≠ v7 := h7_0.symm
  have h08 : (0 : Fin 14) ≠ v8 := h8_0.symm
  have h09 : (0 : Fin 14) ≠ v9 := h9_0.symm
  have h12 : v1 ≠ v2 := h2_1.symm
  have h13 : v1 ≠ v3 := h3_1.symm
  have h14 : v1 ≠ v4 := G.ne_of_adj hv14
  have h15 : v1 ≠ v5 := G.ne_of_adj hv15
  have h110 : v1 ≠ v10 := h10_1.symm
  have h111 : v1 ≠ v11 := h11_1.symm
  have h112 : v1 ≠ v12 := h12_1.symm
  have h113 : v1 ≠ v13 := h13_1.symm
  have h_no_d1 : ∀ a b, G.Adj 0 a → G.Adj v1 b → a ≠ v1 → b ≠ 0 → a ≠ b := by
    intro a b ha hb hav1 hb0 rfl; exact hno3 0 v1 a hv01 hb ha.symm
  have h24 := h_no_d1 v2 v4 hv02 hv14 h2_1 h4_0
  have h25 := h_no_d1 v2 v5 hv02 hv15 h2_1 h5_0
  have h34 := h_no_d1 v3 v4 hv03 hv14 h3_1 h4_0
  have h35 := h_no_d1 v3 v5 hv03 hv15 h3_1 h5_0
  -- Level-2 from 0 (v6,v7,v8,v9) vs v1, v2, v3, v4, v5, and each other:
  have h_d2A_ne_1 : ∀ a x, G.Adj 0 a → a ≠ v1 → G.Adj a x → x ≠ 0 → x ≠ v1 := by
    intro a x ha hav1 hax hx0 hx1; rw [hx1] at hax; exact hno3 0 a v1 ha hax hv01.symm
  have h_d2B_ne_0 : ∀ b y, G.Adj v1 b → b ≠ 0 → G.Adj b y → y ≠ v1 → y ≠ 0 := by
    intro b y hb hb0 hby hy1 hy0; rw [hy0] at hby; exact hno3 v1 b 0 hb hby hv01
  have h_d2A_ne_d1A : ∀ a x a', G.Adj 0 a → G.Adj 0 a' → G.Adj a x → x ≠ a' := by
    intro a x a' ha ha' hax hxa'
    rw [hxa'] at hax
    by_cases h : a = a'
    · subst h; exact G.ne_of_adj hax rfl
    · exact hno3 0 a a' ha hax ha'.symm
  have h_d2B_ne_d1B : ∀ b y b', G.Adj v1 b → G.Adj v1 b' → G.Adj b y → y ≠ b' := by
    intro b y b' hb hb' hby hyb'
    rw [hyb'] at hby
    by_cases h : b = b'
    · subst h; exact G.ne_of_adj hby rfl
    · exact hno3 v1 b b' hb hby hb'.symm
  have h_d2A_ne_d1B : ∀ a x b, G.Adj 0 a → a ≠ v1 → G.Adj a x → x ≠ 0 → G.Adj v1 b → b ≠ 0 → x ≠ b := by
    intro a x b ha hav1 hax hx0 hb hb0 hxb
    rw [hxb] at hax
    exact hno4 0 a b v1 hb0.symm hav1 ha hax hb.symm hv01.symm
  have h_d2B_ne_d1A : ∀ b y a, G.Adj v1 b → b ≠ 0 → G.Adj b y → y ≠ v1 → G.Adj 0 a → a ≠ v1 → y ≠ a := by
    intro b y a hb hb0 hby hy1 ha hav1 hya
    rw [hya] at hby
    exact hno4 v1 b a 0 hav1.symm hb0 hb hby ha.symm hv01
  have h_d2A_disj : ∀ a x a' x', G.Adj 0 a → G.Adj 0 a' → a ≠ a' → G.Adj a x → G.Adj a' x' → x ≠ 0 → x ≠ x' := by
    intro a x a' x' ha ha' hne hax ha'x' hx0 hxx'
    rw [← hxx'] at ha'x'
    exact hno4 0 a x a' hx0.symm hne ha hax ha'x'.symm ha'.symm
  have h_d2B_disj : ∀ b y b' y', G.Adj v1 b → G.Adj v1 b' → b ≠ b' → G.Adj b y → G.Adj b' y' → y ≠ v1 → y ≠ y' := by
    intro b y b' y' hb hb' hne hby hb'y' hy1 hyy'
    rw [← hyy'] at hb'y'
    exact hno4 v1 b y b' hy1.symm hne hb hby hb'y'.symm hb'.symm
  have h_d2A_ne_d2B : ∀ a x b y, G.Adj 0 a → a ≠ v1 → G.Adj a x → x ≠ 0 →
      G.Adj v1 b → b ≠ 0 → G.Adj b y → y ≠ v1 → x ≠ y := by
    intro a x b y ha hav1 hax hx0 hb hb0 hby hy1 hxy
    rw [← hxy] at hby hy1
    exact h5cyc 0 v1 b x a h01 hb0.symm hx0.symm (G.ne_of_adj ha) (G.ne_of_adj hb) hy1.symm hav1.symm
      (G.ne_of_adj hby) (h_no_d1 a b ha hb hav1 hb0).symm (G.ne_of_adj hax).symm hv01 hb hby hax.symm ha.symm
  let L14 : List (Fin 14) := [0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  have hL14_nd : L14.Nodup := by
    simp only [L14, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨
      ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09,
       (h_d2B_ne_0 v4 v10 hv14 h4_0 hv410 h10_1).symm, (h_d2B_ne_0 v4 v11 hv14 h4_0 hv411 h11_1).symm,
       (h_d2B_ne_0 v5 v12 hv15 h5_0 hv512 h12_1).symm, (h_d2B_ne_0 v5 v13 hv15 h5_0 hv513 h13_1).symm⟩,
      ⟨h12, h13, h14, h15,
       (h_d2A_ne_1 v2 v6 hv02 h2_1 hv26 h6_0).symm, (h_d2A_ne_1 v2 v7 hv02 h2_1 hv27 h7_0).symm,
       (h_d2A_ne_1 v3 v8 hv03 h3_1 hv38 h8_0).symm, (h_d2A_ne_1 v3 v9 hv03 h3_1 hv39 h9_0).symm,
       h110, h111, h112, h113⟩,
      ⟨h23, h24, h25,
       (h_d2A_ne_d1A v2 v6 v2 hv02 hv02 hv26).symm, (h_d2A_ne_d1A v2 v7 v2 hv02 hv02 hv27).symm,
       (h_d2A_ne_d1A v3 v8 v2 hv03 hv02 hv38).symm, (h_d2A_ne_d1A v3 v9 v2 hv03 hv02 hv39).symm,
       (h_d2B_ne_d1A v4 v10 v2 hv14 h4_0 hv410 h10_1 hv02 h2_1).symm, (h_d2B_ne_d1A v4 v11 v2 hv14 h4_0 hv411 h11_1 hv02 h2_1).symm,
       (h_d2B_ne_d1A v5 v12 v2 hv15 h5_0 hv512 h12_1 hv02 h2_1).symm, (h_d2B_ne_d1A v5 v13 v2 hv15 h5_0 hv513 h13_1 hv02 h2_1).symm⟩,
      ⟨h34, h35,
       (h_d2A_ne_d1A v2 v6 v3 hv02 hv03 hv26).symm, (h_d2A_ne_d1A v2 v7 v3 hv02 hv03 hv27).symm,
       (h_d2A_ne_d1A v3 v8 v3 hv03 hv03 hv38).symm, (h_d2A_ne_d1A v3 v9 v3 hv03 hv03 hv39).symm,
       (h_d2B_ne_d1A v4 v10 v3 hv14 h4_0 hv410 h10_1 hv03 h3_1).symm, (h_d2B_ne_d1A v4 v11 v3 hv14 h4_0 hv411 h11_1 hv03 h3_1).symm,
       (h_d2B_ne_d1A v5 v12 v3 hv15 h5_0 hv512 h12_1 hv03 h3_1).symm, (h_d2B_ne_d1A v5 v13 v3 hv15 h5_0 hv513 h13_1 hv03 h3_1).symm⟩,
      ⟨h45,
       (h_d2A_ne_d1B v2 v6 v4 hv02 h2_1 hv26 h6_0 hv14 h4_0).symm, (h_d2A_ne_d1B v2 v7 v4 hv02 h2_1 hv27 h7_0 hv14 h4_0).symm,
       (h_d2A_ne_d1B v3 v8 v4 hv03 h3_1 hv38 h8_0 hv14 h4_0).symm, (h_d2A_ne_d1B v3 v9 v4 hv03 h3_1 hv39 h9_0 hv14 h4_0).symm,
       (h_d2B_ne_d1B v4 v10 v4 hv14 hv14 hv410).symm, (h_d2B_ne_d1B v4 v11 v4 hv14 hv14 hv411).symm,
       (h_d2B_ne_d1B v5 v12 v4 hv15 hv14 hv512).symm, (h_d2B_ne_d1B v5 v13 v4 hv15 hv14 hv513).symm⟩,
      ⟨(h_d2A_ne_d1B v2 v6 v5 hv02 h2_1 hv26 h6_0 hv15 h5_0).symm, (h_d2A_ne_d1B v2 v7 v5 hv02 h2_1 hv27 h7_0 hv15 h5_0).symm,
       (h_d2A_ne_d1B v3 v8 v5 hv03 h3_1 hv38 h8_0 hv15 h5_0).symm, (h_d2A_ne_d1B v3 v9 v5 hv03 h3_1 hv39 h9_0 hv15 h5_0).symm,
       (h_d2B_ne_d1B v4 v10 v5 hv14 hv15 hv410).symm, (h_d2B_ne_d1B v4 v11 v5 hv14 hv15 hv411).symm,
       (h_d2B_ne_d1B v5 v12 v5 hv15 hv15 hv512).symm, (h_d2B_ne_d1B v5 v13 v5 hv15 hv15 hv513).symm⟩,
      ⟨h67,
       h_d2A_disj v2 v6 v3 v8 hv02 hv03 h23 hv26 hv38 h6_0, h_d2A_disj v2 v6 v3 v9 hv02 hv03 h23 hv26 hv39 h6_0,
       h_d2A_ne_d2B v2 v6 v4 v10 hv02 h2_1 hv26 h6_0 hv14 h4_0 hv410 h10_1, h_d2A_ne_d2B v2 v6 v4 v11 hv02 h2_1 hv26 h6_0 hv14 h4_0 hv411 h11_1,
       h_d2A_ne_d2B v2 v6 v5 v12 hv02 h2_1 hv26 h6_0 hv15 h5_0 hv512 h12_1, h_d2A_ne_d2B v2 v6 v5 v13 hv02 h2_1 hv26 h6_0 hv15 h5_0 hv513 h13_1⟩,
      ⟨h_d2A_disj v2 v7 v3 v8 hv02 hv03 h23 hv27 hv38 h7_0, h_d2A_disj v2 v7 v3 v9 hv02 hv03 h23 hv27 hv39 h7_0,
       h_d2A_ne_d2B v2 v7 v4 v10 hv02 h2_1 hv27 h7_0 hv14 h4_0 hv410 h10_1, h_d2A_ne_d2B v2 v7 v4 v11 hv02 h2_1 hv27 h7_0 hv14 h4_0 hv411 h11_1,
       h_d2A_ne_d2B v2 v7 v5 v12 hv02 h2_1 hv27 h7_0 hv15 h5_0 hv512 h12_1, h_d2A_ne_d2B v2 v7 v5 v13 hv02 h2_1 hv27 h7_0 hv15 h5_0 hv513 h13_1⟩,
      ⟨h89,
       h_d2A_ne_d2B v3 v8 v4 v10 hv03 h3_1 hv38 h8_0 hv14 h4_0 hv410 h10_1, h_d2A_ne_d2B v3 v8 v4 v11 hv03 h3_1 hv38 h8_0 hv14 h4_0 hv411 h11_1,
       h_d2A_ne_d2B v3 v8 v5 v12 hv03 h3_1 hv38 h8_0 hv15 h5_0 hv512 h12_1, h_d2A_ne_d2B v3 v8 v5 v13 hv03 h3_1 hv38 h8_0 hv15 h5_0 hv513 h13_1⟩,
      ⟨h_d2A_ne_d2B v3 v9 v4 v10 hv03 h3_1 hv39 h9_0 hv14 h4_0 hv410 h10_1, h_d2A_ne_d2B v3 v9 v4 v11 hv03 h3_1 hv39 h9_0 hv14 h4_0 hv411 h11_1,
       h_d2A_ne_d2B v3 v9 v5 v12 hv03 h3_1 hv39 h9_0 hv15 h5_0 hv512 h12_1, h_d2A_ne_d2B v3 v9 v5 v13 hv03 h3_1 hv39 h9_0 hv15 h5_0 hv513 h13_1⟩,
      ⟨h1011,
       h_d2B_disj v4 v10 v5 v12 hv14 hv15 h45 hv410 hv512 h10_1, h_d2B_disj v4 v10 v5 v13 hv14 hv15 h45 hv410 hv513 h10_1⟩,
      ⟨h_d2B_disj v4 v11 v5 v12 hv14 hv15 h45 hv411 hv512 h11_1, h_d2B_disj v4 v11 v5 v13 hv14 hv15 h45 hv411 hv513 h11_1⟩,
      h1213⟩
  have hvec_eq_get : ∀ i : Fin 14, vec i = L14.get (i.cast rfl) := fun i => by
    fin_cases i <;> rfl
  have hvec_inj : Function.Injective vec := by
    intro i j hij
    rw [hvec_eq_get i, hvec_eq_get j] at hij
    have := (List.nodup_iff_injective_get.mp hL14_nd) hij
    exact Fin.ext (congrArg Fin.val this)
  let e : Fin 14 ≃ Fin 14 := Equiv.ofBijective vec (Finite.injective_iff_bijective.mp hvec_inj)
  let H : SimpleGraph (Fin 14) := G.comap e
  have hH_iff : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v) := fun _ _ => Iff.rfl
  apply colorable_of_equiv e hH_iff
  -- Now in H: 0..5 have all 3 neighbors fixed in baseG6; 6..9 have no edges among 0..9 except their parent in {2,3},
  -- so each x ∈ {6,7,8,9} has exactly 2 neighbors in {10,11,12,13}, and each b ∈ {10,11,12,13} has exactly 2 neighbors in {6,7,8,9}!
  have hH_deg : ∀ v : Fin 14, (Finset.univ.filter (H.Adj v)).card = 3 := by
    intro v
    have hbij : (Finset.univ.filter (H.Adj v)).card = (Finset.univ.filter (G.Adj (e v))).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x _ y _ h; exact e.injective h
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨e.symm y, by simp [H, hy], by simp⟩
    rw [hbij]; exact hdeg_f (e v)
  have hH_base : ∀ i j : Fin 14, (i, j) ∈ baseG6 → H.Adj i j := fun i j hij => htree_edge i j hij
  have hH_no3 : ∀ a b c : Fin 14, H.Adj a b → H.Adj b c → ¬ H.Adj c a := fun a b c h1 h2 h3 => hno3 _ _ _ h1 h2 h3
  have hH_no4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a :=
    fun a b c d h1 h2 ha hb hc hd => hno4 _ _ _ _ (fun h => h1 (e.injective h)) (fun h => h2 (e.injective h)) ha hb hc hd
  have hH_no5 : ∀ a b c d f : Fin 14, a ≠ b → a ≠ c → a ≠ d → a ≠ f → b ≠ c → b ≠ d → b ≠ f →
      c ≠ d → c ≠ f → d ≠ f → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d f → ¬ H.Adj f a :=
    fun a b c d f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ha hb hc hd hf =>
      h5cyc _ _ _ _ _ (fun h => h1 (e.injective h)) (fun h => h2 (e.injective h)) (fun h => h3 (e.injective h))
        (fun h => h4 (e.injective h)) (fun h => h5 (e.injective h)) (fun h => h6 (e.injective h))
        (fun h => h7 (e.injective h)) (fun h => h8 (e.injective h)) (fun h => h9 (e.injective h))
        (fun h => h10 (e.injective h)) ha hb hc hd hf
  -- For 0..5, all 3 neighbors are in baseG6!
  have hH_nbrs05 : ∀ u : Fin 14, u.1 < 6 → ∀ v : Fin 14, H.Adj u v → (u, v) ∈ baseG6 ∨ (v, u) ∈ baseG6 := by
    intro u hu v huv
    have hsub : (Finset.univ.filter fun y : Fin 14 => (u, y) ∈ baseG6 ∨ (y, u) ∈ baseG6) ⊆ Finset.univ.filter (H.Adj u) := by
      intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with h | h
      · exact hH_base u y h
      · exact (hH_base y u h).symm
    have hcard3 : (Finset.univ.filter fun y : Fin 14 => (u, y) ∈ baseG6 ∨ (y, u) ∈ baseG6).card = 3 := by
      have : ∀ w : Fin 14, w.1 < 6 → (Finset.univ.filter fun y : Fin 14 => (w, y) ∈ baseG6 ∨ (y, w) ∈ baseG6).card = 3 := by decide
      exact this u hu
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hH_deg u, hcard3])
    have : v ∈ Finset.univ.filter fun y : Fin 14 => (u, y) ∈ baseG6 ∨ (y, u) ∈ baseG6 := heq ▸ (by simp [huv])
    exact (Finset.mem_filter.mp this).2
  -- No edges within {6,7,8,9} (would close a 3-cycle or 5-cycle through 0-2-3)!
  have hno_69 : ∀ u v : Fin 14, 6 ≤ u.1 → u.1 < 10 → 6 ≤ v.1 → v.1 < 10 → ¬ H.Adj u v := by
    intro u v hu1 hu2 hv1 hv2 huv
    have h02' : H.Adj 0 2 := hH_base 0 2 (by decide)
    have h03' : H.Adj 0 3 := hH_base 0 3 (by decide)
    have h26' : H.Adj 2 6 := hH_base 2 6 (by decide)
    have h27' : H.Adj 2 7 := hH_base 2 7 (by decide)
    have h38' : H.Adj 3 8 := hH_base 3 8 (by decide)
    have h39' : H.Adj 3 9 := hH_base 3 9 (by decide)
    fin_cases u <;> fin_cases v
    all_goals dsimp only at hu1 hu2 hv1 hv2 huv
    all_goals try omega
    all_goals first
      | exact H.ne_of_adj huv rfl
      | exact hH_no3 2 6 7 h26' huv h27'.symm
      | exact hH_no3 2 7 6 h27' huv h26'.symm
      | exact hH_no3 3 8 9 h38' huv h39'.symm
      | exact hH_no3 3 9 8 h39' huv h38'.symm
      | exact hH_no5 0 2 6 8 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02' h26' huv h38'.symm h03'.symm
      | exact hH_no5 0 2 6 9 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02' h26' huv h39'.symm h03'.symm
      | exact hH_no5 0 2 7 8 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02' h27' huv h38'.symm h03'.symm
      | exact hH_no5 0 2 7 9 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02' h27' huv h39'.symm h03'.symm
      | exact hH_no5 0 3 8 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03' h38' huv h26'.symm h02'.symm
      | exact hH_no5 0 3 8 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03' h38' huv h27'.symm h02'.symm
      | exact hH_no5 0 3 9 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03' h39' huv h26'.symm h02'.symm
      | exact hH_no5 0 3 9 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03' h39' huv h27'.symm h02'.symm
  -- No edges within {10,11,12,13} (would close a 3-cycle or 5-cycle through 1-4-5)!
  have hno_1013 : ∀ u v : Fin 14, 10 ≤ u.1 → 10 ≤ v.1 → ¬ H.Adj u v := by
    intro u v hu hv huv
    have h14' : H.Adj 1 4 := hH_base 1 4 (by decide)
    have h15' : H.Adj 1 5 := hH_base 1 5 (by decide)
    have h410' : H.Adj 4 10 := hH_base 4 10 (by decide)
    have h411' : H.Adj 4 11 := hH_base 4 11 (by decide)
    have h512' : H.Adj 5 12 := hH_base 5 12 (by decide)
    have h513' : H.Adj 5 13 := hH_base 5 13 (by decide)
    fin_cases u <;> fin_cases v
    all_goals dsimp only at hu hv huv
    all_goals try omega
    all_goals first
      | exact H.ne_of_adj huv rfl
      | exact hH_no3 4 10 11 h410' huv h411'.symm
      | exact hH_no3 4 11 10 h411' huv h410'.symm
      | exact hH_no3 5 12 13 h512' huv h513'.symm
      | exact hH_no3 5 13 12 h513' huv h512'.symm
      | exact hH_no5 1 4 10 12 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h14' h410' huv h512'.symm h15'.symm
      | exact hH_no5 1 4 10 13 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h14' h410' huv h513'.symm h15'.symm
      | exact hH_no5 1 4 11 12 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h14' h411' huv h512'.symm h15'.symm
      | exact hH_no5 1 4 11 13 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h14' h411' huv h513'.symm h15'.symm
      | exact hH_no5 1 5 12 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h15' h512' huv h410'.symm h14'.symm
      | exact hH_no5 1 5 12 11 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h15' h512' huv h411'.symm h14'.symm
      | exact hH_no5 1 5 13 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h15' h513' huv h410'.symm h14'.symm
      | exact hH_no5 1 5 13 11 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h15' h513' huv h411'.symm h14'.symm
  -- Each x ∈ {6, 7, 8, 9} has exactly 2 neighbors in {10, 11, 12, 13}!
  have hpair_of_69 : ∀ u : Fin 14, 6 ≤ u.1 → u.1 < 10 →
      ∃ p : Fin 6, ∀ b : Fin 14, 10 ≤ b.1 → (H.Adj u b ↔ b = (pairsB p).1 ∨ b = (pairsB p).2) := by
    intro u hu1 hu2
    let par : Fin 14 := if u.1 < 8 then 2 else 3
    have hpar_adj : H.Adj u par := by
      have : ∀ x : Fin 14, 6 ≤ x.1 → x.1 < 10 → ((if x.1 < 8 then (2 : Fin 14) else 3), x) ∈ baseG6 := by decide
      exact (hH_base par u (this u hu1 hu2)).symm
    have hset_eq : (Finset.univ.filter fun b : Fin 14 => 10 ≤ b.1 ∧ H.Adj u b) = (Finset.univ.filter (H.Adj u)).erase par := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hb10, hub⟩; exact ⟨by dsimp [par]; split_ifs <;> intro h <;> subst h <;> omega, hub⟩
      · rintro ⟨hbne, hub⟩
        refine ⟨?_, hub⟩
        by_contra hlt10; push Not at hlt10
        by_cases hlt6 : b.1 < 6
        · have hb_in := hH_nbrs05 b hlt6 u hub.symm
          have hpar_eq : ∀ x y : Fin 14, 6 ≤ x.1 → x.1 < 10 → y.1 < 6 → ((y, x) ∈ baseG6 ∨ (x, y) ∈ baseG6) → y = (if x.1 < 8 then 2 else 3) := by decide
          exact hbne (hpar_eq u b hu1 hu2 hlt6 hb_in)
        · exact hno_69 u b hu1 hu2 (by omega) hlt10 hub
    have hcard2 : (Finset.univ.filter fun b : Fin 14 => 10 ≤ b.1 ∧ H.Adj u b).card = 2 := by
      rw [hset_eq]
      have hpin : par ∈ Finset.univ.filter (H.Adj u) := by simp [hpar_adj]
      have := Finset.card_erase_add_one hpin; rw [hH_deg u] at this; omega
    obtain ⟨b1, b2, hb12, heq⟩ := Finset.card_eq_two.mp hcard2
    have hb1m : 10 ≤ b1.1 ∧ H.Adj u b1 := by
      have := Finset.mem_filter.mp (heq ▸ by simp : b1 ∈ Finset.univ.filter fun b : Fin 14 => 10 ≤ b.1 ∧ H.Adj u b); exact this.2
    have hb2m : 10 ≤ b2.1 ∧ H.Adj u b2 := by
      have := Finset.mem_filter.mp (heq ▸ by simp : b2 ∈ Finset.univ.filter fun b : Fin 14 => 10 ≤ b.1 ∧ H.Adj u b); exact this.2
    have hmem10 : ∀ x : Fin 14, 10 ≤ x.1 → x ∈ ([10, 11, 12, 13] : List (Fin 14)) := by decide
    obtain ⟨p, hp⟩ := find_pairsB b1 b2 (hmem10 b1 hb1m.1) (hmem10 b2 hb2m.1) hb12
    refine ⟨p, fun b hb10 => ?_⟩
    have hiff' : H.Adj u b ↔ b ∈ ({b1, b2} : Finset (Fin 14)) := by
      rw [← heq]; simp [hb10]
    rw [hiff', Finset.mem_insert, Finset.mem_singleton]
    rcases hp with h | h <;> rw [h] <;> tauto
  obtain ⟨r6, hr6⟩ := hpair_of_69 6 (by decide) (by decide)
  obtain ⟨r7, hr7⟩ := hpair_of_69 7 (by decide) (by decide)
  obtain ⟨r8, hr8⟩ := hpair_of_69 8 (by decide) (by decide)
  -- Each b ∈ {10..13} has exactly 2 neighbors in {6,7,8,9}, so cntB r6 r7 r8 b + (if H.Adj 9 b then 1 else 0) = 2!
  have hb_deg69 : ∀ b : Fin 14, 10 ≤ b.1 →
      cntB r6 r7 r8 b + (if H.Adj 9 b then 1 else 0) = 2 := by
    intro b hb10
    let par : Fin 14 := if b.1 < 12 then 4 else 5
    have hpar_adj : H.Adj b par := by
      have : ∀ x : Fin 14, 10 ≤ x.1 → ((if x.1 < 12 then (4 : Fin 14) else 5), x) ∈ baseG6 := by decide
      exact (hH_base par b (this b hb10)).symm
    have hset_eq : (Finset.univ.filter fun u : Fin 14 => 6 ≤ u.1 ∧ u.1 < 10 ∧ H.Adj u b) = (Finset.univ.filter (H.Adj b)).erase par := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hu6, _, hub⟩; exact ⟨by dsimp [par]; split_ifs <;> intro h <;> subst h <;> omega, hub.symm⟩
      · rintro ⟨hune, hbu⟩
        by_cases hlt6 : u.1 < 6
        · exfalso
          have hu_in := hH_nbrs05 u hlt6 b hbu.symm
          have hpar_eq : ∀ x y : Fin 14, 10 ≤ x.1 → y.1 < 6 → ((y, x) ∈ baseG6 ∨ (x, y) ∈ baseG6) → y = (if x.1 < 12 then 4 else 5) := by decide
          exact hune (hpar_eq b u hb10 hlt6 hu_in)
        · by_cases hlt10 : u.1 < 10
          · exact ⟨by omega, hlt10, hbu.symm⟩
          · exfalso; exact hno_1013 b u hb10 (by omega) hbu
    have hcard2 : (Finset.univ.filter fun u : Fin 14 => 6 ≤ u.1 ∧ u.1 < 10 ∧ H.Adj u b).card = 2 := by
      rw [hset_eq]
      have hpin : par ∈ Finset.univ.filter (H.Adj b) := by simp [hpar_adj]
      have := Finset.card_erase_add_one hpin; rw [hH_deg b] at this; omega
    have h69_set : (Finset.univ.filter fun u : Fin 14 => 6 ≤ u.1 ∧ u.1 < 10 ∧ H.Adj u b) =
        ({6, 7, 8, 9} : Finset (Fin 14)).filter (fun u => H.Adj u b) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      have : ∀ x : Fin 14, (6 ≤ x.1 ∧ x.1 < 10) ↔ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide
      rw [← and_assoc, this u]
    have hsum4 : (({6, 7, 8, 9} : Finset (Fin 14)).filter (fun u => H.Adj u b)).card =
        (if H.Adj 6 b then 1 else 0) + (if H.Adj 7 b then 1 else 0) +
        (if H.Adj 8 b then 1 else 0) + (if H.Adj 9 b then 1 else 0) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hne : (6 : Fin 14) ≠ 7 ∧ (6 : Fin 14) ≠ 8 ∧ (6 : Fin 14) ≠ 9 ∧ (7 : Fin 14) ≠ 8 ∧ (7 : Fin 14) ≠ 9 ∧ (8 : Fin 14) ≠ 9 := by decide
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne]),
          Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      omega
    have hpair_cnt : ∀ (p : Fin 6) (x : Fin 14),
        (if x = (pairsB p).1 ∨ x = (pairsB p).2 then 1 else 0) =
        (if (pairsB p).1 == x then 1 else 0) + (if (pairsB p).2 == x then 1 else 0) := by
      decide
    rw [h69_set, hsum4] at hcard2
    simp_rw [hr6 b hb10, hr7 b hb10, hr8 b hb10, hpair_cnt] at hcard2
    unfold cntB; omega
  have hvalid : validG6 r6 r7 r8 = true := by
    have h1 : ∀ b ∈ ([10, 11, 12, 13] : List (Fin 14)), cntB r6 r7 r8 b = 1 ∨ cntB r6 r7 r8 b = 2 := by
      intro b hb
      have hb10 : 10 ≤ b.1 := (by decide : ∀ x : Fin 14, x ∈ ([10, 11, 12, 13] : List (Fin 14)) → 10 ≤ x.1) b hb
      have h2 := hb_deg69 b hb10
      split_ifs at h2 <;> omega
    have h9_iff : ∀ b : Fin 14, 10 ≤ b.1 → (H.Adj 9 b ↔ cntB r6 r7 r8 b = 1) := by
      intro b hb10; have h2 := hb_deg69 b hb10; split_ifs at h2 with h <;> [exact ⟨fun _ => by omega, fun _ => h⟩; exact ⟨fun hh => absurd hh h, fun hc => by omega⟩]
    have hlen2 : (([10, 11, 12, 13] : List (Fin 14)).filter (fun b => cntB r6 r7 r8 b == 1)).length = 2 := by
      obtain ⟨r9, hr9⟩ := hpair_of_69 9 (by decide) (by decide)
      have hcount : ∀ (p : Fin 6), (([10, 11, 12, 13] : List (Fin 14)).filter (fun b => decide (b = (pairsB p).1 ∨ b = (pairsB p).2))).length = 2 := by decide
      rw [← hcount r9]; congr 1
      refine List.filter_congr fun b hb => ?_
      have hb10 : 10 ≤ b.1 := (by decide : ∀ x : Fin 14, x ∈ ([10, 11, 12, 13] : List (Fin 14)) → 10 ≤ x.1) b hb
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact (h9_iff b hb10).symm.trans (hr9 b hb10)
    unfold validG6
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨h1, hlen2⟩
  apply colorable_of_checkColList H (edgesG6 r6 r7 r8) (certG6 r6 r7 r8) _ (all_g6_ok r6 r7 r8 hvalid)
  intro u v huv
  by_cases hu6 : u.1 < 6
  · rcases hH_nbrs05 u hu6 v huv with h | h
    · exact Or.inl (by simp [edgesG6, h])
    · exact Or.inr (by simp [edgesG6, h])
  · by_cases hv6 : v.1 < 6
    · rcases hH_nbrs05 v hv6 u huv.symm with h | h
      · exact Or.inr (by simp [edgesG6, h])
      · exact Or.inl (by simp [edgesG6, h])
    · -- Neither u nor v is < 6, so one is in {6..9} and the other in {10..13}!
      have hone : ∀ a b : Fin 14, 6 ≤ a.1 → a.1 < 10 → 10 ≤ b.1 → H.Adj a b → (a, b) ∈ edgesG6 r6 r7 r8 := by
        intro a b ha1 ha2 hb10 hab
        have h9_iff : cntB r6 r7 r8 b = 1 ↔ H.Adj 9 b := by
          have h2 := hb_deg69 b hb10; split_ifs at h2 with h <;> [exact ⟨fun _ => h, fun _ => by omega⟩; exact ⟨fun hc => by omega, fun hh => absurd hh h⟩]
        have hmem10 : b ∈ ([10, 11, 12, 13] : List (Fin 14)) := (by decide : ∀ x : Fin 14, 10 ≤ x.1 → x ∈ ([10, 11, 12, 13] : List (Fin 14))) b hb10
        fin_cases a
        all_goals dsimp only at ha1 ha2 hab ⊢
        all_goals try omega
        · have h := (hr6 b hb10).mp hab; rcases h with rfl | rfl <;> simp [edgesG6]
        · have h := (hr7 b hb10).mp hab; rcases h with rfl | rfl <;> simp [edgesG6]
        · have h := (hr8 b hb10).mp hab; rcases h with rfl | rfl <;> simp [edgesG6]
        · have h := h9_iff.mpr hab
          unfold edgesG6; simp only [List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
          exact Or.inr ⟨b, ⟨hmem10, h⟩, rfl⟩
      by_cases hu10 : u.1 < 10
      · have hv10 : 10 ≤ v.1 := by by_contra hv'; exact hno_69 u v (by omega) hu10 (by omega) (by omega) huv
        exact Or.inl (hone u v (by omega) hu10 hv10 huv)
      · have hv10 : v.1 < 10 := by by_contra hv'; exact hno_1013 u v (by omega) (by omega) huv
        exact Or.inr (hone v u (by omega) hv10 (by omega) huv.symm)
/- ### Part 4b: Case 3 — G on Fin 14 has a 4-cycle -/

private lemma find_petEdge :
    ∀ x y : Fin 10, isPet10 x y = true →
      ∃ k : Fin 15, ((petEdge k).1.1 = x.1 ∧ (petEdge k).2.1 = y.1) ∨
                    ((petEdge k).1.1 = y.1 ∧ (petEdge k).2.1 = x.1) := by
  decide

private lemma petEdge_lt10 : ∀ k : Fin 15, (petEdge k).1.1 < 10 ∧ (petEdge k).2.1 < 10 := by decide

private lemma petEdge_disj_of_ne :
    ∀ i j : Fin 15,
      (petEdge i).1 ≠ (petEdge j).1 → (petEdge i).1 ≠ (petEdge j).2 →
      (petEdge i).2 ≠ (petEdge j).1 → (petEdge i).2 ≠ (petEdge j).2 →
      petDisj i j = true := by
  decide

set_option maxHeartbeats 800000 in
private lemma case_has_C4 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (q0 q1 q2 q3 : Fin 14) (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (ha01 : G.Adj q0 q1) (ha12 : G.Adj q1 q2) (ha23 : G.Adj q2 q3) (ha30 : G.Adj q3 q0) :
    ColorableG G ∨ HasSmallCyclicCut G := by
  classical
  by_cases hcut_ex : ∃ Lfin : Finset (Fin 14), 3 ≤ Lfin.card ∧ Lfin.card ≤ 11 ∧
      (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ Lfin ∧ p.2 ∉ Lfin ∧ G.Adj p.1 p.2).card < 4
  · rcases hcut_ex with ⟨Lfin, hlo, hhi, hlt⟩
    exact Or.inr (smallCut_of_cut_lt4 G hdeg Lfin hlo hhi hlt)
  push Not at hcut_ex
  left
  have hno3 : ∀ a b c : Fin 14, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c hab hbc hca
    have hclq : G.IsNClique 3 ({a, b, c} : Finset (Fin 14)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hca.symm
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hca
        · exact hbc.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]),
            Finset.card_insert_of_notMem (by simp [G.ne_of_adj hbc]), Finset.card_singleton]
    exact htri _ hclq
  have hdeg_f : ∀ v : Fin 14, (Finset.univ.filter (G.Adj v)).card = 3 := fun v => by
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg v
  let Q : Finset (Fin 14) := {q0, q1, q2, q3}
  have hQcard : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hq01, hq02, hq03]),
        Finset.card_insert_of_notMem (by simp [hq12, hq13]),
        Finset.card_insert_of_notMem (by simp [hq23]), Finset.card_singleton]
  have hno_diag02 : ¬ G.Adj q0 q2 := fun h => hno3 q0 q1 q2 ha01 ha12 h.symm
  have hno_diag13 : ¬ G.Adj q1 q3 := fun h => hno3 q1 q2 q3 ha12 ha23 h.symm
  have hex_w : ∀ q a b : Fin 14, q ∈ Q → a ∈ Q → b ∈ Q → a ≠ b → G.Adj q a → G.Adj q b →
      (∀ z ∈ Q, G.Adj q z → z = a ∨ z = b) →
      ∃ w : Fin 14, w ∉ Q ∧ G.Adj q w ∧ Finset.univ.filter (G.Adj q) = {a, b, w} := by
    intro q a b _ _ _ hab hqa hqb honly
    have hsub : ({a, b} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj q) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hqa, hqb]
    have hrem : ((Finset.univ.filter (G.Adj q)) \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hdeg_f q, Finset.card_pair hab]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
    have hwm := Finset.mem_sdiff.mp (hw_eq ▸ by simp : w ∈ (Finset.univ.filter (G.Adj q)) \ {a, b})
    have hqw : G.Adj q w := (Finset.mem_filter.mp hwm.1).2
    have hwa : w ≠ a := fun h => hwm.2 (by simp [h])
    have hwb : w ≠ b := fun h => hwm.2 (by simp [h])
    have hwQ : w ∉ Q := fun hwQ => by rcases honly w hwQ hqw with rfl | rfl <;> contradiction
    refine ⟨w, hwQ, hqw, ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hqx
      by_cases h1 : x = a
      · exact Or.inl h1
      · by_cases h2 : x = b
        · exact Or.inr (Or.inl h2)
        · right; right
          have : x ∈ (Finset.univ.filter (G.Adj q)) \ {a, b} := by simp [hqx, h1, h2]
          rw [hw_eq, Finset.mem_singleton] at this; exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨w0, hw0Q, hq0w0, hNq0⟩ := hex_w q0 q1 q3 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq13 ha01 ha30.symm (by
    intro z hz h; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj h)
    · exact Or.inl rfl
    · exact absurd h hno_diag02
    · exact Or.inr rfl)
  obtain ⟨w1, hw1Q, hq1w1, hNq1⟩ := hex_w q1 q0 q2 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq02 ha01.symm ha12 (by
    intro z hz h; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl (G.ne_of_adj h)
    · exact Or.inr rfl
    · exact absurd h hno_diag13)
  obtain ⟨w2, hw2Q, hq2w2, hNq2⟩ := hex_w q2 q1 q3 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq13 ha12.symm ha23 (by
    intro z hz h; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd h.symm hno_diag02
    · exact Or.inl rfl
    · exact absurd rfl (G.ne_of_adj h)
    · exact Or.inr rfl)
  obtain ⟨w3, hw3Q, hq3w3, hNq3⟩ := hex_w q3 q0 q2 (by simp [Q]) (by simp [Q]) (by simp [Q]) hq02 ha30 ha23.symm (by
    intro z hz h; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd h.symm hno_diag13
    · exact Or.inr rfl
    · exact absurd rfl (G.ne_of_adj h))
  have hw01 : w0 ≠ w1 := fun h => hno3 q0 q1 w0 ha01 (h ▸ hq1w1) hq0w0.symm
  have hw12 : w1 ≠ w2 := fun h => hno3 q1 q2 w1 ha12 (h ▸ hq2w2) hq1w1.symm
  have hw23 : w2 ≠ w3 := fun h => hno3 q2 q3 w2 ha23 (h ▸ hq3w3) hq2w2.symm
  have hw30 : w3 ≠ w0 := fun h => hno3 q3 q0 w3 ha30 (h ▸ hq0w0) hq3w3.symm
  have hw02 : w0 ≠ w2 := by
    intro heq
    let S := insert w0 Q
    have hScard : S.card = 5 := by rw [Finset.card_insert_of_notMem hw0Q, hQcard]
    have hge4 := hcut_ex S (by omega) (by omega)
    have hcut_le3 : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card ≤ 3 := by
      have hsub : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2) ⊆
          ({(q1, w1), (q3, w3)} : Finset (Fin 14 × Fin 14)) ∪
          (((Finset.univ.filter (G.Adj w0)) \ {q0, q2}).image fun y => (w0, y)) := by
        intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq, S, Q] at hab ⊢
        rcases hab with ⟨ha, hb, hadj⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · right; refine ⟨b, ⟨hadj, ?_⟩, rfl, rfl⟩
          rintro (rfl | rfl) <;> exact hb (by simp)
        · exfalso
          have : b ∈ ({q1, q3, w0} : Finset (Fin 14)) := hNq0 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> exact hb (by simp)
        · left; left
          have : b ∈ ({q0, q2, w1} : Finset (Fin 14)) := hNq1 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd (by simp) hb
          · exact absurd (by simp) hb
          · exact ⟨rfl, rfl⟩
        · exfalso
          have : b ∈ ({q1, q3, w2} : Finset (Fin 14)) := hNq2 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> exact hb (by simp [heq])
        · left; right
          have : b ∈ ({q0, q2, w3} : Finset (Fin 14)) := hNq3 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd (by simp) hb
          · exact absurd (by simp) hb
          · exact ⟨rfl, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({(q1, w1), (q3, w3)} : Finset (Fin 14 × Fin 14))
        (((Finset.univ.filter (G.Adj w0)) \ {q0, q2}).image fun y => (w0, y))
      have h3 : ({(q1, w1), (q3, w3)} : Finset (Fin 14 × Fin 14)).card ≤ 2 := Finset.card_le_two
      have hsub02 : ({q0, q2} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj w0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [hq0w0.symm]
        · simp [heq, hq2w2.symm]
      have h4 : (((Finset.univ.filter (G.Adj w0)) \ {q0, q2}).image fun y => (w0, y)).card ≤ 1 := by
        calc _ ≤ ((Finset.univ.filter (G.Adj w0)) \ {q0, q2}).card := Finset.card_image_le
          _ = 1 := by rw [Finset.card_sdiff_of_subset hsub02, hdeg_f w0, Finset.card_pair hq02]
      omega
    omega
  have hw13 : w1 ≠ w3 := by
    intro heq
    let S := insert w1 Q
    have hScard : S.card = 5 := by rw [Finset.card_insert_of_notMem hw1Q, hQcard]
    have hge4 := hcut_ex S (by omega) (by omega)
    have hcut_le3 : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card ≤ 3 := by
      have hsub : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2) ⊆
          ({(q0, w0), (q2, w2)} : Finset (Fin 14 × Fin 14)) ∪
          (((Finset.univ.filter (G.Adj w1)) \ {q1, q3}).image fun y => (w1, y)) := by
        intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq, S, Q] at hab ⊢
        rcases hab with ⟨ha, hb, hadj⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · right; refine ⟨b, ⟨hadj, ?_⟩, rfl, rfl⟩
          rintro (rfl | rfl) <;> exact hb (by simp)
        · left; left
          have : b ∈ ({q1, q3, w0} : Finset (Fin 14)) := hNq0 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> first | exact absurd (by simp) hb | exact ⟨rfl, rfl⟩
        · exfalso
          have : b ∈ ({q0, q2, w1} : Finset (Fin 14)) := hNq1 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> exact hb (by simp)
        · left; right
          have : b ∈ ({q1, q3, w2} : Finset (Fin 14)) := hNq2 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> first | exact absurd (by simp) hb | exact ⟨rfl, rfl⟩
        · exfalso
          have : b ∈ ({q0, q2, w3} : Finset (Fin 14)) := hNq3 ▸ (by simp [hadj])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> exact hb (by simp [heq])
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({(q0, w0), (q2, w2)} : Finset (Fin 14 × Fin 14))
        (((Finset.univ.filter (G.Adj w1)) \ {q1, q3}).image fun y => (w1, y))
      have h3 : ({(q0, w0), (q2, w2)} : Finset (Fin 14 × Fin 14)).card ≤ 2 := Finset.card_le_two
      have hsub13 : ({q1, q3} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj w1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [hq1w1.symm]
        · simp [heq, hq3w3.symm]
      have h4 : (((Finset.univ.filter (G.Adj w1)) \ {q1, q3}).image fun y => (w1, y)).card ≤ 1 := by
        calc _ ≤ ((Finset.univ.filter (G.Adj w1)) \ {q1, q3}).card := Finset.card_image_le
          _ = 1 := by rw [Finset.card_sdiff_of_subset hsub13, hdeg_f w1, Finset.card_pair hq13]
      omega
    omega
  -- Build M10 on V10 = {x : Fin 14 // x ∉ Q}, E10 = Fin 2 ⊕ {p : Fin 14 × Fin 14 // p.1.1 < p.2.1 ∧ p.1 ∉ Q ∧ p.2 ∉ Q ∧ G.Adj p.1 p.2}
  let V10 := {x : Fin 14 // x ∉ Q}
  let E10 := Fin 2 ⊕ {p : Fin 14 × Fin 14 // p.1.1 < p.2.1 ∧ p.1 ∉ Q ∧ p.2 ∉ Q ∧ G.Adj p.1 p.2}
  let u10 : E10 → V10 := fun e => match e with
    | Sum.inl 0 => ⟨w0, hw0Q⟩
    | Sum.inl 1 => ⟨w2, hw2Q⟩
    | Sum.inr p => ⟨p.1.1, p.2.2.1⟩
  let v10 : E10 → V10 := fun e => match e with
    | Sum.inl 0 => ⟨w1, hw1Q⟩
    | Sum.inl 1 => ⟨w3, hw3Q⟩
    | Sum.inr p => ⟨p.1.2, p.2.2.2.1⟩
  have hQ_adj_unique : ∀ (x : Fin 14), x ∉ Q → ∀ q ∈ Q, G.Adj x q →
      (q = q0 ∧ x = w0) ∨ (q = q1 ∧ x = w1) ∨ (q = q2 ∧ x = w2) ∨ (q = q3 ∧ x = w3) := by
    intro x hxQ q hq hxq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq
    · rw [hq] at hxq ⊢
      have : x ∈ ({q1, q3, w0} : Finset (Fin 14)) := hNq0 ▸ (by simp [hxq.symm])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx | hx | hx
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact Or.inl ⟨rfl, hx⟩
    · rw [hq] at hxq ⊢
      have : x ∈ ({q0, q2, w1} : Finset (Fin 14)) := hNq1 ▸ (by simp [hxq.symm])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx | hx | hx
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)
    · rw [hq] at hxq ⊢
      have : x ∈ ({q1, q3, w2} : Finset (Fin 14)) := hNq2 ▸ (by simp [hxq.symm])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx | hx | hx
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
    · rw [hq] at hxq ⊢
      have : x ∈ ({q0, q2, w3} : Finset (Fin 14)) := hNq3 ▸ (by simp [hxq.symm])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx | hx | hx
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact absurd (by rw [hx]; simp [Q] : x ∈ Q) hxQ
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩))
  have hM10_res :
      (∃ c' : E10 → Fin 3, ∀ (x : V10) (e1 e2 : E10),
        (u10 e1 = x ∨ v10 e1 = x) → (u10 e2 = x ∨ v10 e2 = x) → e1 ≠ e2 → c' e1 ≠ c' e2) ∨
      ((∀ e1 e2 : E10, (u10 e1 = u10 e2 ∧ v10 e1 = v10 e2) ∨ (u10 e1 = v10 e2 ∧ v10 e1 = u10 e2) → e1 = e2) ∧
        ∃ e : Fin 10 ≃ V10, ∀ x y : Fin 10,
          (∃ ed : E10, (u10 ed = e x ∧ v10 ed = e y) ∨ (u10 ed = e y ∧ v10 ed = e x)) ↔ isPet10 x y = true) := by
    let M10 : CubicMulti V10 E10 := {
      u := u10
      v := v10
      loopless := fun e => by
        rcases e with i | p
        · fin_cases i
          · exact fun h => hw01 (congrArg Subtype.val h)
          · exact fun h => hw23 (congrArg Subtype.val h)
        · exact fun h => G.ne_of_adj p.2.2.2.2 (congrArg Subtype.val h)
      deg3 := fun x => by
        have hbij : (Finset.univ.filter fun e : E10 => u10 e = x ∨ v10 e = x).card =
            (Finset.univ.filter (G.Adj x.1)).card := by
          refine Finset.card_bij
            (fun e _ => match e with
              | Sum.inl 0 => if x.1 = w0 then q0 else q1
              | Sum.inl 1 => if x.1 = w2 then q2 else q3
              | Sum.inr p => if p.1.1 = x.1 then p.1.2 else p.1.1) ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            rcases e with i | p
            · fin_cases i
              · dsimp [u10, v10] at he
                by_cases h0 : x.1 = w0
                · rw [if_pos h0, h0]; exact hq0w0.symm
                · rw [if_neg h0]
                  have h1 : x.1 = w1 := by rcases he with h | h <;> [exact absurd (congrArg Subtype.val h).symm h0; exact (congrArg Subtype.val h).symm]
                  rw [h1]; exact hq1w1.symm
              · dsimp [u10, v10] at he
                by_cases h2 : x.1 = w2
                · rw [if_pos h2, h2]; exact hq2w2.symm
                · rw [if_neg h2]
                  have h3 : x.1 = w3 := by rcases he with h | h <;> [exact absurd (congrArg Subtype.val h).symm h2; exact (congrArg Subtype.val h).symm]
                  rw [h3]; exact hq3w3.symm
            · dsimp [u10, v10] at he
              rcases he with h | h
              · have h1 : p.1.1 = x.1 := congrArg Subtype.val h
                dsimp only; rw [if_pos h1, ← h1]; exact p.2.2.2.2
              · have h2 : p.1.2 = x.1 := congrArg Subtype.val h
                have h1ne : p.1.1 ≠ x.1 := fun h1 => G.ne_of_adj p.2.2.2.2 (h1.trans h2.symm)
                dsimp only; rw [if_neg h1ne, ← h2]; exact p.2.2.2.2.symm
          · intro e1 he1 e2 he2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
            rcases e1 with i1 | p1 <;> rcases e2 with i2 | p2
            · fin_cases i1 <;> fin_cases i2
              · rfl
              · exfalso; dsimp [u10, v10] at he1 he2
                rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
                · exact hw02 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw30.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw12 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw13 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
              · exfalso; dsimp [u10, v10] at he1 he2
                rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
                · exact hw02.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw12.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw30 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
                · exact hw13.symm ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)
              · rfl
            · exfalso
              dsimp only at heq
              have hinQ : (if p2.1.1 = x.1 then p2.1.2 else p2.1.1) ∈ Q := by
                rw [← heq]; fin_cases i1 <;> split_ifs <;> simp [Q]
              split_ifs at hinQ <;> [exact p2.2.2.2.1 hinQ; exact p2.2.2.1 hinQ]
            · exfalso
              dsimp only at heq
              have hinQ : (if p1.1.1 = x.1 then p1.1.2 else p1.1.1) ∈ Q := by
                rw [heq]; fin_cases i2 <;> split_ifs <;> simp [Q]
              split_ifs at hinQ <;> [exact p1.2.2.2.1 hinQ; exact p1.2.2.1 hinQ]
            · apply congrArg Sum.inr; apply Subtype.ext
              dsimp [u10, v10] at he1 he2 heq
              have h1lt := p1.2.1; have h2lt := p2.2.1
              rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
              · have ha := congrArg Subtype.val h1; have hb := congrArg Subtype.val h2
                rw [if_pos ha, if_pos hb] at heq; exact Prod.ext (ha.trans hb.symm) heq
              · exfalso
                have ha : p1.1.1 = x.1 := congrArg Subtype.val h1; have hb : p2.1.2 = x.1 := congrArg Subtype.val h2
                have hne2 : p2.1.1 ≠ x.1 := fun hh => by
                  have hv : p2.1.1.1 = p2.1.2.1 := congrArg Fin.val (hh.trans hb.symm); omega
                rw [if_pos ha, if_neg hne2] at heq
                have h1v : p1.1.1.1 = x.1.1 := congrArg Fin.val ha
                have h2v : p2.1.2.1 = x.1.1 := congrArg Fin.val hb
                have heqv : p1.1.2.1 = p2.1.1.1 := congrArg Fin.val heq; omega
              · exfalso
                have ha : p1.1.2 = x.1 := congrArg Subtype.val h1; have hb : p2.1.1 = x.1 := congrArg Subtype.val h2
                have hne1 : p1.1.1 ≠ x.1 := fun hh => by
                  have hv : p1.1.1.1 = p1.1.2.1 := congrArg Fin.val (hh.trans ha.symm); omega
                rw [if_neg hne1, if_pos hb] at heq
                have h1v : p1.1.2.1 = x.1.1 := congrArg Fin.val ha
                have h2v : p2.1.1.1 = x.1.1 := congrArg Fin.val hb
                have heqv : p1.1.1.1 = p2.1.2.1 := congrArg Fin.val heq; omega
              · have ha : p1.1.2 = x.1 := congrArg Subtype.val h1; have hb : p2.1.2 = x.1 := congrArg Subtype.val h2
                have hne1 : p1.1.1 ≠ x.1 := fun hh => by
                  have hv : p1.1.1.1 = p1.1.2.1 := congrArg Fin.val (hh.trans ha.symm); omega
                have hne2 : p2.1.1 ≠ x.1 := fun hh => by
                  have hv : p2.1.1.1 = p2.1.2.1 := congrArg Fin.val (hh.trans hb.symm); omega
                rw [if_neg hne1, if_neg hne2] at heq; exact Prod.ext heq (ha.trans hb.symm)
          · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            by_cases hyQ : y ∈ Q
            · rcases hQ_adj_unique x.1 x.2 y hyQ hy with ⟨rfl, hxw⟩ | ⟨rfl, hxw⟩ | ⟨rfl, hxw⟩ | ⟨rfl, hxw⟩
              · exact ⟨Sum.inl 0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u10, v10]; exact Or.inl (Subtype.ext hxw.symm), by simp [hxw]⟩
              · exact ⟨Sum.inl 0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u10, v10]; exact Or.inr (Subtype.ext hxw.symm), by simp [hxw, hw01.symm]⟩
              · exact ⟨Sum.inl 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u10, v10]; exact Or.inl (Subtype.ext hxw.symm), by simp [hxw]⟩
              · exact ⟨Sum.inl 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u10, v10]; exact Or.inr (Subtype.ext hxw.symm), by simp [hxw, hw23.symm]⟩
            · rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hy (Fin.ext h)) with hlt | hgt
              · exact ⟨Sum.inr ⟨(x.1, y), hlt, x.2, hyQ, hy⟩, by simp [u10, v10], by simp⟩
              · exact ⟨Sum.inr ⟨(y, x.1), hgt, hyQ, x.2, hy.symm⟩, by simp [u10, v10], by simp [G.ne_of_adj hy.symm]⟩
        rw [hbij]; exact hdeg_f x.1
    }
    have hV10_card : Fintype.card V10 = 10 := by
      have : Fintype.card V10 = (Finset.univ \ Q).card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQcard]
    have hM10_B : M10.Bridgeless := by
      intro T0 hT0ne hT0nu
      by_contra hlt2; push Not at hlt2
      -- Swap T0 to T with T.card <= 5!
      have hswap : ∃ T : Finset V10, T.Nonempty ∧ T.card ≤ 5 ∧ (M10.cutEdges T).card ≤ 1 := by
        by_cases hle5 : T0.card ≤ 5
        · exact ⟨T0, hT0ne, hle5, by omega⟩
        · refine ⟨Finset.univ \ T0, ?_, ?_, ?_⟩
          · rw [Finset.sdiff_nonempty]; intro h; exact hT0nu (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
          · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV10_card]; omega
          · rw [M10.cutEdges_compl]; omega
      rcases hswap with ⟨T, hTne, hTle5, hTcut1⟩
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
      by_cases hT1 : T.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT1
        have := M10.cutEdges_singleton x; omega
      · by_cases hT2 : T.card = 2
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT2
          have hint_le2 : (Finset.univ.filter fun e : E10 => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10)).card ≤ 2 := by
            have hsub : (Finset.univ.filter fun e : E10 => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10)) ⊆
                (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10) | Sum.inr _ => False) ∪
                (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => False | Sum.inr _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10)) := by
              intro e he; rcases e with i | p <;> simp_all
            have h1 : (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10) | Sum.inr _ => False).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              rcases a with i | _ <;> rcases b with j | _
              · fin_cases i <;> fin_cases j
                · rfl
                · exfalso; dsimp [u10, v10] at ha hb
                  have h4sub : ({w0, w1, w2, w3} : Finset (Fin 14)) ⊆ {x.1, y.1} := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ha hb ⊢
                    rcases hz with rfl | rfl | rfl | rfl
                    · rcases ha.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                  have hc4 : ({w0, w1, w2, w3} : Finset (Fin 14)).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hw01, hw02, hw30.symm]),
                        Finset.card_insert_of_notMem (by simp [hw12, hw13]),
                        Finset.card_insert_of_notMem (by simp [hw23]), Finset.card_singleton]
                  have hc2 : ({x.1, y.1} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_le_card h4sub; omega
                · exfalso; dsimp [u10, v10] at ha hb
                  have h4sub : ({w0, w1, w2, w3} : Finset (Fin 14)) ⊆ {x.1, y.1} := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ha hb ⊢
                    rcases hz with rfl | rfl | rfl | rfl
                    · rcases hb.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases hb.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                    · rcases ha.2 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
                  have hc4 : ({w0, w1, w2, w3} : Finset (Fin 14)).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hw01, hw02, hw30.symm]),
                        Finset.card_insert_of_notMem (by simp [hw12, hw13]),
                        Finset.card_insert_of_notMem (by simp [hw23]), Finset.card_singleton]
                  have hc2 : ({x.1, y.1} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_le_card h4sub; omega
                · rfl
              · exact False.elim hb
              · exact False.elim ha
              · exact False.elim ha
            have h2 : (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => False | Sum.inr _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              rcases a with _ | p1 <;> rcases b with _ | p2
              · exact False.elim ha
              · exact False.elim ha
              · exact False.elim hb
              · apply congrArg Sum.inr; apply Subtype.ext
                dsimp [u10, v10] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                have hlt1 := p1.2.1; have hlt2 := p2.2.1
                have hp1 : (p1.1.1 = x.1 ∧ p1.1.2 = y.1) ∨ (p1.1.1 = y.1 ∧ p1.1.2 = x.1) := by
                  rcases ha.1 with h1 | h1 <;> rcases ha.2 with h2 | h2
                  · have hv : p1.1.1.1 = p1.1.2.1 := congrArg Fin.val (congrArg Subtype.val (h1.trans h2.symm)); omega
                  · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                  · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                  · have hv : p1.1.1.1 = p1.1.2.1 := congrArg Fin.val (congrArg Subtype.val (h1.trans h2.symm)); omega
                have hp2 : (p2.1.1 = x.1 ∧ p2.1.2 = y.1) ∨ (p2.1.1 = y.1 ∧ p2.1.2 = x.1) := by
                  rcases hb.1 with h3 | h3 <;> rcases hb.2 with h4 | h4
                  · have hv : p2.1.1.1 = p2.1.2.1 := congrArg Fin.val (congrArg Subtype.val (h3.trans h4.symm)); omega
                  · exact Or.inl ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩
                  · exact Or.inr ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩
                  · have hv : p2.1.1.1 = p2.1.2.1 := congrArg Fin.val (congrArg Subtype.val (h3.trans h4.symm)); omega
                rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
                · exfalso; have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
                · exfalso; have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
                · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
            have := Finset.card_le_card hsub
            have := Finset.card_union_le
              (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10) | Sum.inr _ => False)
              (Finset.univ.filter fun e : E10 => match e with | Sum.inl _ => False | Sum.inr _ => u10 e ∈ ({x, y} : Finset V10) ∧ v10 e ∈ ({x, y} : Finset V10))
            omega
          have hsum := M10.sum_deg_eq {x, y}; rw [Finset.card_pair hxy] at hsum
          change (Finset.univ.filter fun e : E10 => M10.u e ∈ ({x, y} : Finset V10) ∧ M10.v e ∈ ({x, y} : Finset V10)).card ≤ 2 at hint_le2
          omega
        · -- 3 <= T.card <= 5: swap T with univ \ T if needed so <= 2 of {w0..w3} are in T1 (still 3 <= T1.card <= 7)!
          let w0' : V10 := ⟨w0, hw0Q⟩
          let w1' : V10 := ⟨w1, hw1Q⟩
          let w2' : V10 := ⟨w2, hw2Q⟩
          let w3' : V10 := ⟨w3, hw3Q⟩
          have hT1_ex : ∃ T1 : Finset V10, 3 ≤ T1.card ∧ T1.card ≤ 7 ∧ (M10.cutEdges T1).card ≤ 1 ∧
              (if w0' ∈ T1 then 1 else 0) + (if w1' ∈ T1 then 1 else 0) +
              (if w2' ∈ T1 then 1 else 0) + (if w3' ∈ T1 then 1 else 0) ≤ 2 := by
            by_cases hc : (if w0' ∈ T then 1 else 0) + (if w1' ∈ T then 1 else 0) +
                (if w2' ∈ T then 1 else 0) + (if w3' ∈ T then 1 else 0) ≤ 2
            · exact ⟨T, by omega, by omega, hTcut1, hc⟩
            · refine ⟨Finset.univ \ T, ?_, ?_, ?_, ?_⟩
              · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV10_card]; omega
              · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV10_card]; omega
              · rw [M10.cutEdges_compl]; exact hTcut1
              · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                have hfl : ∀ (p : Prop) [Decidable p], (if ¬p then 1 else 0) + (if p then 1 else 0) = 1 :=
                  fun p _ => by split_ifs <;> rfl
                have f0' := hfl (w0' ∈ T)
                have f1' := hfl (w1' ∈ T)
                have f2' := hfl (w2' ∈ T)
                have f3' := hfl (w3' ∈ T)
                omega
          rcases hT1_ex with ⟨T1, hT1lo, hT1hi, hT1cut, hT1w⟩
          let T1V : Finset (Fin 14) := T1.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT1Vcard : T1V.card = T1.card := Finset.card_map _
          have hge4 := hcut_ex T1V (by omega) (by omega)
          -- Bound cut of T1V in G by (M10.cutEdges T1).card + (# of w0..w3 in T1) <= 1 + 2 = 3!
          let P_inr : Finset (Fin 14 × Fin 14) := (M10.cutEdges T1).biUnion fun e => match e with
            | Sum.inl _ => ∅
            | Sum.inr p => if p.1.1 ∈ T1V then {(p.1.1, p.1.2)} else {(p.1.2, p.1.1)}
          let P_sp : Finset (Fin 14 × Fin 14) :=
            (if w0' ∈ T1 then {(w0, q0)} else ∅) ∪ (if w1' ∈ T1 then {(w1, q1)} else ∅) ∪
            (if w2' ∈ T1 then {(w2, q2)} else ∅) ∪ (if w3' ∈ T1 then {(w3, q3)} else ∅)
          have hsub : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ T1V ∧ p.2 ∉ T1V ∧ G.Adj p.1 p.2) ⊆ P_inr ∪ P_sp := by
            intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
            rcases hab with ⟨haT, hbT, hadj⟩
            have haQ : a ∉ Q := by
              simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk] at haT
              rcases haT with ⟨y, _, rfl⟩; exact y.2
            by_cases hbQ : b ∈ Q
            · apply Finset.mem_union_right
              have ha' : (⟨a, haQ⟩ : V10) ∈ T1 := by
                simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk] at haT
                rcases haT with ⟨y, hy, hyEq⟩; convert hy using 1; exact Subtype.ext hyEq.symm
              rcases hQ_adj_unique a haQ b hbQ hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [P_sp, w0', w1', w2', w3', ha']
            · apply Finset.mem_union_left
              simp only [P_inr, Finset.mem_biUnion]
              have hmemT1 : ∀ (y : V10), y ∈ T1 ↔ y.1 ∈ T1V := fun y => by
                simp only [T1V, Finset.mem_map, Function.Embedding.coeFn_mk]
                exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ => by rwa [Subtype.ext hzy] at hz⟩
              rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hadj (Fin.ext h)) with hlt | hgt
              · refine ⟨Sum.inr ⟨(a, b), hlt, haQ, hbQ, hadj⟩, ?_, by simp [haT]⟩
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, M10, u10, v10, hmemT1]
                exact Or.inl ⟨haT, hbT⟩
              · refine ⟨Sum.inr ⟨(b, a), hgt, hbQ, haQ, hadj.symm⟩, ?_, by simp [hbT]⟩
                simp only [CubicMulti.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, M10, u10, v10, hmemT1]
                exact Or.inr ⟨haT, hbT⟩
          have hPinr_le : P_inr.card ≤ (M10.cutEdges T1).card := by
            calc P_inr.card ≤ ∑ e ∈ M10.cutEdges T1, (match e with
                  | Sum.inl _ => (∅ : Finset (Fin 14 × Fin 14))
                  | Sum.inr p => if p.1.1 ∈ T1V then {(p.1.1, p.1.2)} else {(p.1.2, p.1.1)}).card := Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ M10.cutEdges T1, 1 := by
                  refine Finset.sum_le_sum fun e _ => ?_
                  rcases e with _ | _
                  · simp
                  · dsimp only; split_ifs <;> simp
              _ = (M10.cutEdges T1).card := by simp
          have hPsp_le : P_sp.card ≤ (if w0' ∈ T1 then 1 else 0) + (if w1' ∈ T1 then 1 else 0) +
              (if w2' ∈ T1 then 1 else 0) + (if w3' ∈ T1 then 1 else 0) := by
            have h1 := Finset.card_union_le ((if w0' ∈ T1 then {(w0, q0)} else ∅) ∪ (if w1' ∈ T1 then {(w1, q1)} else ∅) ∪ (if w2' ∈ T1 then {(w2, q2)} else ∅)) (if w3' ∈ T1 then {(w3, q3)} else ∅)
            have h2 := Finset.card_union_le ((if w0' ∈ T1 then {(w0, q0)} else ∅) ∪ (if w1' ∈ T1 then {(w1, q1)} else ∅)) (if w2' ∈ T1 then {(w2, q2)} else ∅)
            have h3 := Finset.card_union_le (if w0' ∈ T1 then {(w0, q0)} else ∅) (if w1' ∈ T1 then {(w1, q1)} else ∅)
            have h4 : ∀ (p : Prop) [Decidable p] (a : Fin 14 × Fin 14), (if p then ({a} : Finset (Fin 14 × Fin 14)) else ∅).card = if p then 1 else 0 := fun p _ a => by split_ifs <;> simp
            rw [h4] at h1; rw [h4] at h2; rw [h4, h4] at h3; dsimp [P_sp]; omega
          have := Finset.card_le_card hsub
          have := Finset.card_union_le P_inr P_sp
          omega
    exact M10.colorable10_or_petersen hM10_B hV10_card
  -- Now dispatch on hM10_res!
  rcases hM10_res with ⟨c', hc'⟩ | ⟨hM10_simp, e10, he10⟩
  · -- Branch A: lift 3-edge-coloring of M10 to G!
    let col0 := c' (Sum.inl 0)
    let col1 := c' (Sum.inl 1)
    obtain ⟨q_c01, q_c12, q_c23, q_c30, hq0_ok, hq1_ok, hq2_ok, hq3_ok⟩ :
        ∃ c01 c12 c23 c30 : Fin 3,
          (col0 ≠ c01 ∧ col0 ≠ c30 ∧ c01 ≠ c30) ∧
          (col0 ≠ c01 ∧ col0 ≠ c12 ∧ c01 ≠ c12) ∧
          (col1 ≠ c12 ∧ col1 ≠ c23 ∧ c12 ≠ c23) ∧
          (col1 ≠ c23 ∧ col1 ≠ c30 ∧ c23 ≠ c30) := by
      by_cases hEq : col0 = col1
      · obtain ⟨a, b, ha, hb, hab⟩ := fin3_two_others col0
        exact ⟨a, b, a, b, ⟨ha.symm, hb.symm, hab⟩, ⟨ha.symm, hb.symm, hab⟩,
          ⟨by rw [← hEq]; exact hb.symm, by rw [← hEq]; exact ha.symm, hab.symm⟩,
          ⟨by rw [← hEq]; exact ha.symm, by rw [← hEq]; exact hb.symm, hab⟩⟩
      · obtain ⟨c3, hc30, hc31⟩ := fin3_third col0 col1 hEq
        exact ⟨col1, c3, col0, c3, ⟨hEq, hc30.symm, hc31.symm⟩, ⟨hEq, hc30.symm, hc31.symm⟩,
          ⟨hc31.symm, Ne.symm hEq, hc30⟩, ⟨Ne.symm hEq, hc31.symm, hc30.symm⟩⟩
    let colOrd (a b : Fin 14) : Fin 3 :=
      if h : a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b then c' (Sum.inr ⟨(a, b), h⟩)
      else if (a = q0 ∧ b = w0) ∨ (a = w0 ∧ b = q0) ∨ (a = q1 ∧ b = w1) ∨ (a = w1 ∧ b = q1) then col0
      else if (a = q2 ∧ b = w2) ∨ (a = w2 ∧ b = q2) ∨ (a = q3 ∧ b = w3) ∨ (a = w3 ∧ b = q3) then col1
      else if (a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0) then q_c01
      else if (a = q1 ∧ b = q2) ∨ (a = q2 ∧ b = q1) then q_c12
      else if (a = q2 ∧ b = q3) ∨ (a = q3 ∧ b = q2) then q_c23
      else q_c30
    let colSym (a b : Fin 14) : Fin 3 := if a.1 ≤ b.1 then colOrd a b else colOrd b a
    have hsym : ∀ a b, colSym a b = colSym b a := fun a b => by
      dsimp [colSym]
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · have h1 : a.1 ≤ b.1 := le_of_lt h
        have h2 : ¬ b.1 ≤ a.1 := not_le_of_gt h
        simp [h1, h2]
      · have hab : a = b := Fin.ext h; subst hab; simp
      · have h1 : ¬ a.1 ≤ b.1 := not_le_of_gt h
        have h2 : b.1 ≤ a.1 := le_of_lt h
        simp [h1, h2]
    have hcol_out : ∀ (a b : Fin 14) (ha : a ∉ Q) (hb : b ∉ Q), G.Adj a b →
        ∃ p : {p : Fin 14 × Fin 14 // p.1.1 < p.2.1 ∧ p.1 ∉ Q ∧ p.2 ∉ Q ∧ G.Adj p.1 p.2},
          (u10 (Sum.inr p) = ⟨a, ha⟩ ∨ v10 (Sum.inr p) = ⟨a, ha⟩) ∧ colSym a b = c' (Sum.inr p) := by
      intro a b ha hb hab
      rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with hlt | hgt
      · refine ⟨⟨(a, b), hlt, ha, hb, hab⟩, Or.inl rfl, ?_⟩
        dsimp only [colSym]; rw [if_pos (le_of_lt hlt)]; dsimp only [colOrd]; rw [dif_pos ⟨hlt, ha, hb, hab⟩]
      · refine ⟨⟨(b, a), hgt, hb, ha, hab.symm⟩, Or.inr rfl, ?_⟩
        dsimp only [colSym]; rw [if_neg (not_le_of_gt hgt)]; dsimp only [colOrd]; rw [dif_pos ⟨hgt, hb, ha, hab.symm⟩]
    -- Direct value lemmas for Q edges and spokes (fast explicit dif_neg / if_neg, zero simp)!
    have hq_ne_w : ∀ q ∈ Q, ∀ w, w ∉ Q → q ≠ w := fun q hq w hw heq => hw (heq ▸ hq)
    have hq0Q : q0 ∈ Q := by simp [Q]
    have hq1Q : q1 ∈ Q := by simp [Q]
    have hq2Q : q2 ∈ Q := by simp [Q]
    have hq3Q : q3 ∈ Q := by simp [Q]
    have hcs_sp0 : colSym q0 w0 = col0 := by
      have h1 : ∀ a b : Fin 14, (a = q0 ∧ b = w0) ∨ (a = w0 ∧ b = q0) → colOrd a b = col0 := fun a b h => by
        have hn : ¬ (a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b) := by
          rintro ⟨_, ha, hb, _⟩; rcases h with ⟨ha', _⟩ | ⟨_, hb'⟩ <;> [exact ha (ha' ▸ hq0Q); exact hb (hb' ▸ hq0Q)]
        dsimp only [colOrd]; rw [dif_neg hn, if_pos (h.elim Or.inl (fun h' => Or.inr (Or.inl h')))]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_sp1 : colSym q1 w1 = col0 := by
      have h1 : ∀ a b : Fin 14, (a = q1 ∧ b = w1) ∨ (a = w1 ∧ b = q1) → colOrd a b = col0 := fun a b h => by
        have hn : ¬ (a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b) := by
          rintro ⟨_, ha, hb, _⟩; rcases h with ⟨ha', _⟩ | ⟨_, hb'⟩ <;> [exact ha (ha' ▸ hq1Q); exact hb (hb' ▸ hq1Q)]
        dsimp only [colOrd]; rw [dif_neg hn, if_pos (Or.inr (Or.inr h))]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_sp2 : colSym q2 w2 = col1 := by
      have h1 : ∀ a b : Fin 14, (a = q2 ∧ b = w2) ∨ (a = w2 ∧ b = q2) → colOrd a b = col1 := fun a b h => by
        have hn : ¬ (a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b) := by
          rintro ⟨_, ha, hb, _⟩; rcases h with ⟨ha', _⟩ | ⟨_, hb'⟩ <;> [exact ha (ha' ▸ hq2Q); exact hb (hb' ▸ hq2Q)]
        have hn0 : ¬ ((a = q0 ∧ b = w0) ∨ (a = w0 ∧ b = q0) ∨ (a = q1 ∧ b = w1) ∨ (a = w1 ∧ b = q1)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩)
            · exact hq02 h'.symm
            · exact hq_ne_w q2 hq2Q w0 hw0Q h'
            · exact hq12 h'.symm
            · exact hq_ne_w q2 hq2Q w1 hw1Q h'
          · rw [ha, hb]; rintro (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩)
            · exact hq_ne_w q2 hq2Q w0 hw0Q h'
            · exact hq02 h'.symm
            · exact hq_ne_w q2 hq2Q w1 hw1Q h'
            · exact hq12 h'.symm
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_pos (h.elim Or.inl (fun h' => Or.inr (Or.inl h')))]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_sp3 : colSym q3 w3 = col1 := by
      have h1 : ∀ a b : Fin 14, (a = q3 ∧ b = w3) ∨ (a = w3 ∧ b = q3) → colOrd a b = col1 := fun a b h => by
        have hn : ¬ (a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b) := by
          rintro ⟨_, ha, hb, _⟩; rcases h with ⟨ha', _⟩ | ⟨_, hb'⟩ <;> [exact ha (ha' ▸ hq3Q); exact hb (hb' ▸ hq3Q)]
        have hn0 : ¬ ((a = q0 ∧ b = w0) ∨ (a = w0 ∧ b = q0) ∨ (a = q1 ∧ b = w1) ∨ (a = w1 ∧ b = q1)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩)
            · exact hq03 h'.symm
            · exact hq_ne_w q3 hq3Q w0 hw0Q h'
            · exact hq13 h'.symm
            · exact hq_ne_w q3 hq3Q w1 hw1Q h'
          · rw [ha, hb]; rintro (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩)
            · exact hq_ne_w q3 hq3Q w0 hw0Q h'
            · exact hq03 h'.symm
            · exact hq_ne_w q3 hq3Q w1 hw1Q h'
            · exact hq13 h'.symm
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_pos (Or.inr (Or.inr h))]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hno_sp_of_Q : ∀ a b, a ∈ Q → b ∈ Q →
        ¬ (a.1 < b.1 ∧ a ∉ Q ∧ b ∉ Q ∧ G.Adj a b) ∧
        ¬ ((a = q0 ∧ b = w0) ∨ (a = w0 ∧ b = q0) ∨ (a = q1 ∧ b = w1) ∨ (a = w1 ∧ b = q1)) ∧
        ¬ ((a = q2 ∧ b = w2) ∨ (a = w2 ∧ b = q2) ∨ (a = q3 ∧ b = w3) ∨ (a = w3 ∧ b = q3)) := by
      intro a b ha hb
      refine ⟨fun ⟨_, h, _⟩ => h ha, ?_, ?_⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> [exact hw0Q (h ▸ hb); exact hw0Q (h ▸ ha); exact hw1Q (h ▸ hb); exact hw1Q (h ▸ ha)]
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> [exact hw2Q (h ▸ hb); exact hw2Q (h ▸ ha); exact hw3Q (h ▸ hb); exact hw3Q (h ▸ ha)]
    have hcs_q01 : colSym q0 q1 = q_c01 := by
      have h1 : ∀ a b : Fin 14, (a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0) → colOrd a b = q_c01 := fun a b h => by
        have haQ : a ∈ Q := by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact ha ▸ hq0Q; exact ha ▸ hq1Q]
        have hbQ : b ∈ Q := by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [exact hb ▸ hq1Q; exact hb ▸ hq0Q]
        obtain ⟨hn, hn0, hn1⟩ := hno_sp_of_Q a b haQ hbQ
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_neg hn1, if_pos h]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_q12 : colSym q1 q2 = q_c12 := by
      have h1 : ∀ a b : Fin 14, (a = q1 ∧ b = q2) ∨ (a = q2 ∧ b = q1) → colOrd a b = q_c12 := fun a b h => by
        have haQ : a ∈ Q := by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact ha ▸ hq1Q; exact ha ▸ hq2Q]
        have hbQ : b ∈ Q := by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [exact hb ▸ hq2Q; exact hb ▸ hq1Q]
        obtain ⟨hn, hn0, hn1⟩ := hno_sp_of_Q a b haQ hbQ
        have hn2 : ¬ ((a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', h''⟩ | ⟨h', h''⟩)
          · exact hq01 h'.symm
          · exact hq02 h''.symm
          · exact hq02 h'.symm
          · exact hq01 h''.symm
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_neg hn1, if_neg hn2, if_pos h]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_q23 : colSym q2 q3 = q_c23 := by
      have h1 : ∀ a b : Fin 14, (a = q2 ∧ b = q3) ∨ (a = q3 ∧ b = q2) → colOrd a b = q_c23 := fun a b h => by
        have haQ : a ∈ Q := by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact ha ▸ hq2Q; exact ha ▸ hq3Q]
        have hbQ : b ∈ Q := by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [exact hb ▸ hq3Q; exact hb ▸ hq2Q]
        obtain ⟨hn, hn0, hn1⟩ := hno_sp_of_Q a b haQ hbQ
        have hn2 : ¬ ((a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', _⟩ | ⟨h', _⟩)
          · exact hq02 h'.symm
          · exact hq12 h'.symm
          · exact hq03 h'.symm
          · exact hq13 h'.symm
        have hn3 : ¬ ((a = q1 ∧ b = q2) ∨ (a = q2 ∧ b = q1)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', h''⟩ | ⟨h', h''⟩)
          · exact hq12 h'.symm
          · exact hq13 h''.symm
          · exact hq13 h'.symm
          · exact hq12 h''.symm
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_pos h]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    have hcs_q30 : colSym q3 q0 = q_c30 := by
      have h1 : ∀ a b : Fin 14, (a = q3 ∧ b = q0) ∨ (a = q0 ∧ b = q3) → colOrd a b = q_c30 := fun a b h => by
        have haQ : a ∈ Q := by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact ha ▸ hq3Q; exact ha ▸ hq0Q]
        have hbQ : b ∈ Q := by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [exact hb ▸ hq0Q; exact hb ▸ hq3Q]
        obtain ⟨hn, hn0, hn1⟩ := hno_sp_of_Q a b haQ hbQ
        have hn2 : ¬ ((a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', h''⟩ | ⟨h', h''⟩)
          · exact hq03 h'.symm
          · exact hq13 h'.symm
          · exact hq13 h''.symm
          · exact hq01 h'
        have hn3 : ¬ ((a = q1 ∧ b = q2) ∨ (a = q2 ∧ b = q1)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', _⟩ | ⟨h', _⟩)
          · exact hq13 h'.symm
          · exact hq23 h'.symm
          · exact hq01 h'
          · exact hq02 h'
        have hn4 : ¬ ((a = q2 ∧ b = q3) ∨ (a = q3 ∧ b = q2)) := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rintro (⟨h', h''⟩ | ⟨h', h''⟩)
          · exact hq23 h'.symm
          · exact hq02 h''
          · exact hq02 h'
          · exact hq03 h'
        dsimp only [colOrd]; rw [dif_neg hn, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]
      dsimp only [colSym]; split_ifs
      · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩)
    refine ⟨Sym2.lift ⟨colSym, hsym⟩, ?_⟩
    intro x s1 hs1 s2 hs2 hceq
    simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet] at hs1 hs2
    rcases hs1 with ⟨hE1, hx1⟩; rcases hs2 with ⟨hE2, hx2⟩
    obtain ⟨y1, rfl⟩ := Sym2.mem_iff_exists.mp hx1
    obtain ⟨y2, rfl⟩ := Sym2.mem_iff_exists.mp hx2
    by_contra hne
    have hy12 : y1 ≠ y2 := fun h => hne (by rw [h])
    have hadj1 : G.Adj x y1 := hE1
    have hadj2 : G.Adj x y2 := hE2
    have hcs_eq : colSym x y1 = colSym x y2 := by simpa [Sym2.lift_mk] using hceq
    by_cases hxQ : x ∈ Q
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with hx | hx | hx | hx
      · rw [hx] at hadj1 hadj2 hcs_eq
        have hm1 : y1 ∈ ({q1, q3, w0} : Finset (Fin 14)) := hNq0 ▸ (by simp [hadj1])
        have hm2 : y2 ∈ ({q1, q3, w0} : Finset (Fin 14)) := hNq0 ▸ (by simp [hadj2])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;> rw [h1, h2] at hy12 hcs_eq
        · exact hy12 rfl
        · rw [hcs_q01, hsym q0 q3, hcs_q30] at hcs_eq; exact hq0_ok.2.2 hcs_eq
        · rw [hcs_q01, hcs_sp0] at hcs_eq; exact hq0_ok.1 hcs_eq.symm
        · rw [hsym q0 q3, hcs_q30, hcs_q01] at hcs_eq; exact hq0_ok.2.2 hcs_eq.symm
        · exact hy12 rfl
        · rw [hsym q0 q3, hcs_q30, hcs_sp0] at hcs_eq; exact hq0_ok.2.1 hcs_eq.symm
        · rw [hcs_sp0, hcs_q01] at hcs_eq; exact hq0_ok.1 hcs_eq
        · rw [hcs_sp0, hsym q0 q3, hcs_q30] at hcs_eq; exact hq0_ok.2.1 hcs_eq
        · exact hy12 rfl
      · rw [hx] at hadj1 hadj2 hcs_eq
        have hm1 : y1 ∈ ({q0, q2, w1} : Finset (Fin 14)) := hNq1 ▸ (by simp [hadj1])
        have hm2 : y2 ∈ ({q0, q2, w1} : Finset (Fin 14)) := hNq1 ▸ (by simp [hadj2])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;> rw [h1, h2] at hy12 hcs_eq
        · exact hy12 rfl
        · rw [hsym q1 q0, hcs_q01, hcs_q12] at hcs_eq; exact hq1_ok.2.2 hcs_eq
        · rw [hsym q1 q0, hcs_q01, hcs_sp1] at hcs_eq; exact hq1_ok.1 hcs_eq.symm
        · rw [hcs_q12, hsym q1 q0, hcs_q01] at hcs_eq; exact hq1_ok.2.2 hcs_eq.symm
        · exact hy12 rfl
        · rw [hcs_q12, hcs_sp1] at hcs_eq; exact hq1_ok.2.1 hcs_eq.symm
        · rw [hcs_sp1, hsym q1 q0, hcs_q01] at hcs_eq; exact hq1_ok.1 hcs_eq
        · rw [hcs_sp1, hcs_q12] at hcs_eq; exact hq1_ok.2.1 hcs_eq
        · exact hy12 rfl
      · rw [hx] at hadj1 hadj2 hcs_eq
        have hm1 : y1 ∈ ({q1, q3, w2} : Finset (Fin 14)) := hNq2 ▸ (by simp [hadj1])
        have hm2 : y2 ∈ ({q1, q3, w2} : Finset (Fin 14)) := hNq2 ▸ (by simp [hadj2])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;> rw [h1, h2] at hy12 hcs_eq
        · exact hy12 rfl
        · rw [hsym q2 q1, hcs_q12, hcs_q23] at hcs_eq; exact hq2_ok.2.2 hcs_eq
        · rw [hsym q2 q1, hcs_q12, hcs_sp2] at hcs_eq; exact hq2_ok.1 hcs_eq.symm
        · rw [hcs_q23, hsym q2 q1, hcs_q12] at hcs_eq; exact hq2_ok.2.2 hcs_eq.symm
        · exact hy12 rfl
        · rw [hcs_q23, hcs_sp2] at hcs_eq; exact hq2_ok.2.1 hcs_eq.symm
        · rw [hcs_sp2, hsym q2 q1, hcs_q12] at hcs_eq; exact hq2_ok.1 hcs_eq
        · rw [hcs_sp2, hcs_q23] at hcs_eq; exact hq2_ok.2.1 hcs_eq
        · exact hy12 rfl
      · rw [hx] at hadj1 hadj2 hcs_eq
        have hm1 : y1 ∈ ({q0, q2, w3} : Finset (Fin 14)) := hNq3 ▸ (by simp [hadj1])
        have hm2 : y2 ∈ ({q0, q2, w3} : Finset (Fin 14)) := hNq3 ▸ (by simp [hadj2])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;> rw [h1, h2] at hy12 hcs_eq
        · exact hy12 rfl
        · rw [hcs_q30, hsym q3 q2, hcs_q23] at hcs_eq; exact hq3_ok.2.2 hcs_eq.symm
        · rw [hcs_q30, hcs_sp3] at hcs_eq; exact hq3_ok.2.1 hcs_eq.symm
        · rw [hsym q3 q2, hcs_q23, hcs_q30] at hcs_eq; exact hq3_ok.2.2 hcs_eq
        · exact hy12 rfl
        · rw [hsym q3 q2, hcs_q23, hcs_sp3] at hcs_eq; exact hq3_ok.1 hcs_eq.symm
        · rw [hcs_sp3, hcs_q30] at hcs_eq; exact hq3_ok.2.1 hcs_eq
        · rw [hcs_sp3, hsym q3 q2, hcs_q23] at hcs_eq; exact hq3_ok.1 hcs_eq
        · exact hy12 rfl
    · -- x ∉ Q: map edges to M10!
      by_cases hy1Q : y1 ∈ Q <;> by_cases hy2Q : y2 ∈ Q
      · rcases hQ_adj_unique x hxQ y1 hy1Q hadj1 with ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩ <;>
        rcases hQ_adj_unique x hxQ y2 hy2Q hadj2 with ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩
        · exact hy12 (hy1.trans hy2.symm)
        · exact hw01 (hx1.symm.trans hx2)
        · exact hw02 (hx1.symm.trans hx2)
        · exact hw30.symm (hx1.symm.trans hx2)
        · exact hw01.symm (hx1.symm.trans hx2)
        · exact hy12 (hy1.trans hy2.symm)
        · exact hw12 (hx1.symm.trans hx2)
        · exact hw13 (hx1.symm.trans hx2)
        · exact hw02.symm (hx1.symm.trans hx2)
        · exact hw12.symm (hx1.symm.trans hx2)
        · exact hy12 (hy1.trans hy2.symm)
        · exact hw23 (hx1.symm.trans hx2)
        · exact hw30 (hx1.symm.trans hx2)
        · exact hw13.symm (hx1.symm.trans hx2)
        · exact hw23.symm (hx1.symm.trans hx2)
        · exact hy12 (hy1.trans hy2.symm)
      · obtain ⟨p2, he2inc, he2col⟩ := hcol_out x y2 hxQ hy2Q hadj2
        rcases hQ_adj_unique x hxQ y1 hy1Q hadj1 with ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩ | ⟨hy1, hx1⟩
        · rw [he2col, hy1, hx1, hsym w0 q0, hcs_sp0] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inl 0) (Sum.inr p2) (Or.inl (Subtype.ext hx1.symm)) he2inc (by simp) hcs_eq
        · rw [he2col, hy1, hx1, hsym w1 q1, hcs_sp1] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inl 0) (Sum.inr p2) (Or.inr (Subtype.ext hx1.symm)) he2inc (by simp) hcs_eq
        · rw [he2col, hy1, hx1, hsym w2 q2, hcs_sp2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inl 1) (Sum.inr p2) (Or.inl (Subtype.ext hx1.symm)) he2inc (by simp) hcs_eq
        · rw [he2col, hy1, hx1, hsym w3 q3, hcs_sp3] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inl 1) (Sum.inr p2) (Or.inr (Subtype.ext hx1.symm)) he2inc (by simp) hcs_eq
      · obtain ⟨p1, he1inc, he1col⟩ := hcol_out x y1 hxQ hy1Q hadj1
        rcases hQ_adj_unique x hxQ y2 hy2Q hadj2 with ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩
        · rw [he1col, hy2, hx2, hsym w0 q0, hcs_sp0] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inr p1) (Sum.inl 0) he1inc (Or.inl (Subtype.ext hx2.symm)) (by simp) hcs_eq
        · rw [he1col, hy2, hx2, hsym w1 q1, hcs_sp1] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inr p1) (Sum.inl 0) he1inc (Or.inr (Subtype.ext hx2.symm)) (by simp) hcs_eq
        · rw [he1col, hy2, hx2, hsym w2 q2, hcs_sp2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inr p1) (Sum.inl 1) he1inc (Or.inl (Subtype.ext hx2.symm)) (by simp) hcs_eq
        · rw [he1col, hy2, hx2, hsym w3 q3, hcs_sp3] at hcs_eq
          exact hc' ⟨x, hxQ⟩ (Sum.inr p1) (Sum.inl 1) he1inc (Or.inr (Subtype.ext hx2.symm)) (by simp) hcs_eq
      · -- Both y1, y2 ∉ Q!
        rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hadj1 (Fin.ext h)) with hlt1 | hgt1 <;>
        rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hadj2 (Fin.ext h)) with hlt2 | hgt2
        · have he1 : colSym x y1 = c' (Sum.inr ⟨(x, y1), hlt1, hxQ, hy1Q, hadj1⟩) := by
            dsimp only [colSym]; rw [if_pos (le_of_lt hlt1)]; dsimp only [colOrd]; rw [dif_pos ⟨hlt1, hxQ, hy1Q, hadj1⟩]
          have he2 : colSym x y2 = c' (Sum.inr ⟨(x, y2), hlt2, hxQ, hy2Q, hadj2⟩) := by
            dsimp only [colSym]; rw [if_pos (le_of_lt hlt2)]; dsimp only [colOrd]; rw [dif_pos ⟨hlt2, hxQ, hy2Q, hadj2⟩]
          rw [he1, he2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ _ _ (Or.inl rfl) (Or.inl rfl)
            (fun h => hy12 (congrArg (fun z : E10 => match z with | Sum.inr p => p.1.2 | Sum.inl _ => y1) h)) hcs_eq
        · have he1 : colSym x y1 = c' (Sum.inr ⟨(x, y1), hlt1, hxQ, hy1Q, hadj1⟩) := by
            dsimp only [colSym]; rw [if_pos (le_of_lt hlt1)]; dsimp only [colOrd]; rw [dif_pos ⟨hlt1, hxQ, hy1Q, hadj1⟩]
          have he2 : colSym x y2 = c' (Sum.inr ⟨(y2, x), hgt2, hy2Q, hxQ, hadj2.symm⟩) := by
            dsimp only [colSym]; rw [if_neg (not_le_of_gt hgt2)]; dsimp only [colOrd]; rw [dif_pos ⟨hgt2, hy2Q, hxQ, hadj2.symm⟩]
          rw [he1, he2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ _ _ (Or.inl rfl) (Or.inr rfl)
            (fun h => by have hv : x.1 = y2.1 := congrArg Fin.val (congrArg (fun z : E10 => match z with | Sum.inr p => p.1.1 | Sum.inl _ => x) h); omega) hcs_eq
        · have he1 : colSym x y1 = c' (Sum.inr ⟨(y1, x), hgt1, hy1Q, hxQ, hadj1.symm⟩) := by
            dsimp only [colSym]; rw [if_neg (not_le_of_gt hgt1)]; dsimp only [colOrd]; rw [dif_pos ⟨hgt1, hy1Q, hxQ, hadj1.symm⟩]
          have he2 : colSym x y2 = c' (Sum.inr ⟨(x, y2), hlt2, hxQ, hy2Q, hadj2⟩) := by
            dsimp only [colSym]; rw [if_pos (le_of_lt hlt2)]; dsimp only [colOrd]; rw [dif_pos ⟨hlt2, hxQ, hy2Q, hadj2⟩]
          rw [he1, he2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ _ _ (Or.inr rfl) (Or.inl rfl)
            (fun h => by have hv : y1.1 = x.1 := congrArg Fin.val (congrArg (fun z : E10 => match z with | Sum.inr p => p.1.1 | Sum.inl _ => x) h); omega) hcs_eq
        · have he1 : colSym x y1 = c' (Sum.inr ⟨(y1, x), hgt1, hy1Q, hxQ, hadj1.symm⟩) := by
            dsimp only [colSym]; rw [if_neg (not_le_of_gt hgt1)]; dsimp only [colOrd]; rw [dif_pos ⟨hgt1, hy1Q, hxQ, hadj1.symm⟩]
          have he2 : colSym x y2 = c' (Sum.inr ⟨(y2, x), hgt2, hy2Q, hxQ, hadj2.symm⟩) := by
            dsimp only [colSym]; rw [if_neg (not_le_of_gt hgt2)]; dsimp only [colOrd]; rw [dif_pos ⟨hgt2, hy2Q, hxQ, hadj2.symm⟩]
          rw [he1, he2] at hcs_eq
          exact hc' ⟨x, hxQ⟩ _ _ (Or.inr rfl) (Or.inr rfl)
            (fun h => hy12 (congrArg (fun z : E10 => match z with | Sum.inr p => p.1.1 | Sum.inl _ => y1) h)) hcs_eq
  · -- Branch B: M10 is simple and isomorphic to Petersen!
    -- Find Petersen edges k0 = (x0, x1) and k1 = (x2, x3) corresponding to (w0, w1) and (w2, w3)!
    let x0 : Fin 10 := e10.symm ⟨w0, hw0Q⟩
    let x1 : Fin 10 := e10.symm ⟨w1, hw1Q⟩
    let x2 : Fin 10 := e10.symm ⟨w2, hw2Q⟩
    let x3 : Fin 10 := e10.symm ⟨w3, hw3Q⟩
    have hx01_pet : isPet10 x0 x1 = true := by
      rw [← he10 x0 x1, e10.apply_symm_apply, e10.apply_symm_apply]
      exact ⟨Sum.inl 0, Or.inl ⟨rfl, rfl⟩⟩
    have hx23_pet : isPet10 x2 x3 = true := by
      rw [← he10 x2 x3, e10.apply_symm_apply, e10.apply_symm_apply]
      exact ⟨Sum.inl 1, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨k0, hk0⟩ := find_petEdge x0 x1 hx01_pet
    obtain ⟨k1, hk1⟩ := find_petEdge x2 x3 hx23_pet
    have hx_disj : x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 :=
      ⟨fun h => hw02 (congrArg Subtype.val (e10.symm.injective h)),
       fun h => hw30.symm (congrArg Subtype.val (e10.symm.injective h)),
       fun h => hw12 (congrArg Subtype.val (e10.symm.injective h)),
       fun h => hw13 (congrArg Subtype.val (e10.symm.injective h))⟩
    have hk01_ne : k0 ≠ k1 := by
      intro h; subst h
      rcases hk0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hk1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact hx_disj.1 (Fin.ext (a1.symm.trans b1))
      · exact hx_disj.2.1 (Fin.ext (a1.symm.trans b1))
      · exact hx_disj.2.2.1 (Fin.ext (a1.symm.trans b1))
      · exact hx_disj.2.2.2 (Fin.ext (a1.symm.trans b1))
    -- Helper: given (i, j) with i.1 < j.1, disjoint endpoints, and 4-cycle (r0,r1,r2,r3) whose spokes attach to (petEdge i).1, (petEdge i).2, c, d!
    have hsolve_inf : ∀ (i j : Fin 15) (flip : Bool) (r0 r1 r2 r3 : Fin 14),
        i.1 < j.1 → petDisj i j = true →
        ({r0, r1, r2, r3} : Finset (Fin 14)) = Q →
        r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
        G.Adj r0 r1 → G.Adj r1 r2 → G.Adj r2 r3 → G.Adj r3 r0 →
        G.Adj r0 (e10 ⟨(petEdge i).1.1, (petEdge_lt10 i).1⟩).1 →
        G.Adj r1 (e10 ⟨(petEdge i).2.1, (petEdge_lt10 i).2⟩).1 →
        G.Adj r2 (e10 ⟨(if flip then (petEdge j).2 else (petEdge j).1).1, by split_ifs <;> [exact (petEdge_lt10 j).2; exact (petEdge_lt10 j).1]⟩).1 →
        G.Adj r3 (e10 ⟨(if flip then (petEdge j).1 else (petEdge j).2).1, by split_ifs <;> [exact (petEdge_lt10 j).1; exact (petEdge_lt10 j).2]⟩).1 →
        (∀ x y : Fin 10, G.Adj (e10 x).1 (e10 y).1 →
          ¬ ((petEdge i).1.1 = x.1 ∧ (petEdge i).2.1 = y.1 ∨ (petEdge i).1.1 = y.1 ∧ (petEdge i).2.1 = x.1) ∧
          ¬ ((petEdge j).1.1 = x.1 ∧ (petEdge j).2.1 = y.1 ∨ (petEdge j).1.1 = y.1 ∧ (petEdge j).2.1 = x.1)) →
        ColorableG G := by
      intro i j flip r0 r1 r2 r3 hij hdisj hRQ hr01 hr02 hr03 hr12 hr13 hr23 ha01' ha12' ha23' ha30' hs0 hs1 hs2 hs3 hno_ij
      let eFun : Fin 14 → Fin 14 := fun z =>
        if h : z.1 < 10 then (e10 ⟨z.1, h⟩).1
        else if z.1 = 10 then r0
        else if z.1 = 11 then r1
        else if z.1 = 12 then r2
        else r3
      have hrQ : r0 ∈ Q ∧ r1 ∈ Q ∧ r2 ∈ Q ∧ r3 ∈ Q := by
        rw [← hRQ]; simp
      have heFun_inj : Function.Injective eFun := by
        intro a b hab
        dsimp only [eFun] at hab
        by_cases ha : a.1 < 10 <;> by_cases hb : b.1 < 10
        · rw [dif_pos ha, dif_pos hb] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (e10.injective (Subtype.ext hab)))
        · exfalso; rw [dif_pos ha, dif_neg hb] at hab
          have hmem : (if b.1 = 10 then r0 else if b.1 = 11 then r1 else if b.1 = 12 then r2 else r3) ∈ Q := by
            split_ifs <;> [exact hrQ.1; exact hrQ.2.1; exact hrQ.2.2.1; exact hrQ.2.2.2]
          rw [← hab] at hmem; exact (e10 ⟨a.1, ha⟩).2 hmem
        · exfalso; rw [dif_neg ha, dif_pos hb] at hab
          have hmem : (if a.1 = 10 then r0 else if a.1 = 11 then r1 else if a.1 = 12 then r2 else r3) ∈ Q := by
            split_ifs <;> [exact hrQ.1; exact hrQ.2.1; exact hrQ.2.2.1; exact hrQ.2.2.2]
          rw [hab] at hmem; exact (e10 ⟨b.1, hb⟩).2 hmem
        · rw [dif_neg ha, dif_neg hb] at hab
          have ha' : a.1 = 10 ∨ a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
          have hb' : b.1 = 10 ∨ b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
          rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb'
          all_goals simp [ha', hb'] at hab
          all_goals first | exact Fin.ext (by omega) | exact absurd hab hr01 | exact absurd hab.symm hr01 |
            exact absurd hab hr02 | exact absurd hab.symm hr02 | exact absurd hab hr03 | exact absurd hab.symm hr03 |
            exact absurd hab hr12 | exact absurd hab.symm hr12 | exact absurd hab hr13 | exact absurd hab.symm hr13 |
            exact absurd hab hr23 | exact absurd hab.symm hr23
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heFun_inj)
      let H : SimpleGraph (Fin 14) := G.comap e14
      apply colorable_of_equiv (H := H) e14 (fun _ _ => Iff.rfl)
      apply colorable_of_checkColList H (edgesPetInf i j flip) (certPetInf i j flip) _ (all_petInf_ok i j flip hij hdisj)
      intro a b hab
      -- Every edge of H is in edgesPetInf i j flip!
      change G.Adj (eFun a) (eFun b) at hab
      by_cases ha : a.1 < 10 <;> by_cases hb : b.1 < 10
      · simp only [eFun, dif_pos ha, dif_pos hb] at hab
        let xa : Fin 10 := ⟨a.1, ha⟩
        let xb : Fin 10 := ⟨b.1, hb⟩
        have hM10_adj : ∃ ed : E10, (u10 ed = e10 xa ∧ v10 ed = e10 xb) ∨ (u10 ed = e10 xb ∧ v10 ed = e10 xa) := by
          rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with hlt | hgt
          · exact ⟨Sum.inr ⟨((e10 xa).1, (e10 xb).1), hlt, (e10 xa).2, (e10 xb).2, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨Sum.inr ⟨((e10 xb).1, (e10 xa).1), hgt, (e10 xb).2, (e10 xa).2, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        have hpet : isPet10 xa xb = true := (he10 xa xb).mp hM10_adj
        obtain ⟨k, hk⟩ := find_petEdge xa xb hpet
        have hno := hno_ij xa xb hab
        have hki : k ≠ i := fun h => by subst h; exact hno.1 hk
        have hkj : k ≠ j := fun h => by subst h; exact hno.2 hk
        have hkin : petEdge k ∈ (List.finRange 15).filterMap fun k' => if k' == i || k' == j then none else some (petEdge k') := by
          rw [List.mem_filterMap]
          exact ⟨k, List.mem_finRange k, by simp [hki, hkj]⟩
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp only [edgesPetInf, List.mem_append]; left
          have : petEdge k = (a, b) := Prod.ext (Fin.ext h1) (Fin.ext h2)
          rwa [← this]
        · right; simp only [edgesPetInf, List.mem_append]; left
          have : petEdge k = (b, a) := Prod.ext (Fin.ext h1) (Fin.ext h2)
          rwa [← this]
      · -- a < 10, b >= 10: spoke edge!
        -- Each r_m has ONLY 1 neighbor outside Q (namely hs_m)!
        have hsp_uniq : ∀ (r z1 z2 : Fin 14), r ∈ Q → z1 ∉ Q → z2 ∉ Q → G.Adj r z1 → G.Adj r z2 → z1 = z2 := by
          intro r z1 z2 hr hz1 hz2 h1 h2
          rcases hQ_adj_unique z1 hz1 r hr h1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hQ_adj_unique z2 hz2 r hr h2.symm with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
          all_goals first | rfl | exact absurd h hq01 | exact absurd h hq01.symm | exact absurd h hq02 | exact absurd h hq02.symm |
            exact absurd h hq03 | exact absurd h hq03.symm | exact absurd h hq12 | exact absurd h hq12.symm |
            exact absurd h hq13 | exact absurd h hq13.symm | exact absurd h hq23 | exact absurd h hq23.symm
        simp only [eFun, dif_pos ha, dif_neg hb] at hab
        have hb' : b.1 = 10 ∨ b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
        rcases hb' with hb' | hb' | hb' | hb'
        · simp only [hb', ↓reduceIte] at hab
          have heq := hsp_uniq r0 _ _ hrQ.1 (e10 ⟨a.1, ha⟩).2 (e10 _).2 hab.symm hs0
          have haeq : a = (petEdge i).1 := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have hbeq : b = 10 := Fin.ext hb'
          right; rw [haeq, hbeq]; simp [edgesPetInf]
        · rw [hb'] at hab; simp at hab
          have heq := hsp_uniq r1 _ _ hrQ.2.1 (e10 ⟨a.1, ha⟩).2 (e10 _).2 hab.symm hs1
          have haeq : a = (petEdge i).2 := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have hbeq : b = 11 := Fin.ext hb'
          right; rw [haeq, hbeq]; simp [edgesPetInf]
        · rw [hb'] at hab; simp at hab
          have heq := hsp_uniq r2 _ _ hrQ.2.2.1 (e10 ⟨a.1, ha⟩).2 (e10 _).2 hab.symm hs2
          have haeq : a = (if flip then (petEdge j).2 else (petEdge j).1) := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have hbeq : b = 12 := Fin.ext hb'
          right; rw [haeq, hbeq]; cases flip <;> simp [edgesPetInf]
        · rw [hb'] at hab; simp at hab
          have heq := hsp_uniq r3 _ _ hrQ.2.2.2 (e10 ⟨a.1, ha⟩).2 (e10 _).2 hab.symm hs3
          have haeq : a = (if flip then (petEdge j).1 else (petEdge j).2) := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have hbeq : b = 13 := Fin.ext hb'
          right; rw [haeq, hbeq]; cases flip <;> simp [edgesPetInf]
      · -- a >= 10, b < 10: symmetric spoke edge!
        have hsp_uniq : ∀ (r z1 z2 : Fin 14), r ∈ Q → z1 ∉ Q → z2 ∉ Q → G.Adj r z1 → G.Adj r z2 → z1 = z2 := by
          intro r z1 z2 hr hz1 hz2 h1 h2
          rcases hQ_adj_unique z1 hz1 r hr h1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hQ_adj_unique z2 hz2 r hr h2.symm with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
          all_goals first | rfl | exact absurd h hq01 | exact absurd h hq01.symm | exact absurd h hq02 | exact absurd h hq02.symm |
            exact absurd h hq03 | exact absurd h hq03.symm | exact absurd h hq12 | exact absurd h hq12.symm |
            exact absurd h hq13 | exact absurd h hq13.symm | exact absurd h hq23 | exact absurd h hq23.symm
        simp only [eFun, dif_neg ha, dif_pos hb] at hab
        have ha' : a.1 = 10 ∨ a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
        rcases ha' with ha' | ha' | ha' | ha'
        · simp only [ha', ↓reduceIte] at hab
          have heq := hsp_uniq r0 _ _ hrQ.1 (e10 ⟨b.1, hb⟩).2 (e10 _).2 hab hs0
          have hbeq : b = (petEdge i).1 := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have haeq : a = 10 := Fin.ext ha'
          left; rw [haeq, hbeq]; simp [edgesPetInf]
        · rw [ha'] at hab; simp at hab
          have heq := hsp_uniq r1 _ _ hrQ.2.1 (e10 ⟨b.1, hb⟩).2 (e10 _).2 hab hs1
          have hbeq : b = (petEdge i).2 := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have haeq : a = 11 := Fin.ext ha'
          left; rw [haeq, hbeq]; simp [edgesPetInf]
        · rw [ha'] at hab; simp at hab
          have heq := hsp_uniq r2 _ _ hrQ.2.2.1 (e10 ⟨b.1, hb⟩).2 (e10 _).2 hab hs2
          have hbeq : b = (if flip then (petEdge j).2 else (petEdge j).1) := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have haeq : a = 12 := Fin.ext ha'
          left; rw [haeq, hbeq]; cases flip <;> simp [edgesPetInf]
        · rw [ha'] at hab; simp at hab
          have heq := hsp_uniq r3 _ _ hrQ.2.2.2 (e10 ⟨b.1, hb⟩).2 (e10 _).2 hab hs3
          have hbeq : b = (if flip then (petEdge j).1 else (petEdge j).2) := Fin.ext (congrArg (fun z : Fin 10 => z.1) (e10.injective (Subtype.ext heq)))
          have haeq : a = 13 := Fin.ext ha'
          left; rw [haeq, hbeq]; cases flip <;> simp [edgesPetInf]
      · -- Both a, b >= 10: 4-cycle edge (no diagonals by triangle-freeness)!
        simp only [eFun, dif_neg ha, dif_neg hb] at hab
        have ha' : a.1 = 10 ∨ a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
        have hb' : b.1 = 10 ∨ b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
        rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb'
        all_goals (rw [ha', hb'] at hab; simp at hab)
        all_goals first
          | exact absurd rfl (G.ne_of_adj hab)
          | exact absurd hab (fun h => hno3 r0 r1 r2 ha01' ha12' h.symm)
          | exact absurd hab (fun h => hno3 r0 r1 r2 ha01' ha12' h)
          | exact absurd hab (fun h => hno3 r1 r2 r3 ha12' ha23' h.symm)
          | exact absurd hab (fun h => hno3 r1 r2 r3 ha12' ha23' h)
          | (have hae : a = ⟨a.1, a.2⟩ := rfl; have hbe : b = ⟨b.1, b.2⟩ := rfl;
             have : a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega;
             first
             | (left; rw [show a = 10 from Fin.ext ha', show b = 11 from Fin.ext hb']; simp [edgesPetInf])
             | (right; rw [show a = 11 from Fin.ext ha', show b = 10 from Fin.ext hb']; simp [edgesPetInf])
             | (left; rw [show a = 11 from Fin.ext ha', show b = 12 from Fin.ext hb']; simp [edgesPetInf])
             | (right; rw [show a = 12 from Fin.ext ha', show b = 11 from Fin.ext hb']; simp [edgesPetInf])
             | (left; rw [show a = 12 from Fin.ext ha', show b = 13 from Fin.ext hb']; simp [edgesPetInf])
             | (right; rw [show a = 13 from Fin.ext ha', show b = 12 from Fin.ext hb']; simp [edgesPetInf])
             | (left; rw [show a = 13 from Fin.ext ha', show b = 10 from Fin.ext hb']; simp [edgesPetInf])
             | (right; rw [show a = 10 from Fin.ext ha', show b = 13 from Fin.ext hb']; simp [edgesPetInf]))
    -- Neither (w0,w1) nor (w2,w3) is an edge of G (because M10 is simple)!
    have hno_w01 : ¬ G.Adj w0 w1 := by
      intro hadj
      rcases Nat.lt_or_gt_of_ne (fun h => hw01 (Fin.ext h)) with hlt | hgt
      · have h := hM10_simp (Sum.inl 0) (Sum.inr ⟨(w0, w1), hlt, hw0Q, hw1Q, hadj⟩) (Or.inl ⟨rfl, rfl⟩)
        exact Sum.inl_ne_inr h
      · have h := hM10_simp (Sum.inl 0) (Sum.inr ⟨(w1, w0), hgt, hw1Q, hw0Q, hadj.symm⟩) (Or.inr ⟨rfl, rfl⟩)
        exact Sum.inl_ne_inr h
    have hno_w23 : ¬ G.Adj w2 w3 := by
      intro hadj
      rcases Nat.lt_or_gt_of_ne (fun h => hw23 (Fin.ext h)) with hlt | hgt
      · have h := hM10_simp (Sum.inl 1) (Sum.inr ⟨(w2, w3), hlt, hw2Q, hw3Q, hadj⟩) (Or.inl ⟨rfl, rfl⟩)
        exact Sum.inl_ne_inr h
      · have h := hM10_simp (Sum.inl 1) (Sum.inr ⟨(w3, w2), hgt, hw3Q, hw2Q, hadj.symm⟩) (Or.inr ⟨rfl, rfl⟩)
        exact Sum.inl_ne_inr h
    have hno_k0k1 : ∀ x y : Fin 10, G.Adj (e10 x).1 (e10 y).1 →
        ¬ ((petEdge k0).1.1 = x.1 ∧ (petEdge k0).2.1 = y.1 ∨ (petEdge k0).1.1 = y.1 ∧ (petEdge k0).2.1 = x.1) ∧
        ¬ ((petEdge k1).1.1 = x.1 ∧ (petEdge k1).2.1 = y.1 ∨ (petEdge k1).1.1 = y.1 ∧ (petEdge k1).2.1 = x.1) := by
      intro x y hxy
      constructor
      · intro h
        have hxy01 : (x = x0 ∧ y = x1) ∨ (x = x1 ∧ y = x0) := by
          rcases hk0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact Or.inl ⟨Fin.ext (b1.symm.trans a1), Fin.ext (b2.symm.trans a2)⟩
          · exact Or.inr ⟨Fin.ext (b2.symm.trans a2), Fin.ext (b1.symm.trans a1)⟩
          · exact Or.inr ⟨Fin.ext (b1.symm.trans a1), Fin.ext (b2.symm.trans a2)⟩
          · exact Or.inl ⟨Fin.ext (b2.symm.trans a2), Fin.ext (b1.symm.trans a1)⟩
        rcases hxy01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno_w01 (by simpa [x0, x1] using hxy)
        · exact hno_w01 (by simpa [x0, x1] using hxy.symm)
      · intro h
        have hxy23 : (x = x2 ∧ y = x3) ∨ (x = x3 ∧ y = x2) := by
          rcases hk1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact Or.inl ⟨Fin.ext (b1.symm.trans a1), Fin.ext (b2.symm.trans a2)⟩
          · exact Or.inr ⟨Fin.ext (b2.symm.trans a2), Fin.ext (b1.symm.trans a1)⟩
          · exact Or.inr ⟨Fin.ext (b1.symm.trans a1), Fin.ext (b2.symm.trans a2)⟩
          · exact Or.inl ⟨Fin.ext (b2.symm.trans a2), Fin.ext (b1.symm.trans a1)⟩
        rcases hxy23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno_w23 (by simpa [x2, x3] using hxy)
        · exact hno_w23 (by simpa [x2, x3] using hxy.symm)
    have hdisj01 : petDisj k0 k1 = true := by
      have hne_end : ∀ (p q : Fin 14), (p.1 = x0.1 ∨ p.1 = x1.1) → (q.1 = x2.1 ∨ q.1 = x3.1) → p ≠ q := by
        intro p q hp hq heq
        have hv : p.1 = q.1 := congrArg Fin.val heq
        rcases hp with h1 | h1 <;> rcases hq with h2 | h2
        · exact hx_disj.1 (Fin.ext (h1.symm.trans (hv.trans h2)))
        · exact hx_disj.2.1 (Fin.ext (h1.symm.trans (hv.trans h2)))
        · exact hx_disj.2.2.1 (Fin.ext (h1.symm.trans (hv.trans h2)))
        · exact hx_disj.2.2.2 (Fin.ext (h1.symm.trans (hv.trans h2)))
      have hk0_1 : (petEdge k0).1.1 = x0.1 ∨ (petEdge k0).1.1 = x1.1 := hk0.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hk0_2 : (petEdge k0).2.1 = x0.1 ∨ (petEdge k0).2.1 = x1.1 := hk0.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      have hk1_1 : (petEdge k1).1.1 = x2.1 ∨ (petEdge k1).1.1 = x3.1 := hk1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hk1_2 : (petEdge k1).2.1 = x2.1 ∨ (petEdge k1).2.1 = x3.1 := hk1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      exact petEdge_disj_of_ne k0 k1 (hne_end _ _ hk0_1 hk1_1) (hne_end _ _ hk0_1 hk1_2)
        (hne_end _ _ hk0_2 hk1_1) (hne_end _ _ hk0_2 hk1_2)
    have hdisj10 : petDisj k1 k0 = true := by
      have : ∀ i j : Fin 15, petDisj i j = true → petDisj j i = true := by decide
      exact this k0 k1 hdisj01
    have he10_x0 : (e10 x0).1 = w0 := congrArg Subtype.val (e10.apply_symm_apply ⟨w0, hw0Q⟩)
    have he10_x1 : (e10 x1).1 = w1 := congrArg Subtype.val (e10.apply_symm_apply ⟨w1, hw1Q⟩)
    have he10_x2 : (e10 x2).1 = w2 := congrArg Subtype.val (e10.apply_symm_apply ⟨w2, hw2Q⟩)
    have he10_x3 : (e10 x3).1 = w3 := congrArg Subtype.val (e10.apply_symm_apply ⟨w3, hw3Q⟩)
    rcases Nat.lt_or_gt_of_ne (fun h => hk01_ne (Fin.ext h)) with hlt | hgt
    · -- k0 < k1
      rcases hk0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hk1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact hsolve_inf k0 k1 false q0 q1 q2 q3 hlt hdisj01 rfl hq01 hq02 hq03 hq12 hq13 hq23 ha01 ha12 ha23 ha30
          (by convert hq0w0 using 1; rw [← he10_x0]; congr 2; exact Fin.ext a1)
          (by convert hq1w1 using 1; rw [← he10_x1]; congr 2; exact Fin.ext a2)
          (by convert hq2w2 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x2]; congr 2; exact Fin.ext b1)
          (by convert hq3w3 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x3]; congr 2; exact Fin.ext b2)
          hno_k0k1
      · exact hsolve_inf k0 k1 true q0 q1 q2 q3 hlt hdisj01 rfl hq01 hq02 hq03 hq12 hq13 hq23 ha01 ha12 ha23 ha30
          (by convert hq0w0 using 1; rw [← he10_x0]; congr 2; exact Fin.ext a1)
          (by convert hq1w1 using 1; rw [← he10_x1]; congr 2; exact Fin.ext a2)
          (by convert hq2w2 using 1; simp only [↓reduceIte]; rw [← he10_x2]; congr 2; exact Fin.ext b2)
          (by convert hq3w3 using 1; simp only [↓reduceIte]; rw [← he10_x3]; congr 2; exact Fin.ext b1)
          hno_k0k1
      · exact hsolve_inf k0 k1 true q1 q0 q3 q2 hlt hdisj01 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq01.symm hq13 hq12 hq03 hq02 hq23.symm ha01.symm ha30.symm ha23.symm ha12.symm
          (by convert hq1w1 using 1; rw [← he10_x1]; congr 2; exact Fin.ext a1)
          (by convert hq0w0 using 1; rw [← he10_x0]; congr 2; exact Fin.ext a2)
          (by convert hq3w3 using 1; simp only [↓reduceIte]; rw [← he10_x3]; congr 2; exact Fin.ext b2)
          (by convert hq2w2 using 1; simp only [↓reduceIte]; rw [← he10_x2]; congr 2; exact Fin.ext b1)
          hno_k0k1
      · exact hsolve_inf k0 k1 false q1 q0 q3 q2 hlt hdisj01 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq01.symm hq13 hq12 hq03 hq02 hq23.symm ha01.symm ha30.symm ha23.symm ha12.symm
          (by convert hq1w1 using 1; rw [← he10_x1]; congr 2; exact Fin.ext a1)
          (by convert hq0w0 using 1; rw [← he10_x0]; congr 2; exact Fin.ext a2)
          (by convert hq3w3 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x3]; congr 2; exact Fin.ext b1)
          (by convert hq2w2 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x2]; congr 2; exact Fin.ext b2)
          hno_k0k1
    · -- k1 < k0: swap (q0,q1) with (q2,q3)!
      have hno_k1k0 : ∀ x y : Fin 10, G.Adj (e10 x).1 (e10 y).1 →
          ¬ ((petEdge k1).1.1 = x.1 ∧ (petEdge k1).2.1 = y.1 ∨ (petEdge k1).1.1 = y.1 ∧ (petEdge k1).2.1 = x.1) ∧
          ¬ ((petEdge k0).1.1 = x.1 ∧ (petEdge k0).2.1 = y.1 ∨ (petEdge k0).1.1 = y.1 ∧ (petEdge k0).2.1 = x.1) :=
        fun x y hxy => ⟨(hno_k0k1 x y hxy).2, (hno_k0k1 x y hxy).1⟩
      rcases hk1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases hk0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hsolve_inf k1 k0 false q2 q3 q0 q1 hgt hdisj10 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq23 hq02.symm hq12.symm hq03.symm hq13.symm hq01 ha23 ha30 ha01 ha12
          (by convert hq2w2 using 1; rw [← he10_x2]; congr 2; exact Fin.ext b1)
          (by convert hq3w3 using 1; rw [← he10_x3]; congr 2; exact Fin.ext b2)
          (by convert hq0w0 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x0]; congr 2; exact Fin.ext a1)
          (by convert hq1w1 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x1]; congr 2; exact Fin.ext a2)
          hno_k1k0
      · exact hsolve_inf k1 k0 true q2 q3 q0 q1 hgt hdisj10 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq23 hq02.symm hq12.symm hq03.symm hq13.symm hq01 ha23 ha30 ha01 ha12
          (by convert hq2w2 using 1; rw [← he10_x2]; congr 2; exact Fin.ext b1)
          (by convert hq3w3 using 1; rw [← he10_x3]; congr 2; exact Fin.ext b2)
          (by convert hq0w0 using 1; simp only [↓reduceIte]; rw [← he10_x0]; congr 2; exact Fin.ext a2)
          (by convert hq1w1 using 1; simp only [↓reduceIte]; rw [← he10_x1]; congr 2; exact Fin.ext a1)
          hno_k1k0
      · exact hsolve_inf k1 k0 true q3 q2 q1 q0 hgt hdisj10 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq23.symm hq13.symm hq03.symm hq12.symm hq02.symm hq01.symm ha23.symm ha12.symm ha01.symm ha30.symm
          (by convert hq3w3 using 1; rw [← he10_x3]; congr 2; exact Fin.ext b1)
          (by convert hq2w2 using 1; rw [← he10_x2]; congr 2; exact Fin.ext b2)
          (by convert hq1w1 using 1; simp only [↓reduceIte]; rw [← he10_x1]; congr 2; exact Fin.ext a2)
          (by convert hq0w0 using 1; simp only [↓reduceIte]; rw [← he10_x0]; congr 2; exact Fin.ext a1)
          hno_k1k0
      · exact hsolve_inf k1 k0 false q3 q2 q1 q0 hgt hdisj10 (by ext x; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) hq23.symm hq13.symm hq03.symm hq12.symm hq02.symm hq01.symm ha23.symm ha12.symm ha01.symm ha30.symm
          (by convert hq3w3 using 1; rw [← he10_x3]; congr 2; exact Fin.ext b1)
          (by convert hq2w2 using 1; rw [← he10_x2]; congr 2; exact Fin.ext b2)
          (by convert hq1w1 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x1]; congr 2; exact Fin.ext a1)
          (by convert hq0w0 using 1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← he10_x0]; congr 2; exact Fin.ext a2)
          hno_k1k0
/- ### Part 4c: Case 2 — Girth 5 on Fin 14, and Main Theorem -/

private lemma find_pairs4 :
    ∀ x y : Fin 14, x ∈ ([6, 7, 8, 9] : List (Fin 14)) → y ∈ ([6, 7, 8, 9] : List (Fin 14)) →
      x ≠ y → ∃ p : Fin 6, pairs4 p = (x, y) ∨ pairs4 p = (y, x) := by
  decide

private lemma find_pairs5 :
    ∀ x y : Fin 14, x ∈ ([5, 6, 7, 8, 9] : List (Fin 14)) → y ∈ ([5, 6, 7, 8, 9] : List (Fin 14)) →
      x ≠ y → ∃ p : Fin 10, pairs5 p = (x, y) ∨ pairs5 p = (y, x) := by
  decide

private lemma hmem5_fin14 : ∀ i : Fin 5, (⟨5 + i.1, by omega⟩ : Fin 14) ∈ ([5, 6, 7, 8, 9] : List (Fin 14)) := by
  decide

private lemma fin5_mode_cnt : ∀ (mode : Bool) (i : Fin 5),
    (if (if !mode then i = 0 ∨ i = 2 else i = 0 ∨ i = 4) then 1 else 0) +
    (if (if !mode then i - 2 = 0 ∨ i - 2 = 2 else i - 2 = 0 ∨ i - 2 = 4) then 1 else 0) +
    (if !mode then (match i.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | _ => 1)
     else (match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 1)) = 2 := by
  decide

private lemma int_sub_4ite (a b c d : Prop)
    [da1 : Decidable a] [da2 : Decidable a]
    [db1 : Decidable b] [db2 : Decidable b]
    [dc1 : Decidable c] [dc2 : Decidable c]
    [dd1 : Decidable d] [dd2 : Decidable d] :
    Int.ofNat (((@ite _ a da1 1 0) + (@ite _ b db1 1 0) + (@ite _ c dc1 1 0)) + (@ite _ d dd1 1 0)) -
      (@ite _ a da2 (1 : Int) 0) - (@ite _ b db2 (1 : Int) 0) - (@ite _ c dc2 (1 : Int) 0) =
    @ite _ d dd2 (1 : Int) 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp only [if_pos, if_neg, ha, hb, hc, hd] <;> rfl

private def pairNe (p q : Fin 14 × Fin 14) : Bool :=
  !((p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1))

private def noDupPairs : List (Fin 14 × Fin 14) → Bool
  | [] => true
  | p :: rest => rest.all (pairNe p) && noDupPairs rest

private lemma nodup_sym2_of_noDupPairs :
    ∀ es : List (Fin 14 × Fin 14), noDupPairs es = true → (es.map fun q => s(q.1, q.2)).Nodup
  | [], _ => List.nodup_nil
  | p :: rest, h => by
    simp only [noDupPairs, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_sym2_of_noDupPairs rest h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨q, hq, hseq⟩
    have hne := h.1 q hq
    simp only [pairNe, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hne
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hne.1 with h' | h' <;> [exact h' h1.symm; exact h' h2.symm]
    · rcases hne.2 with h' | h' <;> [exact h' h2.symm; exact h' h1.symm]

private lemma edgesC0_len : ∀ (a : Fin 3) (p : Fin 6), (edgesC0 a p).length = 21 := by decide
private lemma edgesC0_nodup_b : ∀ (a : Fin 3) (p : Fin 6), noDupPairs (edgesC0 a p) = true := by decide
private lemma edgesC0_nodup (a : Fin 3) (p : Fin 6) : ((edgesC0 a p).map fun q => s(q.1, q.2)).Nodup :=
  nodup_sym2_of_noDupPairs _ (edgesC0_nodup_b a p)
private lemma edgesC1_len : ∀ (a b c d : Fin 3), (edgesC1 a b c d).length = 21 := by decide
private lemma edgesC1_nodup_b : ∀ (a b c d : Fin 3), noDupPairs (edgesC1 a b c d) = true := by decide
private lemma edgesC1_nodup (a b c d : Fin 3) : ((edgesC1 a b c d).map fun q => s(q.1, q.2)).Nodup :=
  nodup_sym2_of_noDupPairs _ (edgesC1_nodup_b a b c d)
set_option maxHeartbeats 800000 in
private lemma edgesC2_len : ∀ (a : Fin 5) (b c : Fin 10), validC2 a b c = true → (edgesC2 a b c).length = 21 := by decide
set_option maxHeartbeats 800000 in
private lemma edgesC2_nodup_b : ∀ (a : Fin 5) (b c : Fin 10), validC2 a b c = true → noDupPairs (edgesC2 a b c) = true := by decide
private lemma edgesC2_nodup (a : Fin 5) (b c : Fin 10) (h : validC2 a b c = true) : ((edgesC2 a b c).map fun q => s(q.1, q.2)).Nodup :=
  nodup_sym2_of_noDupPairs _ (edgesC2_nodup_b a b c h)
set_option maxHeartbeats 800000 in
private lemma edgesC3_len : ∀ (m : Bool) (a b : Fin 5) (c : Fin 10), validC3 m a b c = true → (edgesC3 m a b c).length = 21 := by decide
set_option maxHeartbeats 800000 in
private lemma edgesC3_nodup_b : ∀ (m : Bool) (a b : Fin 5) (c : Fin 10), validC3 m a b c = true → noDupPairs (edgesC3 m a b c) = true := by decide
private lemma edgesC3_nodup (m : Bool) (a b : Fin 5) (c : Fin 10) (h : validC3 m a b c = true) : ((edgesC3 m a b c).map fun q => s(q.1, q.2)).Nodup :=
  nodup_sym2_of_noDupPairs _ (edgesC3_nodup_b m a b c h)

private lemma fin5_mem_59 : ∀ dd : Fin 5, (⟨5 + dd.1, by omega⟩ : Fin 14) ∈ ({5, 6, 7, 8, 9} : Finset (Fin 14)) := by decide

set_option maxHeartbeats 1200000 in
private lemma case_girth5 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (hno4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (c0 : Fin 5 → Fin 14) (hc0_inj : Function.Injective c0) (hc0_adj : ∀ i : Fin 5, G.Adj (c0 i) (c0 (i + 1))) :
    ColorableG G := by
  classical
  have hno3 : ∀ a b c : Fin 14, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c hab hbc hca
    have hclq : G.IsNClique 3 ({a, b, c} : Finset (Fin 14)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hca.symm
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hca
        · exact hbc.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]),
            Finset.card_insert_of_notMem (by simp [G.ne_of_adj hbc]), Finset.card_singleton]
    exact htri _ hclq
  have hdeg_f : ∀ v : Fin 14, (Finset.univ.filter (G.Adj v)).card = 3 := fun v => by
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg v
  -- Helper: given ANY 5-cycle c : Fin 5 → Fin 14, get its 5 distinct external neighbors w : Fin 5 → Fin 14
  -- and any ordering r : Fin 4 → Fin 14 of the remaining 4 vertices, build e : Fin 14 ≃ Fin 14!
  have hcw_of_c5 : ∀ (c : Fin 5 → Fin 14), Function.Injective c → (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) →
      ∃ w : Fin 5 → Fin 14, Function.Injective w ∧ (∀ i j, w i ≠ c j) ∧
        (∀ i, G.Adj (c i) (w i)) ∧
        (∀ i, Finset.univ.filter (G.Adj (c i)) = {c (i + 1), c (i - 1), w i}) ∧
        (∀ i, ¬ G.Adj (w i) (w (i + 1))) := by
    intro c hci hca
    have hex : ∀ i : Fin 5, ∃ w : Fin 14, G.Adj (c i) w ∧ w ≠ c (i + 1) ∧ w ≠ c (i - 1) := by
      intro i
      have hsub : ({c (i + 1), c (i - 1)} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj (c i)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp [hca i]
        · have h1 := hca (i - 1); simp at h1; simp [h1.symm]
      have hne : c (i + 1) ≠ c (i - 1) := fun h => fin5_add1_ne_sub1 i (hci h)
      have hrem : ((Finset.univ.filter (G.Adj (c i))) \ {c (i + 1), c (i - 1)}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hdeg_f (c i), Finset.card_pair hne]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
      have hwm := Finset.mem_sdiff.mp (hw_eq ▸ by simp : w ∈ (Finset.univ.filter (G.Adj (c i))) \ {c (i + 1), c (i - 1)})
      exact ⟨w, (Finset.mem_filter.mp hwm.1).2, fun h => hwm.2 (by simp [h]), fun h => hwm.2 (by simp [h])⟩
    choose w hwa hwne1 hwne4 using hex
    have hdisj : ∀ i j : Fin 5, w i ≠ c j := by
      intro i j heq
      have hadj : G.Adj (c i) (c j) := heq ▸ hwa i
      have hdiff : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 :=
        ⟨fun h => G.ne_of_adj hadj (by rw [h]), fun h => hwne1 i (heq.trans (by rw [h])), fun h => hwne4 i (heq.trans (by rw [h]))⟩
      have hcases : j = i + 2 ∨ j = i - 2 := fin5_cases_2 i j hdiff
      rcases hcases with rfl | rfl
      · exact hno3 (c i) (c (i + 1)) (c (i + 2)) (hca i) (by rw [← fin5_add1_add1 i]; exact hca (i + 1)) hadj.symm
      · have h1 := hca (i - 2); have h2 := hca (i - 1)
        rw [fin5_sub2_add1 i] at h1; rw [fin5_sub1_add1 i] at h2
        exact hno3 (c (i - 2)) (c (i - 1)) (c i) h1 h2 hadj
    have hwinj : Function.Injective w := by
      intro i j heq; by_contra hne
      have hcases : j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := fin5_cases_4 i j (Ne.symm hne)
      rcases hcases with rfl | rfl | rfl | rfl
      · exact hno3 (c i) (c (i + 1)) (w i) (hca i) (heq ▸ hwa (i + 1)) (hwa i).symm
      · have h1 := hca (i - 1); simp at h1
        exact hno3 (c (i - 1)) (c i) (w i) h1 (hwa i) (heq ▸ hwa (i - 1)).symm
      · exact hno4 (c i) (c (i + 1)) (c (i + 2)) (w i)
          (fun h => fin5_ne_add2 i (hci h)) (hdisj i (i + 1)).symm
          (hca i) (by rw [← fin5_add1_add1 i]; exact hca (i + 1)) (heq ▸ hwa (i + 2)) (hwa i).symm
      · have h1 := hca (i - 2); have h2 := hca (i - 1)
        rw [fin5_sub2_add1 i] at h1; rw [fin5_sub1_add1 i] at h2
        exact hno4 (c (i - 2)) (c (i - 1)) (c i) (w i)
          (fun h => fin5_ne_sub2 i (hci h).symm) (hdisj i (i - 1)).symm
          h1 h2 (hwa i) (heq ▸ hwa (i - 2)).symm
    have hnbrs : ∀ i : Fin 5, Finset.univ.filter (G.Adj (c i)) = {c (i + 1), c (i - 1), w i} := by
      intro i
      have hsub : ({c (i + 1), c (i - 1), w i} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj (c i)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · simp [hca i]
        · have h1 := hca (i - 1); simp at h1; simp [h1.symm]
        · simp [hwa i]
      have hne : c (i + 1) ≠ c (i - 1) := fun h => fin5_add1_ne_sub1 i (hci h)
      have h3 : ({c (i + 1), c (i - 1), w i} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, (hdisj i (i + 1)).symm]),
            Finset.card_insert_of_notMem (by simp [(hdisj i (i - 1)).symm]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdeg_f (c i), h3])).symm
    have hno_adj_w : ∀ i : Fin 5, ¬ G.Adj (w i) (w (i + 1)) := fun i h =>
      hno4 (c i) (c (i + 1)) (w (i + 1)) (w i) (hdisj (i + 1) i).symm (hdisj i (i + 1)).symm
        (hca i) (hwa (i + 1)) h.symm (hwa i).symm
    exact ⟨w, hwinj, hdisj, hwa, hnbrs, hno_adj_w⟩
  -- Build canonical relabeling on Fin 14 from c0, w0, and the remaining 4 vertices R0!
  obtain ⟨w0, hw0_inj, hcw0_disj, hcw0_adj, hc0_nbrs, hw0_noadj⟩ := hcw_of_c5 c0 hc0_inj hc0_adj
  let CW0 : Finset (Fin 14) := (Finset.univ.image c0) ∪ (Finset.univ.image w0)
  have hCW0_card : CW0.card = 10 := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ hc0_inj, Finset.card_image_of_injective _ hw0_inj]; decide
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨i, rfl⟩; rcases hx2 with ⟨j, h⟩; exact hcw0_disj j i h
  let R0 : Finset (Fin 14) := Finset.univ \ CW0
  have hR0_card : R0.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCW0_card]
  -- Count pentagram edges in W0 (subset of {0..4}, where i represents edge (w0 i, w0 (i+2)))!
  let EW0 : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) (w0 (i + 2))
  -- Double-count edges between W0 and R0:
  -- Sum over w ∈ W0 of deg_{W0}(w) = 2 * EW0.card; deg_{C0}(w) = 1; so |E(W0, R0)| = 10 - 2 * EW0.card!
  -- Sum over r ∈ R0 of deg_{R0}(r) = 2 * |E(R0)|; so |E(W0, R0)| = 12 - 2 * |E(R0)|!
  -- Since R0 has 4 vertices and no 3-cycle or 4-cycle, |E(R0)| <= 3, so EW0.card <= 2 and |E(R0)| = EW0.card + 1!
  let eR0_pairs : Finset (Fin 14 × Fin 14) := Finset.univ.filter fun p => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.1.1 < p.2.1 ∧ G.Adj p.1 p.2
  have hno_C_R : ∀ i : Fin 5, ∀ r ∈ R0, ¬ G.Adj (c0 i) r := by
    intro i r hr h
    have : r ∈ ({c0 (i + 1), c0 (i - 1), w0 i} : Finset (Fin 14)) := hc0_nbrs i ▸ (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    have hrCW : r ∉ CW0 := (Finset.mem_sdiff.mp hr).2
    rcases this with rfl | rfl | rfl <;> exact hrCW (by simp [CW0])
  have hEW_R_eq : eR0_pairs.card = EW0.card + 1 := by
    -- Sum of cross-pairs (w, r) with w ∈ W0, r ∈ R0 counted from W0 and from R0!
    let W0set : Finset (Fin 14) := Finset.univ.image w0
    let Cross : Finset (Fin 14 × Fin 14) := Finset.univ.filter fun p => p.1 ∈ W0set ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2
    have hfromW : Cross.card + 2 * EW0.card = 10 := by
      -- For each i : Fin 5, (W0set.filter (G.Adj (w0 i))).card + (R0.filter (G.Adj (w0 i))).card = 2!
      have hdegW : ∀ i : Fin 5,
          (if G.Adj (w0 i) (w0 (i + 2)) then 1 else 0) + (if G.Adj (w0 i) (w0 (i - 2)) then 1 else 0) +
          (R0.filter (G.Adj (w0 i))).card = 2 := by
        intro i
        have hpart : (Finset.univ.filter (G.Adj (w0 i))) =
            insert (c0 i) ((R0.filter (G.Adj (w0 i))) ∪
              (if G.Adj (w0 i) (w0 (i + 2)) then {w0 (i + 2)} else ∅) ∪
              (if G.Adj (w0 i) (w0 (i - 2)) then {w0 (i - 2)} else ∅)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
          constructor
          · intro hy
            by_cases hyR : y ∈ R0
            · right; left; left; exact ⟨hyR, hy⟩
            · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
              simp only [CW0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hyCW
              rcases hyCW with ⟨j, rfl⟩ | ⟨j, rfl⟩
              · have hji : j = i := by
                  have : w0 i ∈ ({c0 (j + 1), c0 (j - 1), w0 j} : Finset (Fin 14)) := hc0_nbrs j ▸ (by simp [hy.symm])
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with h | h | h
                  · exact absurd h (hcw0_disj i (j + 1))
                  · exact absurd h (hcw0_disj i (j - 1))
                  · exact (hw0_inj h).symm
                left; rw [hji]
              · have hne : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 := by
                  refine ⟨fun h => G.ne_of_adj hy (by rw [h]), fun h => hw0_noadj i (h ▸ hy), fun h => ?_⟩
                  have h1 := hw0_noadj (i - 1); simp at h1; exact h1 (h ▸ hy).symm
                have h23 : j = i + 2 ∨ j = i - 2 := fin5_cases_2 i j hne
                rcases h23 with rfl | rfl
                · right; left; right; simp [hy]
                · right; right; simp [hy]
          · rintro (rfl | ((⟨_, hy⟩ | hy) | hy))
            · exact (hcw0_adj i).symm
            · exact hy
            · split_ifs at hy with h <;> [simp at hy; simp at hy]; exact hy ▸ h
            · split_ifs at hy with h <;> [simp at hy; simp at hy]; exact hy ▸ h
        have h3 := hdeg_f (w0 i)
        rw [hpart] at h3
        have hci_not : c0 i ∉ (R0.filter (G.Adj (w0 i))) ∪
            (if G.Adj (w0 i) (w0 (i + 2)) then {w0 (i + 2)} else ∅) ∪
            (if G.Adj (w0 i) (w0 (i - 2)) then {w0 (i - 2)} else ∅) := by
          simp only [Finset.mem_union, Finset.mem_filter, not_or]
          refine ⟨⟨fun h => (Finset.mem_sdiff.mp h.1).2 (by simp [CW0]), ?_⟩, ?_⟩
          · split_ifs <;> simp [(hcw0_disj (i + 2) i).symm]
          · split_ifs <;> simp [(hcw0_disj (i - 2) i).symm]
        rw [Finset.card_insert_of_notMem hci_not] at h3
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at h3
        · have hc1 : (if G.Adj (w0 i) (w0 (i + 2)) then ({w0 (i + 2)} : Finset (Fin 14)) else ∅).card =
              if G.Adj (w0 i) (w0 (i + 2)) then 1 else 0 := by split_ifs <;> simp
          have hc2 : (if G.Adj (w0 i) (w0 (i - 2)) then ({w0 (i - 2)} : Finset (Fin 14)) else ∅).card =
              if G.Adj (w0 i) (w0 (i - 2)) then 1 else 0 := by split_ifs <;> simp
          rw [hc1, hc2] at h3; omega
        · rw [Finset.disjoint_left]; intro y hy1 hy2
          have hyR := (Finset.mem_filter.mp hy1).1
          split_ifs at hy2 <;> simp at hy2
          exact (Finset.mem_sdiff.mp hyR).2 (by rw [hy2]; simp [CW0])
        · rw [Finset.disjoint_left]; intro y hy1 hy2
          split_ifs at hy2 <;> simp at hy2
          rw [hy2] at hy1
          rcases Finset.mem_union.mp hy1 with h1 | h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (by simp [CW0])
          · split_ifs at h2 <;> simp at h2
            exact fin5_add2_ne_sub2 i (hw0_inj h2).symm
      have hsumW : ∑ i : Fin 5, ((if G.Adj (w0 i) (w0 (i + 2)) then 1 else 0) + (if G.Adj (w0 i) (w0 (i - 2)) then 1 else 0) +
          (R0.filter (G.Adj (w0 i))).card) = 10 := by
        simp [hdegW]
      simp only [Finset.sum_add_distrib] at hsumW
      have hEW1 : ∑ i : Fin 5, (if G.Adj (w0 i) (w0 (i + 2)) then 1 else 0) = EW0.card := by
        simp [EW0]
      have hEW2 : ∑ i : Fin 5, (if G.Adj (w0 i) (w0 (i - 2)) then 1 else 0) = EW0.card := by
        rw [← hEW1]
        refine Fintype.sum_equiv (Equiv.subRight (2 : Fin 5)) _ _ fun i => ?_
        have h1 : i - 2 + 2 = i := fin5_sub2_add2 i
        show (if G.Adj (w0 i) (w0 (i - 2)) then 1 else 0) = (if G.Adj (w0 (i - 2)) (w0 (i - 2 + 2)) then 1 else 0)
        rw [h1]
        by_cases h : G.Adj (w0 (i - 2)) (w0 i)
        · simp [h, h.symm]
        · have h' : ¬ G.Adj (w0 i) (w0 (i - 2)) := fun hh => h hh.symm
          simp [h, h']
      have hCrossW : ∑ i : Fin 5, (R0.filter (G.Adj (w0 i))).card = Cross.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := W0set)]
        · rw [Finset.sum_image (fun a _ b _ h => hw0_inj h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_eq_sum_ones]
          refine Finset.card_bij (fun r _ => (w0 i, r)) ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_filter] at hr ⊢
            refine ⟨?_, trivial⟩
            dsimp only [Cross]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hr.1, hr.2⟩
          · intro r1 _ r2 _ h; exact congrArg Prod.snd h
          · intro p hp; simp only [Finset.mem_filter, Cross] at hp
            exact ⟨p.2, by simp [hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2], Prod.ext hp.2.symm rfl⟩
        · intro p hp; simp only [Cross, Finset.mem_filter] at hp; exact hp.2.1
      omega
    have hfromR : Cross.card + 2 * eR0_pairs.card = 12 := by
      have hdegR : ∀ r ∈ R0, (W0set.filter (G.Adj r)).card + (R0.filter (G.Adj r)).card = 3 := by
        intro r hr
        rw [← Finset.card_union_of_disjoint]
        · have heq : (W0set.filter (G.Adj r)) ∪ (R0.filter (G.Adj r)) = Finset.univ.filter (G.Adj r) := by
            ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro hy
              by_cases hyR : y ∈ R0
              · exact Or.inr ⟨hyR, hy⟩
              · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                rcases Finset.mem_union.mp hyCW with hyC | hyW
                · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i r hr hy.symm
                · exact Or.inl ⟨hyW, hy⟩
          rw [heq]; exact hdeg_f r
        · rw [Finset.disjoint_left]; intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2 (Finset.mem_union_right _ (Finset.mem_filter.mp hy1).1)
      have hsumR : ∑ r ∈ R0, ((W0set.filter (G.Adj r)).card + (R0.filter (G.Adj r)).card) = 12 := by
        rw [Finset.sum_congr rfl hdegR, Finset.sum_const, hR0_card]; decide
      rw [Finset.sum_add_distrib] at hsumR
      have hCrossR : ∑ r ∈ R0, (W0set.filter (G.Adj r)).card = Cross.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := R0)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [← Finset.card_eq_sum_ones]
          refine Finset.card_bij (fun w _ => (w, r)) ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter] at hw ⊢
            refine ⟨?_, trivial⟩
            dsimp only [Cross]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1, hr, hw.2.symm⟩
          · intro w1 _ w2 _ h; exact congrArg Prod.fst h
          · intro p hp; simp only [Finset.mem_filter, Cross] at hp
            exact ⟨p.1, by simp [hp.1.2.1, (hp.2 ▸ hp.1.2.2.2).symm], Prod.ext rfl hp.2.symm⟩
        · intro p hp; simp only [Cross, Finset.mem_filter] at hp; exact hp.2.2.1
      have hIntR : ∑ r ∈ R0, (R0.filter (G.Adj r)).card = 2 * eR0_pairs.card := by
        have h1 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card =
            (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := R0)]
          · refine Finset.sum_congr rfl fun r hr => ?_
            rw [← Finset.card_eq_sum_ones]
            refine Finset.card_bij (fun y _ => (r, y)) ?_ ?_ ?_
            · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact ⟨⟨hr, hy.1, hy.2⟩, trivial⟩
            · intro y1 _ y2 _ h; exact congrArg Prod.snd h
            · intro p hp; simp only [Finset.mem_filter] at hp
              exact ⟨p.2, by simp [hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2], Prod.ext hp.2.symm rfl⟩
          · intro p hp; simp only [Finset.mem_filter] at hp; exact hp.2.1
        rw [h1]
        have hpart : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2) =
            eR0_pairs ∪ (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2) := by
          ext ⟨a, b⟩; simp only [eR0_pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ha, hb, hab⟩
            rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with h | h
            · exact Or.inl ⟨ha, hb, h, hab⟩
            · exact Or.inr ⟨ha, hb, h, hab⟩
          · rintro (⟨ha, hb, _, hab⟩ | ⟨ha, hb, _, hab⟩) <;> exact ⟨ha, hb, hab⟩
        rw [hpart, Finset.card_union_of_disjoint]
        · have hsym_card : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2).card = eR0_pairs.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp; simp only [eR0_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.symm⟩
            · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro p hp; simp only [eR0_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.symm⟩, rfl⟩
          rw [hsym_card]; omega
        · rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [eR0_pairs, Finset.mem_filter] at hp1 hp2; omega
      omega
    omega
  -- Also eR0_pairs.card <= 3 (because R0 has 4 vertices and no 3-cycle or 4-cycle!)
  have heR0_le3 : eR0_pairs.card ≤ 3 := by
    by_contra hge4; push Not at hge4
    have hsum8 : 2 * R0.card ≤ ∑ v ∈ R0, (R0.filter (G.Adj v)).card := by
      -- sum = 2 * eR0_pairs.card >= 8 = 2 * 4!
      have hIntR : ∑ r ∈ R0, (R0.filter (G.Adj r)).card = 2 * eR0_pairs.card := by
        have h1 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card =
            (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := R0)]
          · refine Finset.sum_congr rfl fun r hr => ?_
            rw [← Finset.card_eq_sum_ones]
            refine Finset.card_bij (fun y _ => (r, y)) ?_ ?_ ?_
            · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact ⟨⟨hr, hy.1, hy.2⟩, trivial⟩
            · intro y1 _ y2 _ h; exact congrArg Prod.snd h
            · intro p hp; simp only [Finset.mem_filter] at hp
              exact ⟨p.2, by simp [hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2], Prod.ext hp.2.symm rfl⟩
          · intro p hp; simp only [Finset.mem_filter] at hp; exact hp.2.1
        rw [h1]
        have hpart : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2) =
            eR0_pairs ∪ (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2) := by
          ext ⟨a, b⟩; simp only [eR0_pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ha, hb, hab⟩
            rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with h | h
            · exact Or.inl ⟨ha, hb, h, hab⟩
            · exact Or.inr ⟨ha, hb, h, hab⟩
          · rintro (⟨ha, hb, _, hab⟩ | ⟨ha, hb, _, hab⟩) <;> exact ⟨ha, hb, hab⟩
        rw [hpart, Finset.card_union_of_disjoint]
        · have hsym_card : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2).card = eR0_pairs.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp; simp only [eR0_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.symm⟩
            · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro p hp; simp only [eR0_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.symm⟩, rfl⟩
          rw [hsym_card]; omega
        · rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [eR0_pairs, Finset.mem_filter] at hp1 hp2; omega
      omega
    obtain ⟨a, p, hp, hsub⟩ := exists_cycle_of_deg_sum G R0 (Finset.card_pos.mp (by omega)) hsum8
    -- p is a cycle in R0 (card 4), so p.length ∈ {3, 4}, contradicting hno3 / hno4!
    have hlen_le4 : p.length ≤ 4 := by
      have hnd := hp.support_nodup
      have hsub_t : p.support.tail.toFinset ⊆ R0 := by
        intro x hx; rw [List.mem_toFinset] at hx
        exact hsub (by rw [SimpleGraph.Walk.mem_verts_toSubgraph]; exact List.mem_of_mem_tail hx)
      have hcard_le := Finset.card_le_card hsub_t
      rw [List.toFinset_card_of_nodup hnd] at hcard_le
      have htlen : p.support.tail.length = p.length := by rw [List.length_tail, p.length_support]; omega
      omega
    have hlen_ge3 := hp.three_le_length
    have h34 : p.length = 3 ∨ p.length = 4 := by omega
    have hget_adj : ∀ k, k < p.length → G.Adj (p.getVert k) (p.getVert (k + 1)) := fun k hk => p.adj_getVert_succ hk
    have hget_inj : ∀ i j, i < p.length → j < p.length → p.getVert i = p.getVert j → i = j := by
      intro i j hi hj heq
      -- Same proof as cycle_getVert_inj using p.support.tail.Nodup!
      have hnd := hp.support_nodup
      have htlen : p.support.tail.length = p.length := by rw [List.length_tail, p.length_support]; omega
      have hgt : ∀ t (ht : 0 < t) (hlt : t ≤ p.length), p.support.tail[t - 1]'(by omega) = p.getVert t := by
        intro t ht hlt
        rw [List.getElem_tail]
        convert (SimpleGraph.Walk.getVert_eq_support_getElem p hlt).symm using 2
        omega
      have hp0 : p.getVert p.length = p.getVert 0 := by rw [p.getVert_length, p.getVert_zero]
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · subst hi0; rw [← hp0] at heq
        have h1 := hgt p.length (by omega) le_rfl
        have h2 := hgt j (by omega) (by omega)
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
        omega
      · subst hj0; rw [← hp0] at heq
        have h1 := hgt i (by omega) (by omega)
        have h2 := hgt p.length (by omega) le_rfl
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
        omega
      · have h1 := hgt i (by omega) (by omega)
        have h2 := hgt j (by omega) (by omega)
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
        omega
    rcases h34 with h3 | h4
    · have h01 := hget_adj 0 (by omega)
      have h12 := hget_adj 1 (by omega)
      have h20 : G.Adj (p.getVert 2) (p.getVert 0) := by
        have h23 := hget_adj 2 (by omega)
        have h2p : p.getVert (2 + 1) = p.getVert 0 := by
          rw [show (2 : Nat) + 1 = p.length by omega, p.getVert_length, p.getVert_zero]
        rwa [h2p] at h23
      exact hno3 _ _ _ h01 h12 h20
    · have h01 := hget_adj 0 (by omega)
      have h12 := hget_adj 1 (by omega)
      have h23 := hget_adj 2 (by omega)
      have h30 : G.Adj (p.getVert 3) (p.getVert 0) := by
        have h34' := hget_adj 3 (by omega)
        have h3p : p.getVert (3 + 1) = p.getVert 0 := by
          rw [show (3 : Nat) + 1 = p.length by omega, p.getVert_length, p.getVert_zero]
        rwa [h3p] at h34'
      exact hno4 _ _ _ _ (fun h => by have := hget_inj 0 2 (by omega) (by omega) h; omega)
        (fun h => by have := hget_inj 1 3 (by omega) (by omega) h; omega) h01 h12 h23 h30
  -- Helper: build e : Fin 14 ≃ Fin 14 from (c : Fin 5 → Fin 14), its w, and a 4-tuple (r0, r1, r2, r3) of R0!
  have mkEquiv14 : ∀ (rot : Fin 5) (rev : Bool) (r0 r1 r2 r3 : Fin 14),
      ({r0, r1, r2, r3} : Finset (Fin 14)) = R0 →
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      ∃ e : Fin 14 ≃ Fin 14,
        (∀ i : Fin 5, e ⟨i.1, by omega⟩ = c0 (if rev then rot - i else rot + i)) ∧
        (∀ i : Fin 5, e ⟨5 + i.1, by omega⟩ = w0 (if rev then rot - i else rot + i)) ∧
        e 10 = r0 ∧ e 11 = r1 ∧ e 12 = r2 ∧ e 13 = r3 := by
    intro rot rev r0 r1 r2 r3 hReq hr01 hr02 hr03 hr12 hr13 hr23
    let idx5 (i : Fin 5) : Fin 5 := if rev then rot - i else rot + i
    have hidx5_inj : Function.Injective idx5 := by
      intro a b h; dsimp [idx5] at h; cases rev <;> simp at h <;> exact h
    let eFun : Fin 14 → Fin 14 := fun x =>
      if h : x.1 < 5 then c0 (idx5 ⟨x.1, h⟩)
      else if h2 : x.1 < 10 then w0 (idx5 ⟨x.1 - 5, by omega⟩)
      else if x.1 = 10 then r0
      else if x.1 = 11 then r1
      else if x.1 = 12 then r2
      else r3
    have hrR : r0 ∈ R0 ∧ r1 ∈ R0 ∧ r2 ∈ R0 ∧ r3 ∈ R0 := by rw [← hReq]; simp
    have heInj : Function.Injective eFun := by
      intro x y hxy
      dsimp only [eFun] at hxy
      by_cases hx5 : x.1 < 5 <;> by_cases hy5 : y.1 < 5
      · rw [dif_pos hx5, dif_pos hy5] at hxy
        exact Fin.ext (by simpa using congrArg Fin.val (hidx5_inj (hc0_inj hxy)))
      · exfalso; rw [dif_pos hx5, dif_neg hy5] at hxy
        by_cases hy10 : y.1 < 10
        · rw [dif_pos hy10] at hxy; exact hcw0_disj _ _ hxy.symm
        · rw [dif_neg hy10] at hxy
          have hmem : (if y.1 = 10 then r0 else if y.1 = 11 then r1 else if y.1 = 12 then r2 else r3) ∈ R0 := by
            split_ifs <;> [exact hrR.1; exact hrR.2.1; exact hrR.2.2.1; exact hrR.2.2.2]
          rw [← hxy] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (by simp [CW0])
      · exfalso; rw [dif_neg hx5, dif_pos hy5] at hxy
        by_cases hx10 : x.1 < 10
        · rw [dif_pos hx10] at hxy; exact hcw0_disj _ _ hxy
        · rw [dif_neg hx10] at hxy
          have hmem : (if x.1 = 10 then r0 else if x.1 = 11 then r1 else if x.1 = 12 then r2 else r3) ∈ R0 := by
            split_ifs <;> [exact hrR.1; exact hrR.2.1; exact hrR.2.2.1; exact hrR.2.2.2]
          rw [hxy] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (by simp [CW0])
      · by_cases hx10 : x.1 < 10 <;> by_cases hy10 : y.1 < 10
        · rw [dif_neg hx5, dif_neg hy5, dif_pos hx10, dif_pos hy10] at hxy
          have hval : x.1 - 5 = y.1 - 5 := congrArg Fin.val (hidx5_inj (hw0_inj hxy))
          exact Fin.ext (by omega)
        · exfalso; rw [dif_neg hx5, dif_neg hy5, dif_pos hx10, dif_neg hy10] at hxy
          have hmem : (if y.1 = 10 then r0 else if y.1 = 11 then r1 else if y.1 = 12 then r2 else r3) ∈ R0 := by
            split_ifs <;> [exact hrR.1; exact hrR.2.1; exact hrR.2.2.1; exact hrR.2.2.2]
          rw [← hxy] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (by simp [CW0])
        · exfalso; rw [dif_neg hx5, dif_neg hy5, dif_neg hx10, dif_pos hy10] at hxy
          have hmem : (if x.1 = 10 then r0 else if x.1 = 11 then r1 else if x.1 = 12 then r2 else r3) ∈ R0 := by
            split_ifs <;> [exact hrR.1; exact hrR.2.1; exact hrR.2.2.1; exact hrR.2.2.2]
          rw [hxy] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (by simp [CW0])
        · rw [dif_neg hx5, dif_neg hy5, dif_neg hx10, dif_neg hy10] at hxy
          have hx' : x.1 = 10 ∨ x.1 = 11 ∨ x.1 = 12 ∨ x.1 = 13 := by omega
          have hy' : y.1 = 10 ∨ y.1 = 11 ∨ y.1 = 12 ∨ y.1 = 13 := by omega
          rcases hx' with hx' | hx' | hx' | hx' <;> rcases hy' with hy' | hy' | hy' | hy'
          all_goals simp [hx', hy'] at hxy
          all_goals first | exact Fin.ext (by omega) | exact absurd hxy hr01 | exact absurd hxy.symm hr01 |
            exact absurd hxy hr02 | exact absurd hxy.symm hr02 | exact absurd hxy hr03 | exact absurd hxy.symm hr03 |
            exact absurd hxy hr12 | exact absurd hxy.symm hr12 | exact absurd hxy hr13 | exact absurd hxy.symm hr13 |
            exact absurd hxy hr23 | exact absurd hxy.symm hr23
    let e : Fin 14 ≃ Fin 14 := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heInj)
    refine ⟨e, fun i => ?_, fun i => ?_, rfl, rfl, rfl, rfl⟩
    · change eFun ⟨i.1, _⟩ = _; simp [eFun, i.2, idx5]
    · change eFun ⟨5 + i.1, _⟩ = _; simp [eFun, show ¬(5 + i.1 < 5) by omega, show 5 + i.1 < 10 by omega, idx5]
  -- Helper: once we have H = G.comap e with known edges matching es (length 21), conclude ColorableG G!
  have hfinish_list : ∀ (e : Fin 14 ≃ Fin 14) (es : List (Fin 14 × Fin 14)) (cert : Nat),
      es.length = 21 →
      (∀ u v : Fin 14, G.Adj (e u) (e v) ↔ isAdjList es u v = true) →
      (isGirth5CubicList es = true → checkColList es cert = true) →
      ColorableG G := by
    intro e es cert hlen hiff hdec
    let H : SimpleGraph (Fin 14) := G.comap e
    apply colorable_of_equiv (H := H) e (fun _ _ => Iff.rfl)
    have hHdeg : ∀ v, H.degree v = 3 := by
      intro v
      have hbij : (Finset.univ.filter (H.Adj v)).card = (Finset.univ.filter (G.Adj (e v))).card := by
        refine Finset.card_bij (fun x _ => e x) (fun x hx => by simp_all [H]) (fun _ _ _ _ h => e.injective h)
          (fun y hy => ⟨e.symm y, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            change G.Adj (e v) (e (e.symm y)); rwa [e.apply_symm_apply], by simp⟩)
      have := hdeg_f (e v)
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hbij.trans this
    have hHtri : H.CliqueFree 3 := by
      intro t ht
      have hclq : G.IsNClique 3 (t.image e) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_image, Set.mem_image] at ha hb
          rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
          exact ht.1 hx hy (fun h => hab (by rw [h]))
        · rw [Finset.card_image_of_injective _ e.injective]; exact ht.2
      exact htri _ hclq
    have hHno4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a :=
      fun a b c d hac hbd h1 h2 h3 h4 => hno4 _ _ _ _ (fun h => hac (e.injective h)) (fun h => hbd (e.injective h)) h1 h2 h3 h4
    have hg5 := isGirth5CubicList_of_graph H hHdeg hHtri hHno4 es hlen hiff
    exact colorable_of_isAdjList_iff H es cert hiff (hdec hg5)
  -- Helper: prove H.Adj u v ↔ isAdjList es u v = true by proving only the forward direction (if es has 21 valid edges and H is cubic!)
  -- EVEN BETTER: if ∀ (a, b) ∈ es, H.Adj a b, AND es has 21 distinct undirected edges, then since H has 21 undirected edges, THEY ARE EQUAL!
  have hiff_of_21 : ∀ (e : Fin 14 ≃ Fin 14) (es : List (Fin 14 × Fin 14)),
      (∀ p ∈ es, G.Adj (e p.1) (e p.2)) →
      (es.map fun p => s(p.1, p.2)).Nodup →
      es.length = 21 →
      ∀ u v : Fin 14, G.Adj (e u) (e v) ↔ isAdjList es u v = true := by
    intro e es hsub hnd hlen
    let H : SimpleGraph (Fin 14) := G.comap e
    have hHdeg : ∀ v, H.degree v = 3 := by
      intro v
      have hbij : (Finset.univ.filter (H.Adj v)).card = (Finset.univ.filter (G.Adj (e v))).card := by
        refine Finset.card_bij (fun x _ => e x) (fun x hx => by simp_all [H]) (fun _ _ _ _ h => e.injective h)
          (fun y hy => ⟨e.symm y, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            change G.Adj (e v) (e (e.symm y)); rwa [e.apply_symm_apply], by simp⟩)
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hbij.trans (hdeg_f (e v))
    have hHedges : H.edgeFinset.card = 21 := by
      have h := H.sum_degrees_eq_twice_card_edges
      simp only [hHdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      omega
    let S_es : Finset (Sym2 (Fin 14)) := (es.map fun p => s(p.1, p.2)).toFinset
    have hScard : S_es.card = 21 := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
    have hSsub : S_es ⊆ H.edgeFinset := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨⟨a, b⟩, hab, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (hsub (a, b) hab)
    have hSeq : S_es = H.edgeFinset := Finset.eq_of_subset_of_card_le hSsub (by rw [hHedges, hScard])
    intro u v
    have h1 : G.Adj (e u) (e v) ↔ s(u, v) ∈ H.edgeFinset :=
      ⟨fun h => SimpleGraph.mem_edgeFinset.mpr h, fun h => SimpleGraph.mem_edgeFinset.mp h⟩
    rw [h1, ← hSeq, List.mem_toFinset, List.mem_map]
    unfold isAdjList
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨a, b⟩, hmem, heq⟩
      rw [Sym2.eq_iff] at heq
      exact ⟨(a, b), hmem, by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · rintro ⟨⟨a, b⟩, hmem, heq⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
      exact ⟨(a, b), hmem, by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]⟩
  -- Now split on EW0.card ∈ {0, 1, 2}!
  have hEW_le2 : EW0.card ≤ 2 := by omega
  -- Helper: check base10 edges hold for any (rot, rev)!
  have hbase10_ok : ∀ (rot : Fin 5) (rev : Bool) (e : Fin 14 ≃ Fin 14),
      (∀ i : Fin 5, e ⟨i.1, by omega⟩ = c0 (if rev then rot - i else rot + i)) →
      (∀ i : Fin 5, e ⟨5 + i.1, by omega⟩ = w0 (if rev then rot - i else rot + i)) →
      ∀ p ∈ base10, G.Adj (e p.1) (e p.2) := by
    intro rot rev e hc_e hw_e p hp
    have hc_adj_i : ∀ i : Fin 5, G.Adj (c0 (if rev then rot - i else rot + i)) (c0 (if rev then rot - (i + 1) else rot + (i + 1))) := by
      intro i; cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← fin5_add_add1 rot i]; exact hc0_adj (rot + i)
      · simp only [↓reduceIte]
        have h1 := hc0_adj (rot - (i + 1))
        rw [fin5_sub_add1 rot i] at h1
        exact h1.symm
    simp only [base10, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hc_e 0).symm ▸ (hc_e 1).symm ▸ hc_adj_i 0
    · exact (hc_e 1).symm ▸ (hc_e 2).symm ▸ hc_adj_i 1
    · exact (hc_e 2).symm ▸ (hc_e 3).symm ▸ hc_adj_i 2
    · exact (hc_e 3).symm ▸ (hc_e 4).symm ▸ hc_adj_i 3
    · exact (hc_e 4).symm ▸ (hc_e 0).symm ▸ hc_adj_i 4
    · exact (hc_e 0).symm ▸ (hw_e 0).symm ▸ hcw0_adj _
    · exact (hc_e 1).symm ▸ (hw_e 1).symm ▸ hcw0_adj _
    · exact (hc_e 2).symm ▸ (hw_e 2).symm ▸ hcw0_adj _
    · exact (hc_e 3).symm ▸ (hw_e 3).symm ▸ hcw0_adj _
    · exact (hc_e 4).symm ▸ (hw_e 4).symm ▸ hcw0_adj _
  -- Helper: get the 4 distinct elements of R0 matching the exact forest structure!
  -- Wait: eR0_pairs.card = EW0.card + 1 ∈ {1, 2, 3}!
  by_cases hEW0 : EW0.card = 0
  · -- Case 0: EW0 = ∅, |E(R0)| = 1!
    have heR1 : eR0_pairs.card = 1 := by omega
    obtain ⟨⟨r0, r1⟩, heR_eq⟩ := Finset.card_eq_one.mp heR1
    have hr01_m := Finset.mem_filter.mp (heR_eq ▸ by simp : (r0, r1) ∈ eR0_pairs)
    have hr0R : r0 ∈ R0 := hr01_m.2.1
    have hr1R : r1 ∈ R0 := hr01_m.2.2.1
    have hr01_ne : r0 ≠ r1 := G.ne_of_adj hr01_m.2.2.2.2
    have hr01_adj : G.Adj r0 r1 := hr01_m.2.2.2.2
    have hrem2 : (R0 \ {r0, r1}).card = 2 := by
      have hsub : ({r0, r1} : Finset (Fin 14)) ⊆ R0 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hR0_card, Finset.card_pair hr01_ne]
    obtain ⟨r2, r3, hr23_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hr2m := Finset.mem_sdiff.mp (hrem_eq ▸ by simp : r2 ∈ R0 \ {r0, r1})
    have hr3m := Finset.mem_sdiff.mp (hrem_eq ▸ by simp : r3 ∈ R0 \ {r0, r1})
    have hR0_eq : ({r0, r1, r2, r3} : Finset (Fin 14)) = R0 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h01 : x = r0 ∨ x = r1
      · rcases h01 with rfl | rfl <;> simp [hr0R, hr1R]
      · push Not at h01
        have : x ∈ R0 ↔ x ∈ R0 \ {r0, r1} := by simp [h01.1, h01.2]
        rw [this, hrem_eq]; simp [h01.1, h01.2]
    -- Both r2 and r3 have NO neighbors in R0 (unique edge in R0 is (r0, r1)), so all 3 neighbors of r2 and r3 are in W0!
    have hdeg_W_r : ∀ r ∈ ({r2, r3} : Finset (Fin 14)), (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r).card = 3 := by
      intro r hr
      have hrR : r ∈ R0 := by simp at hr; rcases hr with rfl | rfl <;> [exact hr2m.1; exact hr3m.1]
      have hr_no01 : r ≠ r0 ∧ r ≠ r1 := by
        simp at hr; rcases hr with rfl | rfl
        · simp at hr2m; exact hr2m.2
        · simp at hr3m; exact hr3m.2
      have hnoR : ∀ y ∈ R0, ¬ G.Adj r y := by
        intro y hy hadj
        have hmem : (if r.1 < y.1 then (r, y) else (y, r)) ∈ eR0_pairs := by
          rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hadj (Fin.ext h)) with hlt | hgt
          · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR, hy, hlt, hadj⟩
          · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hrR, hgt, hadj.symm⟩
        rw [heR_eq, Finset.mem_singleton] at hmem
        split_ifs at hmem <;> [exact hr_no01.1 (congrArg Prod.fst hmem); exact hr_no01.2 (congrArg Prod.snd hmem)]
      have hbij : (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r).card = (Finset.univ.filter (G.Adj r)).card := by
        refine Finset.card_bij (fun i _ => w0 i) (fun i hi => by simp_all [SimpleGraph.adj_comm]) (fun _ _ _ _ h => hw0_inj h) ?_
        intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hyCW : y ∈ CW0 := by by_contra h; exact hnoR y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩) hy
        rcases Finset.mem_union.mp hyCW with hyC | hyW
        · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i r hrR hy.symm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyW; exact ⟨i, by simp [hy.symm], rfl⟩
      rw [hbij]; exact hdeg_f r
    have hN2 := hdeg_W_r r2 (by simp)
    have hN3 := hdeg_W_r r3 (by simp)
    -- By pigeonhole (3 + 3 > 5), r2 and r3 share a neighbor w0 rot!
    have hex_com : ∃ rot : Fin 5, G.Adj (w0 rot) r2 ∧ G.Adj (w0 rot) r3 := by
      have hne : ((Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r2) ∩ (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r3)).Nonempty := by
        rw [← Finset.card_pos]
        have hu := Finset.card_union_add_card_inter
          (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r2)
          (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r3)
        have hle5 : ((Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r2) ∪ (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r3)).card ≤ 5 :=
          (Finset.card_le_univ _).trans (by decide)
        omega
      obtain ⟨rot, hrot⟩ := hne; simp at hrot; exact ⟨rot, hrot⟩
    obtain ⟨rot, hrot2, hrot3⟩ := hex_com
    -- Every other vertex w0 (rot + k) (k ≠ 0) is adjacent to at most one of {r2, r3} (no C4!), and 2 + 2 = 4 => EXACTLY one of {r2, r3}!
    -- Swap r2 ↔ r3 if needed so w0 (rot + 1) is adjacent to r2!
    have hdisj23 : ∀ i : Fin 5, i ≠ rot → ¬ (G.Adj (w0 i) r2 ∧ G.Adj (w0 i) r3) := fun i hi ⟨h1, h2⟩ =>
      hno4 (w0 rot) r2 (w0 i) r3 (fun h => hi (hw0_inj h).symm) hr23_ne hrot2 h1.symm h2 hrot3.symm
    have hcov23 : ∀ i : Fin 5, i ≠ rot → G.Adj (w0 i) r2 ∨ G.Adj (w0 i) r3 := by
      intro i hi
      by_contra hneither; push Not at hneither
      have hunion : ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r2) ∪ (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r3)) ⊆ Finset.univ.erase i := by
        intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        refine ⟨?_, trivial⟩; rintro rfl; rcases hj with h | h <;> [exact hneither.1 h; exact hneither.2 h]
      have hinter1 : ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r2) ∩ (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r3)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb; simp at ha hb
        by_contra hab; by_cases ha' : a = rot
        · subst ha'; exact hdisj23 b (fun h => hab h.symm) hb
        · exact hdisj23 a ha' ha
      have hu := Finset.card_union_add_card_inter
        (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r2)
        (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r3)
      have hle4 : ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r2) ∪ (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 j) r3)).card ≤ 4 := by
        calc _ ≤ (Finset.univ.erase i : Finset (Fin 5)).card := Finset.card_le_card hunion
          _ = 4 := by have := Finset.card_erase_add_one (Finset.mem_univ i); rw [Finset.card_univ, Fintype.card_fin] at this; omega
      omega
    have hsolveC0 : ∀ (r2' r3' : Fin 14),
        ({r0, r1, r2', r3'} : Finset (Fin 14)) = R0 →
        r0 ≠ r2' → r0 ≠ r3' → r1 ≠ r2' → r1 ≠ r3' → r2' ≠ r3' →
        G.Adj (w0 rot) r2' → G.Adj (w0 rot) r3' → G.Adj (w0 (rot + 1)) r2' →
        (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r2').card = 3 →
        (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r3').card = 3 →
        ColorableG G := by
      intro r2' r3' hReq' h02' h03' h12' h13' h23' hr2rot hr3rot hr2_1 hN2' hN3'
      obtain ⟨e, hc_e, hw_e, he10, he11, he12, he13⟩ := mkEquiv14 rot false r0 r1 r2' r3' hReq' hr01_ne h02' h03' h12' h13' h23'
      -- Find a : Fin 3 (the 3rd neighbor of 12 in {7, 8, 9}) and p : Fin 6 (the 2 neighbors of 10 in {6, 7, 8, 9})!
      have hN12_card : (({7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 12)).card = 1 := by
        have hbij : (({5, 6, 7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 12)).card = 3 := by
          rw [← hN2']
          refine Finset.card_bij (fun x _ => rot + ⟨x.1 - 5, by
            simp at *; omega⟩) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and] at hx ⊢
            have hx5 : 5 ≤ x.1 ∧ x.1 < 10 := by rcases hx.1 with rfl | rfl | rfl | rfl | rfl <;> decide
            have hxe := hw_e ⟨x.1 - 5, by omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hxe
            have hxf : (⟨5 + (x.1 - 5), by omega⟩ : Fin 14) = x := Fin.ext (by dsimp only; omega)
            rw [hxf] at hxe; rw [← hxe, ← he12]; exact hx.2
          · intro x1 hx1 x2 hx2 h
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            have h1 : 5 ≤ x1.1 ∧ x1.1 < 10 := by rcases hx1.1 with rfl | rfl | rfl | rfl | rfl <;> decide
            have h2 : 5 ≤ x2.1 ∧ x2.1 < 10 := by rcases hx2.1 with rfl | rfl | rfl | rfl | rfl <;> decide
            have hv := congrArg Fin.val (add_left_cancel h); dsimp only at hv; exact Fin.ext (by omega)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            let d : Fin 5 := i - rot
            refine ⟨⟨5 + d.1, by omega⟩, ?_, by simp [d]⟩
            simp only [Finset.mem_filter]
            refine ⟨fin5_mem_59 d, ?_⟩
            have hxe := hw_e d; simp only [Bool.false_eq_true, ↓reduceIte, d, add_sub_cancel] at hxe
            rw [hxe, he12]; exact hi
        have h5in : G.Adj (e 5) (e 12) := by have := hw_e 0; simp at this; rw [this, he12]; exact hr2rot
        have h6in : G.Adj (e 6) (e 12) := by have := hw_e 1; simp at this; rw [this, he12]; exact hr2_1
        rw [Finset.filter_insert, Finset.filter_insert] at hbij
        simp only [h5in, h6in, ↓reduceIte] at hbij
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)] at hbij
        omega
      obtain ⟨v12, hv12_eq⟩ := Finset.card_eq_one.mp hN12_card
      have hv12_m := Finset.mem_filter.mp (hv12_eq ▸ by simp : v12 ∈ ({7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 12))
      have hv12_range : 7 ≤ v12.1 ∧ v12.1 < 10 := by simp at hv12_m; rcases hv12_m.1 with rfl | rfl | rfl <;> decide
      let a : Fin 3 := ⟨v12.1 - 7, by omega⟩
      have hv12_val : v12 = ⟨7 + a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      -- Now find p : Fin 6 (the 2 neighbors of 10 in {6, 7, 8, 9})!
      -- Note: 10 has deg 3, one neighbor is 11 (r1), no other in R0, no neighbor in C0, and CANNOT be adjacent to 5 (5 already has 0, 12, 13)!
      have hN10_card : (({6, 7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 10)).card = 2 := by
        have h5_nbrs : Finset.univ.filter (G.Adj (e 5)) = {e 0, e 12, e 13} := by
          have hsub : ({e 0, e 12, e 13} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj (e 5)) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · simp [(hbase10_ok rot false e hc_e hw_e (0, 5) (by decide)).symm]
            · have := hw_e 0; simp at this; simp [this, he12, hr2rot]
            · have := hw_e 0; simp at this; simp [this, he13, hr3rot]
          have h3 : ({e 0, e 12, e 13} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [e.injective.ne (by decide : (0 : Fin 14) ≠ 12), e.injective.ne (by decide : (0 : Fin 14) ≠ 13)]),
                Finset.card_insert_of_notMem (by simp [e.injective.ne (by decide : (12 : Fin 14) ≠ 13)]), Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdeg_f (e 5), h3])).symm
        have h10_sub : (Finset.univ.filter (G.Adj (e 10))).erase (e 11) =
            (({6, 7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 10)).image e := by
          ext y; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy11, hyadj⟩
            obtain ⟨x, rfl⟩ := e.surjective y
            refine ⟨x, ⟨?_, hyadj.symm⟩, rfl⟩
            by_contra hxnot; push Not at hxnot
            have hx_cases : x.1 < 5 ∨ x = 5 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 := by
              have : ∀ z : Fin 14, z ≠ 6 → z ≠ 7 → z ≠ 8 → z ≠ 9 → z.1 < 5 ∨ z = 5 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 := by decide
              exact this x hxnot.1 hxnot.2.1 hxnot.2.2.1 hxnot.2.2.2
            rcases hx_cases with hx5 | rfl | rfl | rfl | rfl | rfl
            · have hxc := hc_e ⟨x.1, hx5⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hxc
              have hxe' : e x = c0 (rot + ⟨x.1, hx5⟩) := hxc
              exact hno_C_R _ r0 hr0R (hxe' ▸ he10 ▸ hyadj.symm)
            · have : e 10 ∈ ({e 0, e 12, e 13} : Finset (Fin 14)) := h5_nbrs ▸ (by simp [hyadj.symm])
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h | h
              · exact absurd (e.injective h) (by decide)
              · exact absurd (e.injective h) (by decide)
              · exact absurd (e.injective h) (by decide)
            · exact G.ne_of_adj hyadj rfl
            · exact hy11 rfl
            · have hmem : (if (e 10).1 < (e 12).1 then (e 10, e 12) else (e 12, e 10)) ∈ eR0_pairs := by
                have h10R : e 10 ∈ R0 := he10 ▸ hr0R
                have h12R : e 12 ∈ R0 := he12 ▸ (by rw [← hReq']; simp)
                rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hyadj (Fin.ext h)) with hlt | hgt
                · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10R, h12R, hlt, hyadj⟩
                · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12R, h10R, hgt, hyadj.symm⟩
              rw [heR_eq, Finset.mem_singleton] at hmem
              split_ifs at hmem
              · exact h12' (he12 ▸ (congrArg Prod.snd hmem).symm)
              · exact h02' (he12 ▸ (congrArg Prod.fst hmem).symm)
            · have hmem : (if (e 10).1 < (e 13).1 then (e 10, e 13) else (e 13, e 10)) ∈ eR0_pairs := by
                have h10R : e 10 ∈ R0 := he10 ▸ hr0R
                have h13R : e 13 ∈ R0 := he13 ▸ (by rw [← hReq']; simp)
                rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hyadj (Fin.ext h)) with hlt | hgt
                · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10R, h13R, hlt, hyadj⟩
                · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13R, h10R, hgt, hyadj.symm⟩
              rw [heR_eq, Finset.mem_singleton] at hmem
              split_ifs at hmem
              · exact h13' (he13 ▸ (congrArg Prod.snd hmem).symm)
              · exact h03' (he13 ▸ (congrArg Prod.fst hmem).symm)
          · rintro ⟨x, ⟨hx, hadj⟩, rfl⟩
            refine ⟨fun h => ?_, hadj.symm⟩
            have := e.injective h; rcases hx with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
        have h11in : e 11 ∈ Finset.univ.filter (G.Adj (e 10)) := by simp [he10, he11, hr01_adj]
        have hc2 : ((Finset.univ.filter (G.Adj (e 10))).erase (e 11)).card = 2 := by
          have := Finset.card_erase_add_one h11in; rw [hdeg_f (e 10)] at this; omega
        rw [h10_sub, Finset.card_image_of_injective _ e.injective] at hc2
        exact hc2
      obtain ⟨q1, q2, hq12, hq_eq⟩ := Finset.card_eq_two.mp hN10_card
      have hq1m := Finset.mem_filter.mp (hq_eq ▸ by simp : q1 ∈ ({6, 7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 10))
      have hq2m := Finset.mem_filter.mp (hq_eq ▸ by simp : q2 ∈ ({6, 7, 8, 9} : Finset (Fin 14)).filter fun x => G.Adj (e x) (e 10))
      have hmem4 : ∀ x : Fin 14, x ∈ ({6, 7, 8, 9} : Finset (Fin 14)) → x ∈ ([6, 7, 8, 9] : List (Fin 14)) := by decide
      obtain ⟨p, hp⟩ := find_pairs4 q1 q2 (hmem4 q1 hq1m.1) (hmem4 q2 hq2m.1) hq12
      -- Every edge of edgesC0 a p is an edge of G.comap e!
      have hlen21 : (edgesC0 a p).length = 21 := edgesC0_len a p
      have hnd21 : ((edgesC0 a p).map fun q => s(q.1, q.2)).Nodup := edgesC0_nodup a p
      apply hfinish_list e (edgesC0 a p) (certC0 a p) hlen21 _ (all_c0_ok a p)
      apply hiff_of_21 e (edgesC0 a p) _ hnd21 hlen21
      intro pr hpr
      simp only [edgesC0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at hpr
      rcases hpr with ((((h | h) | h) | h) | h) | h
      · exact hbase10_ok rot false e hc_e hw_e pr h
      · rcases h with rfl | rfl | rfl
        · rw [he10, he11]; exact hr01_adj
        · have := hw_e 0; simp at this; rw [this, he12]; exact hr2rot
        · have := hw_e 0; simp at this; rw [this, he13]; exact hr3rot
      · rcases h with ⟨x, hx, rfl⟩
        rcases hx with rfl | rfl
        · have := hw_e 1; simp at this; rw [this, he12]; exact hr2_1
        · rw [← hv12_val]; exact hv12_m.2
      · rcases h with ⟨x, ⟨hx4, hxnot⟩, rfl⟩
        -- x ∈ {6,7,8,9}, x ≠ 6, x ≠ v12 -> x is NOT adjacent to 12, so by hcov23 it MUST be adjacent to 13!
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hxnot
        have hx789 : x ∈ ({7, 8, 9} : Finset (Fin 14)) := by
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact absurd rfl hxnot.1
          · simp
          · simp
          · simp
        have hnot12 : ¬ G.Adj (e x) (e 12) := by
          intro h12; have : x ∈ ({v12} : Finset (Fin 14)) := hv12_eq ▸ (by simp [hx789, h12])
          rw [Finset.mem_singleton, hv12_val] at this; exact hxnot.2 this
        have hx5 : 5 ≤ x.1 ∧ x.1 < 10 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx789; rcases hx789 with rfl | rfl | rfl <;> decide
        have hxe := hw_e ⟨x.1 - 5, by omega⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hxe
        have hxf : (⟨5 + (x.1 - 5), by omega⟩ : Fin 14) = x := Fin.ext (by dsimp only; omega)
        rw [hxf] at hxe
        have hne_rot : rot + ⟨x.1 - 5, by omega⟩ ≠ rot := by
          intro h; have : (⟨x.1 - 5, by omega⟩ : Fin 5) = 0 := by
            have := add_left_cancel (h.trans (add_zero rot).symm); exact this
          have := congrArg Fin.val this; dsimp at this; omega
        have hcov' : G.Adj (w0 (rot + ⟨x.1 - 5, by omega⟩)) r2' ∨ G.Adj (w0 (rot + ⟨x.1 - 5, by omega⟩)) r3' := by
          -- {r2', r3'} = {r2, r3}!
          have h23eq : ({r2', r3'} : Finset (Fin 14)) = {r2, r3} := by
            have h1 : R0 \ {r0, r1} = {r2', r3'} := by
              rw [← hReq']; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl | rfl), hnz⟩
                · exact absurd (Or.inl rfl) hnz
                · exact absurd (Or.inr rfl) hnz
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h02'.symm, h12'.symm]⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h03'.symm, h13'.symm]⟩
            rw [← h1, hrem_eq]
          rcases hcov23 _ hne_rot with h | h
          · have : r2 ∈ ({r2', r3'} : Finset (Fin 14)) := h23eq ▸ (by simp)
            simp at this; rcases this with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]
          · have : r3 ∈ ({r2', r3'} : Finset (Fin 14)) := h23eq ▸ (by simp)
            simp at this; rcases this with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]
        rw [hxe, he13]; rw [hxe, he12] at hnot12
        exact hcov'.resolve_left hnot12
      · rcases h with ⟨x, hx, rfl⟩
        have hxq : x = q1 ∨ x = q2 := by
          rcases hp with h | h
          · rw [h] at hx; exact hx
          · rw [h] at hx; exact hx.symm
        rcases hxq with rfl | rfl <;> [exact hq1m.2; exact hq2m.2]
      · rcases h with ⟨x, ⟨hx4, hxnot⟩, rfl⟩
        -- x ∈ {6,7,8,9}, x ≠ q1, x ≠ q2 -> x is NOT adjacent to 10; and x already has 1 edge to C0 and 1 to {12,13},
        -- so its 3rd edge MUST go to 11!
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hxnot
        have hxfin : x ∈ ({6, 7, 8, 9} : Finset (Fin 14)) := by
          rcases hx4 with rfl | rfl | rfl | rfl <;> simp
        have hnot10 : ¬ G.Adj (e x) (e 10) := by
          intro h10; have : x ∈ ({q1, q2} : Finset (Fin 14)) := hq_eq ▸ (by simp [hxfin, h10])
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases hp with h | h <;> rw [h] at hxnot <;> rcases this with rfl | rfl <;> first | exact hxnot.1 rfl | exact hxnot.2 rfl
        -- In fact, e x ∈ W0 has 3 neighbors: 1 in C0, 0 in W0 (since EW0=∅!), so 2 in R0 = {r0, r1, r2', r3'}!
        -- At most 1 in {r2', r3'} (by hdisj23), not r0 (hnot10) => MUST be adjacent to r1 = e 11!
        have hx5 : 5 ≤ x.1 ∧ x.1 < 10 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxfin; rcases hxfin with rfl | rfl | rfl | rfl <;> decide
        have hxe := hw_e ⟨x.1 - 5, by omega⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hxe
        have hxf : (⟨5 + (x.1 - 5), by omega⟩ : Fin 14) = x := Fin.ext (by dsimp only; omega)
        rw [hxf] at hxe
        let ii : Fin 5 := rot + ⟨x.1 - 5, by omega⟩
        have hii_ne : ii ≠ rot := by
          intro h; have : (⟨x.1 - 5, by omega⟩ : Fin 5) = 0 := add_left_cancel (h.trans (add_zero rot).symm)
          have := congrArg Fin.val this; dsimp at this; omega
        have hnoW_ii : ∀ j : Fin 5, ¬ G.Adj (w0 ii) (w0 j) := by
          intro j hj
          have hne : j ≠ ii ∧ j ≠ ii + 1 ∧ j ≠ ii - 1 := by
            refine ⟨fun h => G.ne_of_adj hj (by rw [h]), fun h => hw0_noadj ii (h ▸ hj), fun h => ?_⟩
            have h1 := hw0_noadj (ii - 1); simp at h1; exact h1 (h ▸ hj).symm
          have h23 : j = ii + 2 ∨ j = ii - 2 := fin5_cases_2 ii j hne
          rcases h23 with rfl | rfl
          · have : ii ∈ EW0 := by simp [EW0, hj]
            have := Finset.card_pos.mpr ⟨ii, this⟩; omega
          · have : (ii - 2) ∈ EW0 := by simp [EW0]; exact hj.symm
            have := Finset.card_pos.mpr ⟨ii - 2, this⟩; omega
        -- So (R0.filter (G.Adj (w0 ii))).card = 2!
        have hRii2 : (R0.filter (G.Adj (w0 ii))).card = 2 := by
          have heq : (Finset.univ.filter (G.Adj (w0 ii))).erase (c0 ii) = R0.filter (G.Adj (w0 ii)) := by
            ext y; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hyne, hyadj⟩
              refine ⟨?_, hyadj⟩
              by_contra hyR
              have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
              rcases Finset.mem_union.mp hyCW with hyC | hyW
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyC
                have : w0 ii ∈ ({c0 (j + 1), c0 (j - 1), w0 j} : Finset (Fin 14)) := hc0_nbrs j ▸ (by simp [hyadj.symm])
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h | h
                · exact hcw0_disj ii (j + 1) h
                · exact hcw0_disj ii (j - 1) h
                · exact hyne (congrArg c0 (hw0_inj h).symm)
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                exact hnoW_ii j hyadj
            · rintro ⟨hyR, hyadj⟩
              exact ⟨fun h => (Finset.mem_sdiff.mp hyR).2 (by rw [h]; simp [CW0]), hyadj⟩
          have hcin : c0 ii ∈ Finset.univ.filter (G.Adj (w0 ii)) := by simp [(hcw0_adj ii).symm]
          have := Finset.card_erase_add_one hcin; rw [heq, hdeg_f (w0 ii)] at this; omega
        by_contra hnot11
        rw [hxe, he11] at hnot11; rw [hxe, he10] at hnot10
        have hsub23 : R0.filter (G.Adj (w0 ii)) ⊆ {r2', r3'} := by
          intro y hy; simp only [Finset.mem_filter] at hy
          rw [← hReq'] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy.1 with rfl | rfl | rfl | rfl
          · exact absurd hy.2 hnot10
          · exact absurd hy.2 hnot11
          · exact Or.inl rfl
          · exact Or.inr rfl
        have heq23 : R0.filter (G.Adj (w0 ii)) = {r2', r3'} :=
          Finset.eq_of_subset_of_card_le hsub23 (by rw [hRii2, Finset.card_pair h23'])
        have hr2'adj : G.Adj (w0 ii) r2' := (Finset.mem_filter.mp (heq23.symm ▸ (by simp : r2' ∈ ({r2', r3'} : Finset (Fin 14))))).2
        have hr3'adj : G.Adj (w0 ii) r3' := (Finset.mem_filter.mp (heq23.symm ▸ (by simp : r3' ∈ ({r2', r3'} : Finset (Fin 14))))).2
        exact hno4 (w0 rot) r2' (w0 ii) r3' (fun h => hii_ne (hw0_inj h).symm) h23' hr2rot hr2'adj.symm hr3'adj hr3rot.symm
    have hrot1_ne : rot + 1 ≠ rot := fin5_add1_ne rot
    rcases hcov23 (rot + 1) hrot1_ne with h | h
    · exact hsolveC0 r2 r3 hR0_eq (by simp at hr2m; exact Ne.symm hr2m.2.1) (by simp at hr3m; exact Ne.symm hr3m.2.1)
        (by simp at hr2m; exact Ne.symm hr2m.2.2) (by simp at hr3m; exact Ne.symm hr3m.2.2) hr23_ne hrot2 hrot3 h hN2 hN3
    · exact hsolveC0 r3 r2 (by rw [← hR0_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]) (by simp at hr3m; exact Ne.symm hr3m.2.1) (by simp at hr2m; exact Ne.symm hr2m.2.1)
        (by simp at hr3m; exact Ne.symm hr3m.2.2) (by simp at hr2m; exact Ne.symm hr2m.2.2) hr23_ne.symm hrot3 hrot2 h hN3 hN2
  · by_cases hEW1 : EW0.card = 1
    · -- Case 1 or Case 2: |E(W0)| = 1, |E(R0)| = 2!
      obtain ⟨rot, hEW_eq⟩ := Finset.card_eq_one.mp hEW1
      have hrot_adj : G.Adj (w0 rot) (w0 (rot + 2)) := (Finset.mem_filter.mp (hEW_eq ▸ by simp : rot ∈ EW0)).2
      have heR2 : eR0_pairs.card = 2 := by omega
      obtain ⟨p1, p2, hp12, heR_eq⟩ := Finset.card_eq_two.mp heR2
      have hp1m := Finset.mem_filter.mp (heR_eq ▸ by simp : p1 ∈ eR0_pairs)
      have hp2m := Finset.mem_filter.mp (heR_eq ▸ by simp : p2 ∈ eR0_pairs)
      -- Split on whether p1 and p2 are disjoint (Case 1: matching) or share a vertex (Case 2: P3)!
      have hp1_ne : p1.1 ≠ p1.2 := G.ne_of_adj hp1m.2.2.2.2
      have hp2_ne : p2.1 ≠ p2.2 := G.ne_of_adj hp2m.2.2.2.2
      by_cases hdisj : p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2
      · -- Case 1: er = matching [(10,11), (12,13)]!
        -- Helper given canonical r0~r1, r2~r3 with w0 rot ~ r0 and w0 (rot+2) ~ r2!
        have hR0_match : ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin 14)) = R0 := by
          have hsub : ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin 14)) ⊆ R0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hp1m.2.1
            · exact hp1m.2.2.1
            · exact hp2m.2.1
            · exact hp2m.2.2.1
          have h4 : ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin 14)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hp1_ne, hdisj.1, hdisj.2.1]),
                Finset.card_insert_of_notMem (by simp [hdisj.2.2.1, hdisj.2.2.2]),
                Finset.card_insert_of_notMem (by simp [hp2_ne]), Finset.card_singleton]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hR0_card, h4])
        have huniq_wR : ∀ i : Fin 5, (i = rot ∨ i = rot + 2) → (R0.filter (G.Adj (w0 i))).card = 1 := by
          intro i hi
          have hsub : ({c0 i, if i = rot then w0 (rot + 2) else w0 rot} : Finset (Fin 14)) ⊆ Finset.univ.filter (G.Adj (w0 i)) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · simp [(hcw0_adj i).symm]
            · rcases hi with rfl | rfl
              · simp [hrot_adj]
              · have hne : rot + 2 ≠ rot := fin5_add2_ne rot
                simp [hne, hrot_adj.symm]
          have h2ne : c0 i ≠ (if i = rot then w0 (rot + 2) else w0 rot) := by split_ifs <;> exact (hcw0_disj _ _).symm
          have hEqR : R0.filter (G.Adj (w0 i)) = (Finset.univ.filter (G.Adj (w0 i))) \ {c0 i, if i = rot then w0 (rot + 2) else w0 rot} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hyR, hyadj⟩
              exact ⟨hyadj, fun h => (Finset.mem_sdiff.mp hyR).2 (by rw [h]; simp [CW0]),
                fun h => (Finset.mem_sdiff.mp hyR).2 (by rw [h]; split_ifs <;> simp [CW0])⟩
            · rintro ⟨hyadj, hy1, hy2⟩
              refine ⟨?_, hyadj⟩
              by_contra hyR
              have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
              rcases Finset.mem_union.mp hyCW with hyC | hyW
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyC
                have : w0 i ∈ ({c0 (j + 1), c0 (j - 1), w0 j} : Finset (Fin 14)) := hc0_nbrs j ▸ (by simp [hyadj.symm])
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h | h
                · exact hcw0_disj i (j + 1) h
                · exact hcw0_disj i (j - 1) h
                · exact hy1 (congrArg c0 (hw0_inj h).symm)
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                have hne : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i - 1 := by
                  refine ⟨fun h => G.ne_of_adj hyadj (by rw [h]), fun h => hw0_noadj i (h ▸ hyadj), fun h => ?_⟩
                  have h1 := hw0_noadj (i - 1); simp at h1; exact h1 (h ▸ hyadj).symm
                have h23 : j = i + 2 ∨ j = i - 2 := fin5_cases_2 i j hne
                rcases h23 with rfl | rfl
                · have hiEW : i ∈ EW0 := by simp [EW0, hyadj]
                  rw [hEW_eq, Finset.mem_singleton] at hiEW; subst hiEW; exact hy2 (by simp)
                · have hjEW : i - 2 ∈ EW0 := by simp [EW0]; exact hyadj.symm
                  rw [hEW_eq, Finset.mem_singleton] at hjEW
                  have hi2 : i = rot + 2 := by rw [← hjEW, fin5_sub2_add2 i]
                  have hne' : rot + 2 ≠ rot := fin5_add2_ne rot
                  exact hy2 (by rw [if_neg (hi2 ▸ hne'), hjEW])
          rw [hEqR, Finset.card_sdiff_of_subset hsub, hdeg_f (w0 i), Finset.card_pair h2ne]
        obtain ⟨u5, hu5_eq⟩ := Finset.card_eq_one.mp (huniq_wR rot (Or.inl rfl))
        obtain ⟨u7, hu7_eq⟩ := Finset.card_eq_one.mp (huniq_wR (rot + 2) (Or.inr rfl))
        have hu5m := Finset.mem_filter.mp (hu5_eq ▸ by simp : u5 ∈ R0.filter (G.Adj (w0 rot)))
        have hu7m := Finset.mem_filter.mp (hu7_eq ▸ by simp : u7 ∈ R0.filter (G.Adj (w0 (rot + 2))))
        -- u5 and u7 cannot be equal (C3) and cannot be adjacent (C4)! So they lie in OPPOSITE matching edges of {p1, p2}!
        have hu57_ne : u5 ≠ u7 := fun h => hno3 (w0 rot) (w0 (rot + 2)) u5 hrot_adj (h ▸ hu7m.2) hu5m.2.symm
        have hu57_noadj : ¬ G.Adj u5 u7 := fun h =>
          hno4 (w0 rot) (w0 (rot + 2)) u7 u5
            (fun he => (Finset.mem_sdiff.mp hu7m.1).2 (by rw [← he]; simp [CW0]))
            (fun he => (Finset.mem_sdiff.mp hu5m.1).2 (by rw [← he]; simp [CW0])) hrot_adj hu7m.2 h.symm hu5m.2.symm
        -- Order R0 as (r0, r1, r2, r3) with r0 = u5, r2 = u7, G.Adj r0 r1, G.Adj r2 r3!
        have hex_r_ord : ∃ r1 r3 : Fin 14, ({u5, r1, u7, r3} : Finset (Fin 14)) = R0 ∧
            u5 ≠ r1 ∧ u5 ≠ u7 ∧ u5 ≠ r3 ∧ r1 ≠ u7 ∧ r1 ≠ r3 ∧ u7 ≠ r3 ∧ G.Adj u5 r1 ∧ G.Adj u7 r3 := by
          have hu5_in : u5 ∈ ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin 14)) := hR0_match.symm ▸ hu5m.1
          have hu7_in : u7 ∈ ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin 14)) := hR0_match.symm ▸ hu7m.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu5_in hu7_in
          rcases hu5_in with h5 | h5 | h5 | h5 <;> rcases hu7_in with h7 | h7 | h7 | h7
          all_goals first
            | exact absurd (h5.trans h7.symm) hu57_ne
            | (rw [h5, h7] at hu57_noadj; exact absurd hp1m.2.2.2.2 hu57_noadj)
            | (rw [h5, h7] at hu57_noadj; exact absurd hp1m.2.2.2.2.symm hu57_noadj)
            | (rw [h5, h7] at hu57_noadj; exact absurd hp2m.2.2.2.2 hu57_noadj)
            | (rw [h5, h7] at hu57_noadj; exact absurd hp2m.2.2.2.2.symm hu57_noadj)
            | (subst h5; subst h7; first
               | exact ⟨p1.2, p2.2, hR0_match, hp1_ne, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2, hp2_ne, hp1m.2.2.2.2, hp2m.2.2.2.2⟩
               | exact ⟨p1.2, p2.1, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp1_ne, hdisj.2.1, hdisj.1, hdisj.2.2.2, hdisj.2.2.1, hp2_ne.symm, hp1m.2.2.2.2, hp2m.2.2.2.2.symm⟩
               | exact ⟨p1.1, p2.2, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp1_ne.symm, hdisj.2.2.1, hdisj.2.2.2, hdisj.1, hdisj.2.1, hp2_ne, hp1m.2.2.2.2.symm, hp2m.2.2.2.2⟩
               | exact ⟨p1.1, p2.1, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp1_ne.symm, hdisj.2.2.2, hdisj.2.2.1, hdisj.2.1, hdisj.1, hp2_ne.symm, hp1m.2.2.2.2.symm, hp2m.2.2.2.2.symm⟩
               | exact ⟨p2.2, p1.2, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp2_ne, hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm, hp1_ne, hp2m.2.2.2.2, hp1m.2.2.2.2⟩
               | exact ⟨p2.2, p1.1, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp2_ne, hdisj.2.2.1.symm, hdisj.1.symm, hdisj.2.2.2.symm, hdisj.2.1.symm, hp1_ne.symm, hp2m.2.2.2.2, hp1m.2.2.2.2.symm⟩
               | exact ⟨p2.1, p1.2, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp2_ne.symm, hdisj.2.1.symm, hdisj.2.2.2.symm, hdisj.1.symm, hdisj.2.2.1.symm, hp1_ne, hp2m.2.2.2.2.symm, hp1m.2.2.2.2⟩
               | exact ⟨p2.1, p1.1, by rw [← hR0_match]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], hp2_ne.symm, hdisj.2.2.2.symm, hdisj.2.1.symm, hdisj.2.2.1.symm, hdisj.1.symm, hp1_ne.symm, hp2m.2.2.2.2.symm, hp1m.2.2.2.2.symm⟩)
        obtain ⟨r1, r3, hReq', h01', h02', h03', h12', h13', h23', hadj01', hadj23'⟩ := hex_r_ord
        obtain ⟨e, hc_e, hw_e, he10, he11, he12, he13⟩ := mkEquiv14 rot false u5 r1 u7 r3 hReq' h01' h02' h03' h12' h13' h23'
        -- Now 5~10, 7~12, 10~11, 12~13, 5~7! Each of 10, 12 has 1 neighbor in {6,8,9}; each of 11, 13 has 2 neighbors in {6,8,9}!
        have hdeg_689 : ∀ x : Fin 14, x ∈ ({10, 11, 12, 13} : Finset (Fin 14)) →
            (Finset.univ.filter fun i : Fin 3 => G.Adj (e (w689 i)) (e x)).card = if x = 10 ∨ x = 12 then 1 else 2 := by
          intro x hx
          -- Every vertex in R0 has deg 1 in R0 (matching!) and 0 in C0, so deg 2 in W0 = {5,6,7,8,9}!
          -- And 5's unique R0 neighbor is 10; 7's unique R0 neighbor is 12!
          have hR_deg1 : ∀ z ∈ R0, (R0.filter (G.Adj z)).card = 1 := by
            intro z hz
            have hsub : (R0.filter (G.Adj z)) ⊆ (if z = u5 then {r1} else if z = r1 then {u5} else if z = u7 then {r3} else {u7}) := by
              intro y hy; simp only [Finset.mem_filter] at hy
              have hmem : (if z.1 < y.1 then (z, y) else (y, z)) ∈ eR0_pairs := by
                rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hy.2 (Fin.ext h)) with hlt | hgt
                · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hy.1, hlt, hy.2⟩
                · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1, hz, hgt, hy.2.symm⟩
              rw [heR_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
              -- Every edge in eR0_pairs is either {u5, r1} or {u7, r3}!
              have hz_in : z ∈ ({u5, r1, u7, r3} : Finset (Fin 14)) := hReq'.symm ▸ hz
              have hy_in : y ∈ ({u5, r1, u7, r3} : Finset (Fin 14)) := hReq'.symm ▸ hy.1
              have hed_set : ∀ a b : Fin 14, a ∈ R0 → b ∈ R0 → G.Adj a b → (a = u5 ∧ b = r1) ∨ (a = r1 ∧ b = u5) ∨ (a = u7 ∧ b = r3) ∨ (a = r3 ∧ b = u7) := by
                intro a b ha hb hab
                have hm : (if a.1 < b.1 then (a, b) else (b, a)) ∈ eR0_pairs := by
                  rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with hlt | hgt
                  · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hlt, hab⟩
                  · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha, hgt, hab.symm⟩
                -- We know eR0_pairs has card 2 and contains BOTH {u5,r1} and {u7,r3}!
                let eA : Fin 14 × Fin 14 := if u5.1 < r1.1 then (u5, r1) else (r1, u5)
                let eB : Fin 14 × Fin 14 := if u7.1 < r3.1 then (u7, r3) else (r3, u7)
                have hu5R : u5 ∈ R0 := hReq' ▸ (by simp)
                have hr1R : r1 ∈ R0 := hReq' ▸ (by simp)
                have hu7R : u7 ∈ R0 := hReq' ▸ (by simp)
                have hr3R : r3 ∈ R0 := hReq' ▸ (by simp)
                have heA_in : eA ∈ eR0_pairs := by
                  dsimp [eA]; rcases Nat.lt_or_gt_of_ne (fun h => h01' (Fin.ext h)) with hlt | hgt
                  · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu5R, hr1R, hlt, hadj01'⟩
                  · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1R, hu5R, hgt, hadj01'.symm⟩
                have heB_in : eB ∈ eR0_pairs := by
                  dsimp [eB]; rcases Nat.lt_or_gt_of_ne (fun h => h23' (Fin.ext h)) with hlt | hgt
                  · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu7R, hr3R, hlt, hadj23'⟩
                  · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr3R, hu7R, hgt, hadj23'.symm⟩
                have heAB : eA ≠ eB := by
                  intro h; dsimp [eA, eB] at h; split_ifs at h <;> first | exact h02' (congrArg Prod.fst h) | exact h03' (congrArg Prod.fst h) | exact h12' (congrArg Prod.fst h) | exact h13' (congrArg Prod.fst h)
                have hpair_eq : eR0_pairs = {eA, eB} := (Finset.eq_of_subset_of_card_le
                  (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption)
                  (by rw [heR2, Finset.card_pair heAB])).symm
                rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                dsimp [eA, eB] at hm; split_ifs at hm <;> rcases hm with h | h <;>
                  (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
                   first | exact Or.inl ⟨h1, h2⟩ | exact Or.inr (Or.inl ⟨h1, h2⟩)
                         | exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
                         | exact Or.inl ⟨h2, h1⟩ | exact Or.inr (Or.inl ⟨h2, h1⟩)
                         | exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)) | exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
              rcases hed_set z y hz hy.1 hy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp
              · simp [h01'.symm]
              · simp [h02'.symm, h12'.symm]
              · simp [h03'.symm, h13'.symm, h23'.symm]
            have hge1 : 1 ≤ (R0.filter (G.Adj z)).card := by
              have hz_in : z ∈ ({u5, r1, u7, r3} : Finset (Fin 14)) := hReq'.symm ▸ hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
              rcases hz_in with rfl | rfl | rfl | rfl
              · exact Finset.card_pos.mpr ⟨r1, Finset.mem_filter.mpr ⟨by rw [← hReq']; simp, hadj01'⟩⟩
              · exact Finset.card_pos.mpr ⟨u5, Finset.mem_filter.mpr ⟨by rw [← hReq']; simp, hadj01'.symm⟩⟩
              · exact Finset.card_pos.mpr ⟨r3, Finset.mem_filter.mpr ⟨by rw [← hReq']; simp, hadj23'⟩⟩
              · exact Finset.card_pos.mpr ⟨u7, Finset.mem_filter.mpr ⟨by rw [← hReq']; simp, hadj23'.symm⟩⟩
            have hle1 : (R0.filter (G.Adj z)).card ≤ 1 := by
              calc _ ≤ _ := Finset.card_le_card hsub
                _ = 1 := by split_ifs <;> simp
            omega
          have hxR : e x ∈ R0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> [rw [he10]; rw [he11]; rw [he12]; rw [he13]] <;> rw [← hReq'] <;> simp
          have hW_deg2 : (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card = 2 := by
            have htot : (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card + (R0.filter (G.Adj (e x))).card = 3 := by
              rw [← hdeg_f (e x)]
              have himg : ((Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).image (fun i : Fin 5 => e ⟨5 + i.1, by omega⟩)) ∪
                  (R0.filter (G.Adj (e x))) = Finset.univ.filter (G.Adj (e x)) := by
                ext y; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨i, hi, rfl⟩ | ⟨_, hy⟩) <;> [exact hi.symm; exact hy]
                · intro hy
                  by_cases hyR : y ∈ R0
                  · exact Or.inr ⟨hyR, hy⟩
                  · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                    rcases Finset.mem_union.mp hyCW with hyC | hyW
                    · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i (e x) hxR hy.symm
                    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                      left; refine ⟨j - rot, ?_, ?_⟩
                      · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this
                        rw [this]; exact hy.symm
                      · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this; exact this
              rw [← himg, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
              · intro a b hab; have h := congrArg Fin.val (e.injective hab); dsimp at h; exact Fin.ext (by omega)
              · rw [Finset.disjoint_left]; intro y hy1 hy2
                simp only [Finset.mem_image, Finset.mem_filter] at hy1 hy2
                rcases hy1 with ⟨i, _, rfl⟩
                have := hw_e i; simp only [Bool.false_eq_true, ↓reduceIte] at this
                exact (Finset.mem_sdiff.mp hy2.1).2 (by rw [this]; simp [CW0])
            rw [hR_deg1 (e x) hxR] at htot; omega
          -- Now split {0,1,2,3,4} into {0, 2} (namely 5, 7) and {1, 3, 4} (namely w689 0, 1, 2)!
          have h5_iff : G.Adj (e 5) (e x) ↔ x = 10 := by
            have hw5 := hw_e 0; simp at hw5; rw [hw5]
            constructor
            · intro h; have : e x ∈ ({u5} : Finset (Fin 14)) := hu5_eq ▸ (by simp [hxR, h])
              rw [Finset.mem_singleton, ← he10] at this; exact e.injective this
            · rintro rfl; rw [he10]; exact hu5m.2
          have h7_iff : G.Adj (e 7) (e x) ↔ x = 12 := by
            have hw7 := hw_e 2; simp at hw7; rw [hw7]
            constructor
            · intro h; have : e x ∈ ({u7} : Finset (Fin 14)) := hu7_eq ▸ (by simp [hxR, h])
              rw [Finset.mem_singleton, ← he12] at this; exact e.injective this
            · rintro rfl; rw [he12]; exact hu7m.2
          have hsum5 : (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card =
              (if G.Adj (e 5) (e x) then 1 else 0) + (if G.Adj (e 7) (e x) then 1 else 0) +
              (Finset.univ.filter fun i : Fin 3 => G.Adj (e (w689 i)) (e x)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_five]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
            dsimp [w689]
            have h0 : (⟨5 + (0 : Fin 5).1, by omega⟩ : Fin 14) = 5 := rfl
            have h1 : (⟨5 + (1 : Fin 5).1, by omega⟩ : Fin 14) = 6 := rfl
            have h2 : (⟨5 + (2 : Fin 5).1, by omega⟩ : Fin 14) = 7 := rfl
            have h3 : (⟨5 + (3 : Fin 5).1, by omega⟩ : Fin 14) = 8 := rfl
            have h4 : (⟨5 + (4 : Fin 5).1, by omega⟩ : Fin 14) = 9 := rfl
            simp only [h0, h1, h2, h3, h4]; omega
          rw [hsum5] at hW_deg2
          simp only [h5_iff, h7_iff] at hW_deg2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp at hW_deg2 ⊢ <;> omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by simpa using hdeg_689 10 (by simp))
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by simpa using hdeg_689 12 (by simp))
        have hc_card : (Finset.univ \ (Finset.univ.filter fun i : Fin 3 => G.Adj (e (w689 i)) (e 11))).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := hdeg_689 11 (by simp); simp at this; omega
        have hd_card : (Finset.univ \ (Finset.univ.filter fun i : Fin 3 => G.Adj (e (w689 i)) (e 13))).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := hdeg_689 13 (by simp); simp at this; omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc_card
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd_card
        have ha_adj : G.Adj (e (w689 a)) (e 10) :=
          (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun i : Fin 3 => G.Adj (e (w689 i)) (e 10)) by rw [ha_eq]; simp)).2
        have hb_adj : G.Adj (e (w689 b)) (e 12) :=
          (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun i : Fin 3 => G.Adj (e (w689 i)) (e 12)) by rw [hb_eq]; simp)).2
        have hc_adj : ∀ i : Fin 3, i ≠ c → G.Adj (e (w689 i)) (e 11) := by
          intro i hi; by_contra h
          have : i ∈ ({c} : Finset (Fin 3)) := hc_eq ▸ (by simp [h])
          exact hi (Finset.mem_singleton.mp this)
        have hd_adj : ∀ i : Fin 3, i ≠ d → G.Adj (e (w689 i)) (e 13) := by
          intro i hi; by_contra h
          have : i ∈ ({d} : Finset (Fin 3)) := hd_eq ▸ (by simp [h])
          exact hi (Finset.mem_singleton.mp this)
        have hlen21 : (edgesC1 a b c d).length = 21 := edgesC1_len a b c d
        have hnd21 : ((edgesC1 a b c d).map fun q => s(q.1, q.2)).Nodup := edgesC1_nodup a b c d
        apply hfinish_list e (edgesC1 a b c d) (certC1 a b c d) hlen21 _ (all_c1_ok a b c d)
        apply hiff_of_21 e (edgesC1 a b c d) _ hnd21 hlen21
        intro pr hpr
        simp only [edgesC1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at hpr
        rcases hpr with ((h | h) | h) | h
        · exact hbase10_ok rot false e hc_e hw_e pr h
        · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h5 := hw_e 0; have h7 := hw_e 2; simp at h5 h7; rw [h5, h7]; exact hrot_adj
          · rw [he10, he11]; exact hadj01'
          · rw [he12, he13]; exact hadj23'
          · have h5 := hw_e 0; simp at h5; rw [h5, he10]; exact hu5m.2
          · have h7 := hw_e 2; simp at h7; rw [h7, he12]; exact hu7m.2
          · exact ha_adj
          · exact hb_adj
        · rcases h with ⟨_, ⟨i, ⟨_, hi⟩, rfl⟩, rfl⟩
          exact hc_adj i (by simpa [bne_iff_ne] using hi)
        · rcases h with ⟨_, ⟨i, ⟨_, hi⟩, rfl⟩, rfl⟩
          exact hd_adj i (by simpa [bne_iff_ne] using hi)
      · -- Case 2: p1 and p2 share a vertex (P3 = (r0, r1, r2) + isolated r3 in R0)!
        have hex_p3 : ∃ r0 r1 r2 r3 : Fin 14, ({r0, r1, r2, r3} : Finset (Fin 14)) = R0 ∧
            r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ G.Adj r0 r1 ∧ G.Adj r1 r2 ∧
            ∀ a b : Fin 14, a ∈ R0 → b ∈ R0 → G.Adj a b → (a = r0 ∧ b = r1) ∨ (a = r1 ∧ b = r0) ∨ (a = r1 ∧ b = r2) ∨ (a = r2 ∧ b = r1) := by
          -- Shared vertex is r1, other two endpoints are r0, r2, remaining vertex of R0 is r3!
          have hshared : ∃ r1 r0 r2 : Fin 14, r1 ∈ R0 ∧ r0 ∈ R0 ∧ r2 ∈ R0 ∧ r0 ≠ r1 ∧ r1 ≠ r2 ∧ r0 ≠ r2 ∧
              G.Adj r0 r1 ∧ G.Adj r1 r2 ∧
              ((p1 = (r0, r1) ∨ p1 = (r1, r0)) ∧ (p2 = (r1, r2) ∨ p2 = (r2, r1)) ∨
               (p2 = (r0, r1) ∨ p2 = (r1, r0)) ∧ (p1 = (r1, r2) ∨ p1 = (r2, r1))) := by
            push Not at hdisj
            by_cases h1 : p1.1 = p2.1
            · exact ⟨p1.1, p1.2, p2.2, hp1m.2.1, hp1m.2.2.1, hp2m.2.2.1, hp1_ne.symm, h1 ▸ hp2_ne,
                fun h => hp12 (Prod.ext h1 h), hp1m.2.2.2.2.symm, h1 ▸ hp2m.2.2.2.2, Or.inl ⟨Or.inr (Prod.ext rfl rfl), Or.inl (Prod.ext h1.symm rfl)⟩⟩
            · by_cases h2 : p1.1 = p2.2
              · exact ⟨p1.1, p1.2, p2.1, hp1m.2.1, hp1m.2.2.1, hp2m.2.1, hp1_ne.symm, h2 ▸ hp2_ne.symm,
                  fun h => by have ha := hp1m.2.2.2.1; have hb := hp2m.2.2.2.1; rw [h2, h] at ha; omega,
                  hp1m.2.2.2.2.symm, h2 ▸ hp2m.2.2.2.2.symm, Or.inl ⟨Or.inr rfl, Or.inr (Prod.ext rfl h2.symm)⟩⟩
              · by_cases h3 : p1.2 = p2.1
                · exact ⟨p1.2, p1.1, p2.2, hp1m.2.2.1, hp1m.2.1, hp2m.2.2.1, hp1_ne, h3 ▸ hp2_ne,
                    fun h => by have ha := hp1m.2.2.2.1; have hb := hp2m.2.2.2.1; rw [h3, h] at ha; omega,
                    hp1m.2.2.2.2, h3 ▸ hp2m.2.2.2.2, Or.inl ⟨Or.inl rfl, Or.inl (Prod.ext h3.symm rfl)⟩⟩
                · have h4 : p1.2 = p2.2 := hdisj h1 h2 h3
                  exact ⟨p1.2, p1.1, p2.1, hp1m.2.2.1, hp1m.2.1, hp2m.2.1, hp1_ne, h4 ▸ hp2_ne.symm,
                    fun h => hp12 (Prod.ext h h4), hp1m.2.2.2.2, h4 ▸ hp2m.2.2.2.2.symm, Or.inl ⟨Or.inl rfl, Or.inr (Prod.ext rfl h4.symm)⟩⟩
          obtain ⟨r1, r0, r2, hr1R, hr0R, hr2R, h01, h12, h02, ha01, ha12, hp_eq⟩ := hshared
          have hsub3 : ({r0, r1, r2} : Finset (Fin 14)) ⊆ R0 := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have h3card : ({r0, r1, r2} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
          have hrem1 : (R0 \ {r0, r1, r2}).card = 1 := by rw [Finset.card_sdiff_of_subset hsub3, hR0_card, h3card]
          obtain ⟨r3, hr3_eq⟩ := Finset.card_eq_one.mp hrem1
          have hr3m := Finset.mem_sdiff.mp (hr3_eq ▸ by simp : r3 ∈ R0 \ {r0, r1, r2})
          have h03 : r0 ≠ r3 := fun h => hr3m.2 (by simp [h])
          have h13 : r1 ≠ r3 := fun h => hr3m.2 (by simp [h])
          have h23 : r2 ≠ r3 := fun h => hr3m.2 (by simp [h])
          have hReq' : ({r0, r1, r2, r3} : Finset (Fin 14)) = R0 := by
            have h4 : ({r0, r1, r2, r3} : Finset (Fin 14)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]), Finset.card_insert_of_notMem (by simp [h12, h13]),
                  Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
            exact Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | assumption | exact hr3m.1) (by rw [hR0_card, h4])
          refine ⟨r0, r1, r2, r3, hReq', h01, h02, h03, h12, h13, h23, ha01, ha12, ?_⟩
          intro a b ha hb hab
          have hm : (if a.1 < b.1 then (a, b) else (b, a)) ∈ eR0_pairs := by
            rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with hlt | hgt
            · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hlt, hab⟩
            · rw [if_neg (not_lt_of_gt hgt)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha, hgt, hab.symm⟩
          rw [heR_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hp_eq with ⟨hp1', hp2'⟩ | ⟨hp2', hp1'⟩ <;> rcases hm with hm | hm <;>
            split_ifs at hm <;> rcases hp1' with rfl | rfl <;> rcases hp2' with rfl | rfl <;>
            (have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm;
             first | exact Or.inl ⟨h1, h2⟩ | exact Or.inr (Or.inl ⟨h1, h2⟩)
                   | exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
                   | exact Or.inl ⟨h2, h1⟩ | exact Or.inr (Or.inl ⟨h2, h1⟩)
                   | exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)) | exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
        obtain ⟨r0, r1, r2, r3, hReq', h01', h02', h03', h12', h13', h23', ha01', ha12', hR_only⟩ := hex_p3
        obtain ⟨e, hc_e, hw_e, he10, he11, he12, he13⟩ := mkEquiv14 rot false r0 r1 r2 r3 hReq' h01' h02' h03' h12' h13' h23'
        -- Find w11 : Fin 5 (unique W-neighbor of 11), p10 : Fin 10 (2 W-neighbors of 10), p12 : Fin 10 (2 W-neighbors of 12)!
        have hW_deg_R : ∀ x : Fin 14, x ∈ ({10, 11, 12, 13} : Finset (Fin 14)) →
            (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card =
              if x = 10 ∨ x = 12 then 2 else if x = 11 then 1 else 3 := by
          intro x hx
          have hxR : e x ∈ R0 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> [rw [he10]; rw [he11]; rw [he12]; rw [he13]] <;> rw [← hReq'] <;> simp
          have htot : (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card + (R0.filter (G.Adj (e x))).card = 3 := by
            rw [← hdeg_f (e x)]
            have himg : ((Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).image (fun i : Fin 5 => e ⟨5 + i.1, by omega⟩)) ∪
                (R0.filter (G.Adj (e x))) = Finset.univ.filter (G.Adj (e x)) := by
              ext y; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨i, hi, rfl⟩ | ⟨_, hy⟩) <;> [exact hi.symm; exact hy]
              · intro hy; by_cases hyR : y ∈ R0
                · exact Or.inr ⟨hyR, hy⟩
                · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                  rcases Finset.mem_union.mp hyCW with hyC | hyW
                  · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i (e x) hxR hy.symm
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                    left; refine ⟨j - rot, ?_, ?_⟩
                    · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this; rw [this]; exact hy.symm
                    · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this; exact this
            rw [← himg, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
            · intro a b hab; have h := congrArg Fin.val (e.injective hab); dsimp at h; exact Fin.ext (by omega)
            · rw [Finset.disjoint_left]; intro y hy1 hy2
              simp only [Finset.mem_image, Finset.mem_filter] at hy1 hy2
              rcases hy1 with ⟨i, _, rfl⟩
              have := hw_e i; simp only [Bool.false_eq_true, ↓reduceIte] at this
              exact (Finset.mem_sdiff.mp hy2.1).2 (by rw [this]; simp [CW0])
          have hRdeg : (R0.filter (G.Adj (e x))).card = if x = 10 ∨ x = 12 then 1 else if x = 11 then 2 else 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · have : R0.filter (G.Adj (e 10)) = {r1} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_singleton, he10]
                exact ⟨fun ⟨hyR, hy⟩ => by rcases hR_only r0 y (hReq' ▸ by simp) hyR hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | exact absurd h h01' | exact absurd h h02',
                  fun h => h ▸ ⟨hReq' ▸ by simp, ha01'⟩⟩
              rw [this]; simp
            · have : R0.filter (G.Adj (e 11)) = {r0, r2} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, he11]
                exact ⟨fun ⟨hyR, hy⟩ => by rcases hR_only r1 y (hReq' ▸ by simp) hyR hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h h01'.symm | exact absurd h h12',
                  fun h => by rcases h with rfl | rfl <;> exact ⟨hReq' ▸ by simp, by first | exact ha01'.symm | exact ha12'⟩⟩
              rw [this, Finset.card_pair h02']; simp
            · have : R0.filter (G.Adj (e 12)) = {r1} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_singleton, he12]
                exact ⟨fun ⟨hyR, hy⟩ => by rcases hR_only r2 y (hReq' ▸ by simp) hyR hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | exact absurd h h02'.symm | exact absurd h h12'.symm,
                  fun h => h ▸ ⟨hReq' ▸ by simp, ha12'.symm⟩⟩
              rw [this]; simp
            · have : R0.filter (G.Adj (e 13)) = ∅ := by
                ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, he13]
                rintro ⟨hyR, hy⟩; rcases hR_only r3 y (hReq' ▸ by simp) hyR hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact h03' h.symm
                · exact h13' h.symm
                · exact h13' h.symm
                · exact h23' h.symm
              rw [this]; simp
          rw [hRdeg] at htot; split_ifs at htot ⊢ <;> omega
        obtain ⟨w11, hw11_eq⟩ := Finset.card_eq_one.mp (by simpa using hW_deg_R 11 (by simp))
        obtain ⟨i10a, i10b, hi10_ne, hi10_eq⟩ := Finset.card_eq_two.mp (by simpa using hW_deg_R 10 (by simp))
        obtain ⟨i12a, i12b, hi12_ne, hi12_eq⟩ := Finset.card_eq_two.mp (by simpa using hW_deg_R 12 (by simp))
        obtain ⟨p10, hp10⟩ := find_pairs5 ⟨5 + i10a.1, by omega⟩ ⟨5 + i10b.1, by omega⟩ (hmem5_fin14 i10a) (hmem5_fin14 i10b) (fun h => hi10_ne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        obtain ⟨p12, hp12⟩ := find_pairs5 ⟨5 + i12a.1, by omega⟩ ⟨5 + i12b.1, by omega⟩ (hmem5_fin14 i12a) (hmem5_fin14 i12b) (fun h => hi12_ne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        -- For every i : Fin 5, compute its exact number of R0 neighbors!
        have hW_deg_i : ∀ i : Fin 5,
            (if i = w11 then 1 else 0) +
            (if i = i10a ∨ i = i10b then 1 else 0) +
            (if i = i12a ∨ i = i12b then 1 else 0) +
            (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0) =
            if i = 0 ∨ i = 2 then 1 else 2 := by
          intro i
          have hR_i : (R0.filter (G.Adj (e ⟨5 + i.1, by omega⟩))).card = if i = 0 ∨ i = 2 then 1 else 2 := by
            have hwi := hw_e i; simp only [Bool.false_eq_true, ↓reduceIte] at hwi
            have hdegW_i : (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).card = if i = 0 ∨ i = 2 then 1 else 0 := by
              have hset : Finset.univ.filter (fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)) =
                  if i = 0 then {rot + 2} else if i = 2 then {rot} else ∅ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hj
                  have hne : j ≠ rot + i ∧ j ≠ (rot + i) + 1 ∧ j ≠ (rot + i) - 1 := by
                    refine ⟨fun h => G.ne_of_adj hj (by rw [h]), fun h => hw0_noadj (rot + i) (h ▸ hj), fun h => ?_⟩
                    have h1 := hw0_noadj ((rot + i) - 1); simp at h1; exact h1 (h ▸ hj).symm
                  have h23 : j = (rot + i) + 2 ∨ j = (rot + i) - 2 := fin5_cases_2 (rot + i) j hne
                  rcases h23 with rfl | rfl
                  · have hEW : rot + i ∈ EW0 := by simp [EW0, hj]
                    rw [hEW_eq, Finset.mem_singleton] at hEW
                    have hi0 : i = 0 := add_left_cancel (hEW.trans (add_zero rot).symm)
                    subst hi0; simp
                  · have hEW : rot + i - 2 ∈ EW0 := by simp [EW0]; exact hj.symm
                    rw [hEW_eq, Finset.mem_singleton] at hEW
                    have hi2 : i = 2 := by
                      have : rot + i = rot + 2 := by
                        calc rot + i = (rot + i - 2) + 2 := (fin5_sub2_add2 (rot + i)).symm
                          _ = rot + 2 := by rw [hEW]
                      exact add_left_cancel this
                    subst hi2; simp [show (2 : Fin 5) ≠ 0 by decide, fin5_add2_sub2 rot]
                · intro hj
                  by_cases hi0 : i = 0
                  · subst hi0; simp at hj; subst hj; simpa using hrot_adj
                  · by_cases hi2 : i = 2
                    · subst hi2; simp [hi0] at hj; subst hj; exact hrot_adj.symm
                    · simp [hi0, hi2] at hj
              rw [hset]; by_cases h1 : i = 0 <;> by_cases h2 : i = 2 <;> simp [h1, h2]
            -- Total deg 3 = 1 (in C0) + hdegW_i + |R0-nbrs|
            have htot : (R0.filter (G.Adj (w0 (rot + i)))).card + (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).card + 1 = 3 := by
              rw [← hdeg_f (w0 (rot + i))]
              have hpart : Finset.univ.filter (G.Adj (w0 (rot + i))) =
                  insert (c0 (rot + i)) ((R0.filter (G.Adj (w0 (rot + i)))) ∪
                    ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0)) := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                constructor
                · intro hy
                  by_cases hyR : y ∈ R0
                  · exact Or.inr (Or.inl ⟨hyR, hy⟩)
                  · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                    rcases Finset.mem_union.mp hyCW with hyC | hyW
                    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyC
                      have : w0 (rot + i) ∈ ({c0 (j + 1), c0 (j - 1), w0 j} : Finset (Fin 14)) := hc0_nbrs j ▸ (by simp [hy.symm])
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with h | h | h
                      · exact absurd h (hcw0_disj _ _)
                      · exact absurd h (hcw0_disj _ _)
                      · left; rw [hw0_inj h]
                    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                      exact Or.inr (Or.inr ⟨j, hy, rfl⟩)
                · rintro (rfl | ⟨_, hy⟩ | ⟨j, hy, rfl⟩)
                  · exact (hcw0_adj _).symm
                  · exact hy
                  · exact hy
              have hnotmem : c0 (rot + i) ∉ (R0.filter (G.Adj (w0 (rot + i)))) ∪
                  ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0) := by
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
                exact ⟨fun h => (Finset.mem_sdiff.mp h.1).2 (by simp [CW0]), fun ⟨j, _, h⟩ => hcw0_disj j _ h⟩
              have hdisj : Disjoint (R0.filter (G.Adj (w0 (rot + i))))
                  ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0) := by
                rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2
                rcases hy2 with ⟨j, _, rfl⟩; exact (Finset.mem_sdiff.mp hy1.1).2 (by simp [CW0])
              rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
                  Finset.card_image_of_injective _ hw0_inj]
            rw [hwi]; rw [hdegW_i] at htot; split_ifs at htot ⊢ <;> omega
          -- Rewrite R0.filter using R0 = {e 10, e 11, e 12, e 13}!
          have hR_sum : (R0.filter (G.Adj (e ⟨5 + i.1, by omega⟩))).card =
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 10) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 11) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 12) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0) := by
            rw [← hReq', ← he10, ← he11, ← he12, ← he13, Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [Finset.sum_insert (by simp [he10, he11, he12, he13, h01', h02', h03']),
                Finset.sum_insert (by simp [he11, he12, he13, h12', h13']),
                Finset.sum_insert (by simp [he12, he13, h23']), Finset.sum_singleton]; omega
          have hi11 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 11) ↔ i = w11 := by
            have := congrArg (i ∈ ·) hw11_eq; simpa using this
          have hi10 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 10) ↔ i = i10a ∨ i = i10b := by
            have := congrArg (i ∈ ·) hi10_eq; simpa using this
          have hi12 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 12) ↔ i = i12a ∨ i = i12b := by
            have := congrArg (i ∈ ·) hi12_eq; simpa using this
          rw [hR_sum] at hR_i; simp only [hi11, hi10, hi12] at hR_i; omega
        have hneed_eq : ∀ i : Fin 5, needC2 w11 p10 p12 i = if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0 := by
          intro i
          have hpair_cnt : ∀ (p : Fin 10) (a b : Fin 5), a ≠ b →
              (pairs5 p = (⟨5 + a.1, by omega⟩, ⟨5 + b.1, by omega⟩) ∨ pairs5 p = (⟨5 + b.1, by omega⟩, ⟨5 + a.1, by omega⟩)) →
              ((if (pairs5 p).1 == (⟨5 + i.1, by omega⟩ : Fin 14) then (1 : Int) else 0) +
               (if (pairs5 p).2 == (⟨5 + i.1, by omega⟩ : Fin 14) then 1 else 0)) =
              if i = a ∨ i = b then 1 else 0 := by
            intro p a b hab hp'
            have hab_v : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            rcases hp' with h | h <;> rw [h] <;>
            · by_cases ha : i = a <;> by_cases hb : i = b
              · exact absurd (ha.symm.trans hb) hab
              · simp [ha, hb, hab_v, hab_v.symm]
              · simp [ha, hb, hab_v, hab_v.symm]
              · have hne1 : a.1 ≠ i.1 := fun h => ha (Fin.ext h.symm)
                have hne2 : b.1 ≠ i.1 := fun h => hb (Fin.ext h.symm)
                simp [ha, hb, hne1, hne2]
          unfold needC2; dsimp only
          rw [hpair_cnt p10 i10a i10b hi10_ne hp10, hpair_cnt p12 i12a i12b hi12_ne hp12]
          have hwi := hW_deg_i i
          have hbase_eq : (match i.1 with | 0 => (1 : Int) | 1 => 2 | 2 => 1 | 3 => 2 | _ => 2) =
              if i = 0 ∨ i = 2 then 1 else 2 := by fin_cases i <;> decide
          rw [hbase_eq]
          have h11 : (if (i == w11) = true then (1 : Int) else 0) = if i = w11 then 1 else 0 := by simp
          rw [h11]
          split_ifs at hwi ⊢ <;> omega
        have hvalid : validC2 w11 p10 p12 = true := by
          unfold validC2; rw [List.all_eq_true]; intro i _
          rw [hneed_eq i]; split_ifs <;> decide
        have hlen21 : (edgesC2 w11 p10 p12).length = 21 := edgesC2_len w11 p10 p12 hvalid
        have hnd21 : ((edgesC2 w11 p10 p12).map fun q => s(q.1, q.2)).Nodup := edgesC2_nodup w11 p10 p12 hvalid
        apply hfinish_list e (edgesC2 w11 p10 p12) (certC2 w11 p10 p12) hlen21 _ (all_c2_ok w11 p10 p12 hvalid)
        apply hiff_of_21 e (edgesC2 w11 p10 p12) _ hnd21 hlen21
        have hw11_adj : G.Adj (e ⟨5 + w11.1, by omega⟩) (e 11) :=
          (Finset.mem_filter.mp (show w11 ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 11)) by rw [hw11_eq]; simp)).2
        have hi10a_adj : G.Adj (e ⟨5 + i10a.1, by omega⟩) (e 10) :=
          (Finset.mem_filter.mp (show i10a ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 10)) by rw [hi10_eq]; simp)).2
        have hi10b_adj : G.Adj (e ⟨5 + i10b.1, by omega⟩) (e 10) :=
          (Finset.mem_filter.mp (show i10b ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 10)) by rw [hi10_eq]; simp)).2
        have hi12a_adj : G.Adj (e ⟨5 + i12a.1, by omega⟩) (e 12) :=
          (Finset.mem_filter.mp (show i12a ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 12)) by rw [hi12_eq]; simp)).2
        have hi12b_adj : G.Adj (e ⟨5 + i12b.1, by omega⟩) (e 12) :=
          (Finset.mem_filter.mp (show i12b ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 12)) by rw [hi12_eq]; simp)).2
        intro pr hpr
        simp only [edgesC2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filterMap] at hpr
        rcases hpr with (h | h) | h
        · exact hbase10_ok rot false e hc_e hw_e pr h
        · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h5 := hw_e 0; have h7 := hw_e 2; simp at h5 h7; rw [h5, h7]; exact hrot_adj
          · rw [he10, he11]; exact ha01'
          · rw [he11, he12]; exact ha12'
          · exact hw11_adj
          · rcases hp10 with h | h <;> rw [h] <;> dsimp only <;> [exact hi10a_adj; exact hi10b_adj]
          · rcases hp10 with h | h <;> rw [h] <;> dsimp only <;> [exact hi10b_adj; exact hi10a_adj]
          · rcases hp12 with h | h <;> rw [h] <;> dsimp only <;> [exact hi12a_adj; exact hi12b_adj]
          · rcases hp12 with h | h <;> rw [h] <;> dsimp only <;> [exact hi12b_adj; exact hi12a_adj]
        · rcases h with ⟨w, ⟨i, _, hi⟩, rfl⟩
          rw [hneed_eq i] at hi
          by_cases hadj : G.Adj (e ⟨5 + i.1, by omega⟩) (e 13)
          · simp only [hadj, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hi
            dsimp only; rw [← hi]; exact hadj
          · simp [hadj] at hi
    · -- Case 3: |E(W0)| = 2, |E(R0)| = 3 (tree on 4 vertices: either K1,3 [impossible!] or P4 [Case 3b]!)
      have hEW2 : EW0.card = 2 := by omega
      have heR3 : eR0_pairs.card = 3 := by omega
      -- First check if some vertex r0 ∈ R0 has deg 3 inside R0 (Case 3a: K1,3 -> pigeonhole contradiction 6 > 5!)
      by_cases hstar : ∃ r0 ∈ R0, (R0.filter (G.Adj r0)).card = 3
      · exfalso
        obtain ⟨r0, hr0R, hr0_deg3⟩ := hstar
        obtain ⟨r1, r2, r3, h12, h13, h23, hNr0⟩ := Finset.card_eq_three.mp hr0_deg3
        have hr1m := Finset.mem_filter.mp (hNr0 ▸ by simp : r1 ∈ R0.filter (G.Adj r0))
        have hr2m := Finset.mem_filter.mp (hNr0 ▸ by simp : r2 ∈ R0.filter (G.Adj r0))
        have hr3m := Finset.mem_filter.mp (hNr0 ▸ by simp : r3 ∈ R0.filter (G.Adj r0))
        -- Each of r1, r2, r3 has 2 neighbors in W0 (since R0 is triangle-free so r1,r2,r3 have no edges among themselves!)
        have hW2 : ∀ r ∈ ({r1, r2, r3} : Finset (Fin 14)), (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r).card = 2 := by
          intro r hr
          have hrR : r ∈ R0 := by simp at hr; rcases hr with rfl | rfl | rfl <;> [exact hr1m.1; exact hr2m.1; exact hr3m.1]
          have hr_adj0 : G.Adj r0 r := by simp at hr; rcases hr with rfl | rfl | rfl <;> [exact hr1m.2; exact hr2m.2; exact hr3m.2]
          have hnoR_other : ∀ y ∈ R0, G.Adj r y → y = r0 := by
            intro y hy hyadj
            by_contra hyne
            have hy_in : y ∈ R0.filter (G.Adj r0) := by
              have h4 : (insert r0 (R0.filter (G.Adj r0))).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [G.loopless]), hr0_deg3]
              have heqR : insert r0 (R0.filter (G.Adj r0)) = R0 :=
                Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | hz' <;> [exact hr0R; exact hz'.1]) (by rw [hR0_card, h4])
              have : y ∈ insert r0 (R0.filter (G.Adj r0)) := heqR.symm ▸ hy
              exact (Finset.mem_insert.mp this).resolve_left hyne
            exact hno3 r0 r y hr_adj0 hyadj (Finset.mem_filter.mp hy_in).2.symm
          have heq : (Finset.univ.filter (G.Adj r)).erase r0 =
              (Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r).image w0 := by
            ext y; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hyne, hyadj⟩
              by_cases hyR : y ∈ R0
              · exact absurd (hnoR_other y hyR hyadj) hyne
              · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                rcases Finset.mem_union.mp hyCW with hyC | hyW
                · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i r hrR hyadj.symm
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyW; exact ⟨i, hyadj.symm, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨fun h => (Finset.mem_sdiff.mp hr0R).2 (by rw [← h]; simp [CW0]), hi.symm⟩
          have hr0in : r0 ∈ Finset.univ.filter (G.Adj r) := by simp [hr_adj0.symm]
          have hc2 : ((Finset.univ.filter (G.Adj r)).erase r0).card = 2 := by
            have := Finset.card_erase_add_one hr0in; rw [hdeg_f r] at this; omega
          rw [heq, Finset.card_image_of_injective _ hw0_inj] at hc2; exact hc2
        -- Their 3 neighbor sets in Fin 5 are pairwise disjoint (else 4-cycle r0-r_a-w_i-r_b-r0!), giving 2+2+2 = 6 <= 5!
        let S1 := Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r1
        let S2 := Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r2
        let S3 := Finset.univ.filter fun i : Fin 5 => G.Adj (w0 i) r3
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [S1, S2, Finset.mem_filter] at h1 h2
          exact hno4 r0 r1 (w0 i) r2 (fun h => (Finset.mem_sdiff.mp hr0R).2 (by rw [h]; simp [CW0])) h12 hr1m.2 h1.2.symm h2.2 hr2m.2.symm
        have hd13 : Disjoint S1 S3 := by
          rw [Finset.disjoint_left]; intro i h1 h3; simp only [S1, S3, Finset.mem_filter] at h1 h3
          exact hno4 r0 r1 (w0 i) r3 (fun h => (Finset.mem_sdiff.mp hr0R).2 (by rw [h]; simp [CW0])) h13 hr1m.2 h1.2.symm h3.2 hr3m.2.symm
        have hd23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]; intro i h2 h3; simp only [S2, S3, Finset.mem_filter] at h2 h3
          exact hno4 r0 r2 (w0 i) r3 (fun h => (Finset.mem_sdiff.mp hr0R).2 (by rw [h]; simp [CW0])) h23 hr2m.2 h2.2.symm h3.2 hr3m.2.symm
        have hcard6 : (S1 ∪ S2 ∪ S3).card = 6 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
              Finset.card_union_of_disjoint hd12, hW2 r1 (by simp), hW2 r2 (by simp), hW2 r3 (by simp)]
        have hle5 : (S1 ∪ S2 ∪ S3).card ≤ 5 := (Finset.card_le_univ _).trans (by decide)
        omega
      · -- Case 3b: no vertex of R0 has deg 3 in R0, so R0 induces P4 = (r0, r1, r2, r3)!
        push Not at hstar
        -- Every vertex of R0 has deg in {1, 2}, sum of degrees = 6, so two vertices (r1, r2) have deg 2 and two (r0, r3) have deg 1!
        have hR_sum6 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card = 6 := by
          have h1 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card =
              (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2).card := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := R0)]
            · refine Finset.sum_congr rfl fun r hr => ?_
              rw [← Finset.card_eq_sum_ones]
              refine Finset.card_bij (fun y _ => (r, y)) (fun y hy => by simp_all) (fun _ _ _ _ h => congrArg Prod.snd h)
                (fun p hp => by simp only [Finset.mem_filter] at hp; exact ⟨p.2, by simp [hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2], Prod.ext hp.2.symm rfl⟩)
            · intro p hp; simp only [Finset.mem_filter] at hp; exact hp.2.1
          rw [h1]
          have hpart : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ G.Adj p.1 p.2) =
              eR0_pairs ∪ (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2) := by
            ext ⟨a, b⟩; simp only [eR0_pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨ha, hb, hab⟩
              rcases Nat.lt_or_gt_of_ne (fun h => G.ne_of_adj hab (Fin.ext h)) with h | h <;> [exact Or.inl ⟨ha, hb, h, hab⟩; exact Or.inr ⟨ha, hb, h, hab⟩]
            · rintro (⟨ha, hb, _, hab⟩ | ⟨ha, hb, _, hab⟩) <;> exact ⟨ha, hb, hab⟩
          rw [hpart, Finset.card_union_of_disjoint]
          · have hsym_c : (Finset.univ.filter fun p : Fin 14 × Fin 14 => p.1 ∈ R0 ∧ p.2 ∈ R0 ∧ p.2.1 < p.1.1 ∧ G.Adj p.1 p.2).card = eR0_pairs.card := by
              refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by simp_all [eR0_pairs, SimpleGraph.adj_comm])
                (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
                (fun p hp => by simp only [eR0_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.symm⟩, rfl⟩)
            rw [hsym_c, heR3]
          · rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [eR0_pairs, Finset.mem_filter] at hp1 hp2; omega
        have hdeg_le2 : ∀ r ∈ R0, (R0.filter (G.Adj r)).card ≤ 2 := by
          intro r hr
          have hle3 : (R0.filter (G.Adj r)).card ≤ 3 := by
            calc _ ≤ (Finset.univ.filter (G.Adj r)).card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
              _ = 3 := hdeg_f r
          have hne3 := hstar r hr; omega
        have hex_deg2 : ∃ r1 ∈ R0, (R0.filter (G.Adj r1)).card = 2 := by
          by_contra hall; push Not at hall
          have hle4 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card ≤ ∑ _r ∈ R0, 1 :=
            Finset.sum_le_sum fun r hr => by have := hdeg_le2 r hr; have := hall r hr; omega
          simp [hR0_card] at hle4; omega
        obtain ⟨r1, hr1R, hr1_d2⟩ := hex_deg2
        obtain ⟨r0, r2, hr02, hNr1⟩ := Finset.card_eq_two.mp hr1_d2
        have hr0m := Finset.mem_filter.mp (hNr1 ▸ by simp : r0 ∈ R0.filter (G.Adj r1))
        have hr2m := Finset.mem_filter.mp (hNr1 ▸ by simp : r2 ∈ R0.filter (G.Adj r1))
        have h01 : r0 ≠ r1 := (G.ne_of_adj hr0m.2).symm
        have h12 : r1 ≠ r2 := G.ne_of_adj hr2m.2
        have hsub3 : ({r0, r1, r2} : Finset (Fin 14)) ⊆ R0 := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> [exact hr0m.1; exact hr1R; exact hr2m.1]
        have h3card : ({r0, r1, r2} : Finset (Fin 14)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, hr02]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        have hrem1 : (R0 \ {r0, r1, r2}).card = 1 := by rw [Finset.card_sdiff_of_subset hsub3, hR0_card, h3card]
        obtain ⟨r3, hr3_eq⟩ := Finset.card_eq_one.mp hrem1
        have hr3m := Finset.mem_sdiff.mp (hr3_eq ▸ by simp : r3 ∈ R0 \ {r0, r1, r2})
        have h03 : r0 ≠ r3 := fun h => hr3m.2 (by simp [h])
        have h13 : r1 ≠ r3 := fun h => hr3m.2 (by simp [h])
        have h23 : r2 ≠ r3 := fun h => hr3m.2 (by simp [h])
        have hReq0 : ({r0, r1, r2, r3} : Finset (Fin 14)) = R0 := by
          have h4 : ({r0, r1, r2, r3} : Finset (Fin 14)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, hr02, h03]), Finset.card_insert_of_notMem (by simp [h12, h13]),
                Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
          exact Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact hr0m.1 | exact hr1R | exact hr2m.1 | exact hr3m.1) (by rw [hR0_card, h4])
        -- r3 cannot be adjacent to r1 (r1's only R0 neighbors are r0, r2), and r0, r2 cannot be adjacent (triangle!),
        -- and total edges = 3 -> r3 MUST be adjacent to EITHER r0 OR r2 (and not both, else C4!)!
        have hno02 : ¬ G.Adj r0 r2 := fun h => hno3 r1 r0 r2 hr0m.2 h hr2m.2.symm
        have hno13 : ¬ G.Adj r1 r3 := fun h => by
          have : r3 ∈ ({r0, r2} : Finset (Fin 14)) := hNr1 ▸ (by simp [hr3m.1, h])
          simp [h03.symm, h23.symm] at this
        have h3_adj : G.Adj r2 r3 ∨ G.Adj r0 r3 := by
          by_contra hneither; push Not at hneither
          have hsum_le4 : ∑ r ∈ R0, (R0.filter (G.Adj r)).card ≤ 4 := by
            have hsum_eq : ∑ r ∈ R0, (R0.filter (G.Adj r)).card =
                (R0.filter (G.Adj r0)).card + (R0.filter (G.Adj r1)).card +
                (R0.filter (G.Adj r2)).card + (R0.filter (G.Adj r3)).card := by
              nth_rw 1 [← hReq0]
              rw [Finset.sum_insert (by simp [h01, hr02, h03]),
                  Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
              omega
            have h0le : (R0.filter (G.Adj r0)).card ≤ 1 := by
              have : R0.filter (G.Adj r0) ⊆ {r1} := by
                intro y hy; simp only [Finset.mem_filter] at hy; rw [← hReq0] at hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                rcases hy.1 with rfl | rfl | rfl | rfl
                · exact absurd rfl (G.ne_of_adj hy.2)
                · rfl
                · exact absurd hy.2 hno02
                · exact absurd hy.2 hneither.2
              exact (Finset.card_le_card this).trans (by simp)
            have h2le : (R0.filter (G.Adj r2)).card ≤ 1 := by
              have : R0.filter (G.Adj r2) ⊆ {r1} := by
                intro y hy; simp only [Finset.mem_filter] at hy; rw [← hReq0] at hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                rcases hy.1 with rfl | rfl | rfl | rfl
                · exact absurd hy.2.symm hno02
                · rfl
                · exact absurd rfl (G.ne_of_adj hy.2)
                · exact absurd hy.2 hneither.1
              exact (Finset.card_le_card this).trans (by simp)
            have h3le : (R0.filter (G.Adj r3)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro y hy; simp only [Finset.mem_filter] at hy; rw [← hReq0] at hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy.1 with rfl | rfl | rfl | rfl
              · exact hneither.2 hy.2.symm
              · exact hno13 hy.2.symm
              · exact hneither.1 hy.2.symm
              · exact G.ne_of_adj hy.2 rfl
            omega
          omega
        -- Canonicalize P4 to (p0, p1, p2, p3) with p0~p1~p2~p3 and NO other edges in R0!
        have hex_P4 : ∃ p0 p1 p2 p3 : Fin 14, ({p0, p1, p2, p3} : Finset (Fin 14)) = R0 ∧
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
            G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧
            ¬ G.Adj p0 p2 ∧ ¬ G.Adj p0 p3 ∧ ¬ G.Adj p1 p3 := by
          rcases h3_adj with h23a | h03a
          · have hno03 : ¬ G.Adj r0 r3 := fun h => hno4 r0 r1 r2 r3 hr02 h13 hr0m.2.symm hr2m.2 h23a h.symm
            exact ⟨r0, r1, r2, r3, hReq0, h01, hr02, h03, h12, h13, h23, hr0m.2.symm, hr2m.2, h23a, hno02, hno03, hno13⟩
          · have hno23 : ¬ G.Adj r2 r3 := fun h => hno4 r0 r1 r2 r3 hr02 h13 hr0m.2.symm hr2m.2 h h03a.symm
            exact ⟨r2, r1, r0, r3, by rw [← hReq0]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h], h12.symm, hr02.symm, h23, h01.symm, h13, h03, hr2m.2.symm, hr0m.2, h03a, fun h => hno02 h.symm, hno23, hno13⟩
        obtain ⟨p0, p1, p2, p3, hReq', hp01, hp02, hp03, hp12, hp13, hp23, ha01, ha12, ha23, hna02, hna03, hna13⟩ := hex_P4
        -- Canonicalize EW0 (size 2 subset of Fin 5) via (rot, rev, mode):
        -- Either adjacent pentagram edges (mode=false: {0, 2}) or disjoint pentagram edges (mode=true: {0, 4} = (5,7),(9,6))!
        obtain ⟨k1, k2, hk12, hEW_eq⟩ := Finset.card_eq_two.mp hEW2
        have hex_mode : ∃ (rot : Fin 5) (mode : Bool),
            (∀ j : Fin 5, (rot + j) ∈ EW0 ↔ if !mode then (j = 0 ∨ j = 2) else (j = 0 ∨ j = 4)) := by
          have hfin5 : ∀ a b : Fin 5, a ≠ b →
              ∃ (rot : Fin 5) (mode : Bool),
                ∀ j : Fin 5, (rot + j = a ∨ rot + j = b) ↔ if !mode then (j = 0 ∨ j = 2) else (j = 0 ∨ j = 4) := by
            decide
          obtain ⟨rot, mode, hrm⟩ := hfin5 k1 k2 hk12
          refine ⟨rot, mode, fun j => ?_⟩
          rw [hEW_eq, Finset.mem_insert, Finset.mem_singleton]
          exact hrm j
        obtain ⟨rot, mode, hEW_iff⟩ := hex_mode
        obtain ⟨e, hc_e, hw_e, he10, he11, he12, he13⟩ := mkEquiv14 rot false p0 p1 p2 p3 hReq' hp01 hp02 hp03 hp12 hp13 hp23
        -- Find w11 : Fin 5, w12 : Fin 5, p10 : Fin 10!
        have hW_deg_R : ∀ x : Fin 14, x ∈ ({10, 11, 12, 13} : Finset (Fin 14)) →
            (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card =
              if x = 10 ∨ x = 13 then 2 else 1 := by
          intro x hx
          have hxR : e x ∈ R0 := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> [rw [he10]; rw [he11]; rw [he12]; rw [he13]] <;> rw [← hReq'] <;> simp
          have htot : (Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).card + (R0.filter (G.Adj (e x))).card = 3 := by
            rw [← hdeg_f (e x)]
            have himg : ((Finset.univ.filter fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e x)).image (fun i : Fin 5 => e ⟨5 + i.1, by omega⟩)) ∪
                (R0.filter (G.Adj (e x))) = Finset.univ.filter (G.Adj (e x)) := by
              ext y; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨i, hi, rfl⟩ | ⟨_, hy⟩) <;> [exact hi.symm; exact hy]
              · intro hy; by_cases hyR : y ∈ R0
                · exact Or.inr ⟨hyR, hy⟩
                · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                  rcases Finset.mem_union.mp hyCW with hyC | hyW
                  · exfalso; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC; exact hno_C_R i (e x) hxR hy.symm
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW
                    left; refine ⟨j - rot, ?_, ?_⟩
                    · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this; rw [this]; exact hy.symm
                    · have := hw_e (j - rot); simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel] at this; exact this
            rw [← himg, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
            · intro a b hab; have h := congrArg Fin.val (e.injective hab); dsimp at h; exact Fin.ext (by omega)
            · rw [Finset.disjoint_left]; intro y hy1 hy2
              simp only [Finset.mem_image, Finset.mem_filter] at hy1 hy2
              rcases hy1 with ⟨i, _, rfl⟩
              have := hw_e i; simp only [Bool.false_eq_true, ↓reduceIte] at this
              exact (Finset.mem_sdiff.mp hy2.1).2 (by rw [this]; simp [CW0])
          have hRdeg : (R0.filter (G.Adj (e x))).card = if x = 10 ∨ x = 13 then 1 else 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · have : R0.filter (G.Adj (e 10)) = {p1} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_singleton, he10, ← hReq', Finset.mem_insert]
                exact ⟨fun ⟨hy, hadj⟩ => by rcases hy with rfl | rfl | rfl | rfl <;> first | exact absurd rfl (G.ne_of_adj hadj) | rfl | exact absurd hadj hna02 | exact absurd hadj hna03,
                  fun h => by subst h; exact ⟨by simp, ha01⟩⟩
              rw [this]; simp
            · have : R0.filter (G.Adj (e 11)) = {p0, p2} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, he11, ← hReq']
                exact ⟨fun ⟨hy, hadj⟩ => by rcases hy with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact absurd rfl (G.ne_of_adj hadj) | exact Or.inr rfl | exact absurd hadj hna13,
                  fun h => by rcases h with rfl | rfl <;> exact ⟨by simp, by first | exact ha01.symm | exact ha12⟩⟩
              rw [this, Finset.card_pair hp02]; simp
            · have : R0.filter (G.Adj (e 12)) = {p1, p3} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, he12, ← hReq']
                exact ⟨fun ⟨hy, hadj⟩ => by rcases hy with rfl | rfl | rfl | rfl <;> first | exact absurd hadj.symm hna02 | exact Or.inl rfl | exact absurd rfl (G.ne_of_adj hadj) | exact Or.inr rfl,
                  fun h => by rcases h with rfl | rfl <;> exact ⟨by simp, by first | exact ha12.symm | exact ha23⟩⟩
              rw [this, Finset.card_pair hp13]; simp
            · have : R0.filter (G.Adj (e 13)) = {p2} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_singleton, he13, ← hReq', Finset.mem_insert]
                exact ⟨fun ⟨hy, hadj⟩ => by rcases hy with rfl | rfl | rfl | rfl <;> first | exact absurd hadj.symm hna03 | exact absurd hadj.symm hna13 | rfl | exact absurd rfl (G.ne_of_adj hadj),
                  fun h => by subst h; exact ⟨by simp, ha23.symm⟩⟩
              rw [this]; simp
          rw [hRdeg] at htot; split_ifs at htot ⊢ <;> omega
        obtain ⟨w11, hw11_eq⟩ := Finset.card_eq_one.mp (by simpa using hW_deg_R 11 (by simp))
        obtain ⟨w12, hw12_eq⟩ := Finset.card_eq_one.mp (by simpa using hW_deg_R 12 (by simp))
        obtain ⟨i10a, i10b, hi10_ne, hi10_eq⟩ := Finset.card_eq_two.mp (by simpa using hW_deg_R 10 (by simp))
        obtain ⟨p10, hp10⟩ := find_pairs5 ⟨5 + i10a.1, by omega⟩ ⟨5 + i10b.1, by omega⟩ (hmem5_fin14 i10a) (hmem5_fin14 i10b) (fun h => hi10_ne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        -- For every i : Fin 5, compute needC3 mode w11 w12 p10 i = if G.Adj (e (5+i)) (e 13) then 1 else 0!
        have hW_deg_i : ∀ i : Fin 5,
            (if i = w11 then 1 else 0) + (if i = w12 then 1 else 0) +
            (if i = i10a ∨ i = i10b then 1 else 0) +
            (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0) =
            if !mode then (match i.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | _ => 1)
            else (match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 1) := by
          intro i
          have hwi := hw_e i; simp only [Bool.false_eq_true, ↓reduceIte] at hwi
          have hdegW_i : (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).card =
              (if rot + i ∈ EW0 then 1 else 0) + (if rot + (i - 2) ∈ EW0 then 1 else 0) := by
            have hset : Finset.univ.filter (fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)) =
                (if rot + i ∈ EW0 then {rot + i + 2} else ∅) ∪ (if rot + (i - 2) ∈ EW0 then {rot + (i - 2)} else ∅) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              constructor
              · intro hj
                have hne : j ≠ rot + i ∧ j ≠ (rot + i) + 1 ∧ j ≠ (rot + i) - 1 := by
                  refine ⟨fun h => G.ne_of_adj hj (by rw [h]), fun h => hw0_noadj (rot + i) (h ▸ hj), fun h => ?_⟩
                  have h1 := hw0_noadj ((rot + i) - 1); simp at h1; exact h1 (h ▸ hj).symm
                have h23 : j = rot + i + 2 ∨ j = rot + (i - 2) := by
                  have h' : j = (rot + i) + 2 ∨ j = (rot + i) - 2 := fin5_cases_2 (rot + i) j hne
                  rcases h' with h | h <;> [exact Or.inl h; exact Or.inr (h.trans (fin5_add_sub2 rot i))]
                rcases h23 with rfl | rfl
                · left
                  have hEW_m : rot + i ∈ EW0 := by simp [EW0, hj]
                  simp [hEW_m]
                · right
                  have hEW_m : rot + (i - 2) ∈ EW0 := by simp [EW0]; rw [fin5_add_sub2_add2 rot i]; exact hj.symm
                  simp [hEW_m]
              · rintro (h | h) <;> split_ifs at h with hEW <;> simp at h
                · subst h; exact (Finset.mem_filter.mp hEW).2
                · subst h; have h1 := (Finset.mem_filter.mp hEW).2; rw [fin5_add_sub2_add2 rot i] at h1; exact h1.symm
            rw [hset, Finset.card_union_of_disjoint]
            · have hc1 : (if rot + i ∈ EW0 then ({rot + i + 2} : Finset (Fin 5)) else ∅).card = if rot + i ∈ EW0 then 1 else 0 := by split_ifs <;> simp
              have hc2 : (if rot + (i - 2) ∈ EW0 then ({rot + (i - 2)} : Finset (Fin 5)) else ∅).card = if rot + (i - 2) ∈ EW0 then 1 else 0 := by split_ifs <;> simp
              rw [hc1, hc2]
            · rw [Finset.disjoint_left]; intro j h1 h2; split_ifs at h1 <;> split_ifs at h2 <;> simp at h1 h2
              exact fin5_add_add2_ne rot i (h1.symm.trans h2)
          have htot : (R0.filter (G.Adj (w0 (rot + i)))).card + (Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).card + 1 = 3 := by
            rw [← hdeg_f (w0 (rot + i))]
            have hpart : Finset.univ.filter (G.Adj (w0 (rot + i))) =
                insert (c0 (rot + i)) ((R0.filter (G.Adj (w0 (rot + i)))) ∪
                  ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0)) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
              constructor
              · intro hy; by_cases hyR : y ∈ R0
                · exact Or.inr (Or.inl ⟨hyR, hy⟩)
                · have hyCW : y ∈ CW0 := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
                  rcases Finset.mem_union.mp hyCW with hyC | hyW
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyC
                    have : w0 (rot + i) ∈ ({c0 (j + 1), c0 (j - 1), w0 j} : Finset (Fin 14)) := hc0_nbrs j ▸ (by simp [hy.symm])
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h | h <;> first | exact absurd h (hcw0_disj _ _) | (left; rw [hw0_inj h])
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyW; exact Or.inr (Or.inr ⟨j, hy, rfl⟩)
              · rintro (rfl | ⟨_, hy⟩ | ⟨j, hy, rfl⟩) <;> first | exact (hcw0_adj _).symm | exact hy
            have hnotmem : c0 (rot + i) ∉ (R0.filter (G.Adj (w0 (rot + i)))) ∪
                ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0) := by
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
              exact ⟨fun h => (Finset.mem_sdiff.mp h.1).2 (by simp [CW0]), fun ⟨j, _, h⟩ => hcw0_disj j _ h⟩
            have hdisj : Disjoint (R0.filter (G.Adj (w0 (rot + i))))
                ((Finset.univ.filter fun j : Fin 5 => G.Adj (w0 (rot + i)) (w0 j)).image w0) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2
              rcases hy2 with ⟨j, _, rfl⟩; exact (Finset.mem_sdiff.mp hy1.1).2 (by simp [CW0])
            rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ hw0_inj]
          have hR_sum : (R0.filter (G.Adj (e ⟨5 + i.1, by omega⟩))).card =
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 10) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 11) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 12) then 1 else 0) +
              (if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0) := by
            rw [← hReq', ← he10, ← he11, ← he12, ← he13, Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [Finset.sum_insert (by simp [he10, he11, he12, he13, hp01, hp02, hp03]),
                Finset.sum_insert (by simp [he11, he12, he13, hp12, hp13]),
                Finset.sum_insert (by simp [he12, he13, hp23]), Finset.sum_singleton]; omega
          have hi11 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 11) ↔ i = w11 := by have := congrArg (i ∈ ·) hw11_eq; simpa using this
          have hi12 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 12) ↔ i = w12 := by have := congrArg (i ∈ ·) hw12_eq; simpa using this
          have hi10 : G.Adj (e ⟨5 + i.1, by omega⟩) (e 10) ↔ i = i10a ∨ i = i10b := by have := congrArg (i ∈ ·) hi10_eq; simpa using this
          rw [hdegW_i, ← hwi, hR_sum] at htot
          simp only [hi11, hi12, hi10, hEW_iff i, hEW_iff (i - 2)] at htot
          have hmc := fin5_mode_cnt mode i
          cases mode <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at htot hmc ⊢ <;> omega
        have hneed_eq : ∀ i : Fin 5, needC3 mode w11 w12 p10 i = if G.Adj (e ⟨5 + i.1, by omega⟩) (e 13) then 1 else 0 := by
          intro i
          have hpair_cnt : ((if (pairs5 p10).1 == (⟨5 + i.1, by omega⟩ : Fin 14) then (1 : Int) else 0) +
               (if (pairs5 p10).2 == (⟨5 + i.1, by omega⟩ : Fin 14) then 1 else 0)) =
              if i = i10a ∨ i = i10b then 1 else 0 := by
            have hab_v : i10a.1 ≠ i10b.1 := fun h => hi10_ne (Fin.ext h)
            rcases hp10 with h | h <;> rw [h] <;>
            · by_cases ha : i = i10a <;> by_cases hb : i = i10b
              · exact absurd (ha.symm.trans hb) hi10_ne
              · simp [ha, hb, hab_v, hab_v.symm]
              · simp [ha, hb, hab_v, hab_v.symm]
              · have hne1 : i10a.1 ≠ i.1 := fun h => ha (Fin.ext h.symm)
                have hne2 : i10b.1 ≠ i.1 := fun h => hb (Fin.ext h.symm)
                simp [ha, hb, hne1, hne2]
          unfold needC3; dsimp only
          rw [hpair_cnt]
          have hwi := hW_deg_i i
          have h11 : (if (i == w11) = true then (1 : Int) else 0) = if i = w11 then 1 else 0 := by simp
          have h12 : (if (i == w12) = true then (1 : Int) else 0) = if i = w12 then 1 else 0 := by simp
          rw [h11, h12]
          have hbase_eq :
              ((if !mode then (match i.1 with | 0 => (1 : Int) | 1 => 2 | 2 => 0 | 3 => 2 | _ => 1)
                else (match i.1 with | 0 => (1 : Int) | 1 => 1 | 2 => 1 | 3 => 2 | _ => 1)) -
                (if i = w11 then (1 : Int) else 0) - (if i = w12 then (1 : Int) else 0) -
                (if i = i10a ∨ i = i10b then (1 : Int) else 0)) =
              (Int.ofNat (if !mode then (match i.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | _ => 1)
                else (match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 1)) -
                (if i = w11 then (1 : Int) else 0) - (if i = w12 then (1 : Int) else 0) -
                (if i = i10a ∨ i = i10b then (1 : Int) else 0)) := by
            apply congrArg (fun x : Int => x - (if i = w11 then (1 : Int) else 0) - (if i = w12 then (1 : Int) else 0) - (if i = i10a ∨ i = i10b then (1 : Int) else 0))
            cases mode <;> rcases i with ⟨iv, hiv⟩ <;> match iv, hiv with
              | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
          refine hbase_eq.trans ?_
          rw [← hwi]
          exact int_sub_4ite _ _ _ _
        have hvalid : validC3 mode w11 w12 p10 = true := by
          unfold validC3; rw [List.all_eq_true]; intro i _
          rw [hneed_eq i]; split_ifs <;> decide
        have hlen21 : (edgesC3 mode w11 w12 p10).length = 21 := edgesC3_len mode w11 w12 p10 hvalid
        have hnd21 : ((edgesC3 mode w11 w12 p10).map fun q => s(q.1, q.2)).Nodup := edgesC3_nodup mode w11 w12 p10 hvalid
        apply hfinish_list e (edgesC3 mode w11 w12 p10) (certC3 mode w11 w12 p10) hlen21 _ (all_c3_ok mode w11 w12 p10 hvalid)
        apply hiff_of_21 e (edgesC3 mode w11 w12 p10) _ hnd21 hlen21
        have hw11_adj : G.Adj (e ⟨5 + w11.1, by omega⟩) (e 11) :=
          (Finset.mem_filter.mp (show w11 ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 11)) by rw [hw11_eq]; simp)).2
        have hw12_adj : G.Adj (e ⟨5 + w12.1, by omega⟩) (e 12) :=
          (Finset.mem_filter.mp (show w12 ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 12)) by rw [hw12_eq]; simp)).2
        have hi10a_adj : G.Adj (e ⟨5 + i10a.1, by omega⟩) (e 10) :=
          (Finset.mem_filter.mp (show i10a ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 10)) by rw [hi10_eq]; simp)).2
        have hi10b_adj : G.Adj (e ⟨5 + i10b.1, by omega⟩) (e 10) :=
          (Finset.mem_filter.mp (show i10b ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj (e ⟨5 + i.1, by omega⟩) (e 10)) by rw [hi10_eq]; simp)).2
        intro pr hpr
        simp only [edgesC3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filterMap] at hpr
        rcases hpr with ((h | h) | h) | h
        · exact hbase10_ok rot false e hc_e hw_e pr h
        · cases mode <;> simp at h
          · rcases h with rfl | rfl
            · have h5 := hw_e 0; have h7 := hw_e 2; simp at h5 h7; rw [h5, h7]
              have h0EW : rot + 0 ∈ EW0 := (hEW_iff 0).mpr (by simp)
              simpa using (Finset.mem_filter.mp h0EW).2
            · have h7 := hw_e 2; have h9 := hw_e 4; simp at h7 h9; rw [h7, h9]
              have h2EW : rot + 2 ∈ EW0 := (hEW_iff 2).mpr (by simp)
              have := (Finset.mem_filter.mp h2EW).2; rwa [fin5_add2_add2 rot] at this
          · rcases h with rfl | rfl
            · have h5 := hw_e 0; have h7 := hw_e 2; simp at h5 h7; rw [h5, h7]
              have h0EW : rot + 0 ∈ EW0 := (hEW_iff 0).mpr (by simp)
              simpa using (Finset.mem_filter.mp h0EW).2
            · have h9 := hw_e 4; have h6 := hw_e 1; simp at h9 h6; rw [h9, h6]
              have h4EW : rot + 4 ∈ EW0 := (hEW_iff 4).mpr (by simp)
              have := (Finset.mem_filter.mp h4EW).2; rwa [fin5_add4_add2 rot] at this
        · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [he10, he11]; exact ha01
          · rw [he11, he12]; exact ha12
          · rw [he12, he13]; exact ha23
          · exact hw11_adj
          · exact hw12_adj
          · rcases hp10 with h | h <;> rw [h] <;> dsimp only <;> [exact hi10a_adj; exact hi10b_adj]
          · rcases hp10 with h | h <;> rw [h] <;> dsimp only <;> [exact hi10b_adj; exact hi10a_adj]
        · rcases h with ⟨w, ⟨i, _, hi⟩, rfl⟩
          rw [hneed_eq i] at hi
          by_cases hadj : G.Adj (e ⟨5 + i.1, by omega⟩) (e 13)
          · simp only [hadj, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hi
            dsimp only; rw [← hi]; exact hadj
          · simp [hadj] at hi

/- ### Part 5: Main theorem for n = 14 (`R1.H4.R1.H1.R1.H3`) -/

theorem main_n14 :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  rintro n rfl G _ _hconn hdeg htri
  by_cases hC4 : ∃ q0 q1 q2 q3 : Fin 14, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
      G.Adj q0 q1 ∧ G.Adj q1 q2 ∧ G.Adj q2 q3 ∧ G.Adj q3 q0
  · rcases hC4 with ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, ha30⟩
    exact case_has_C4 G hdeg htri q0 q1 q2 q3 h01 h02 h03 h12 h13 h23 ha01 ha12 ha23 ha30
  · have hno4 : ∀ a b c d : Fin 14, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
      intro a b c d hac hbd hab hbc hcd hda
      exact hC4 ⟨a, b, c, d, G.ne_of_adj hab, hac, (G.ne_of_adj hda).symm,
        G.ne_of_adj hbc, hbd, G.ne_of_adj hcd, hab, hbc, hcd, hda⟩
    by_cases hC5 : ∃ c : Fin 5 → Fin 14, Function.Injective c ∧ ∀ i : Fin 5, G.Adj (c i) (c (i + 1))
    · rcases hC5 with ⟨c, hc_inj, hc_adj⟩
      exact Or.inl (case_girth5 G hdeg htri hno4 c hc_inj hc_adj)
    · exact Or.inl (case_girth6 G hdeg htri hno4 (fun c hc hadj => hC5 ⟨c, hc, hadj⟩))

end OMA.Proof_AlonTarsi_N14

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 :=
  OMA.Proof_AlonTarsi_N14.main_n14
