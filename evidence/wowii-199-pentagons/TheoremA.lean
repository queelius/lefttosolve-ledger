import FormalConjecturesUtil
import Mathlib

/-!
# Rigidity and Hamiltonicity under a pentagon coloring

Formalization of Theorem A by Alexander Richard Towell with Shannon
(OpenAI Codex, GPT-6). Apache-2.0. See the accompanying note and CREDITS.
The elementary induced-path lemmas are adapted from selius-lab's
Open Math Agents reduction e8d43b3909fee72d847d69e3866687c9f1508215.
The shared-neighbor propagation in the absence of pentagons is adapted
from loris-olsem (fa3a30d67ab5fddba6dc98461d29f6cf967c203e). Torcivia's
sufficient condition inspired the final matching argument.

No assertion of the open conjecture is imported or used.
-/

namespace PentagonColoring
open SimpleGraph Finset
open scoped BigOperators

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

variable {k : ℕ} {color : V → Fin 5} {L R : V → Finset V}

variable {N : V → Finset V} {r : ℕ}

/- Attaching all exclusive neighbors to a common two-edge path works
whenever the two neighborhoods have independent union. -/
set_option maxHeartbeats 1200000 in
private theorem exclusive_bound
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    {x y z : V} (eq : x ≠ y) (nxy : ¬ G.Adj x y)
    (ex : G.Adj x z) (ey : G.Adj y z)
    (ind : G.IsIndepSet (G.neighborSet x ∪ G.neighborSet y)) :
    (N x \ N y).card + (N y \ N x).card + 3 ≤ largestInducedTreeSize G := by
  have hpath : (G.induce (↑({x,y,z} : Finset V) : Set V)).IsTree := by
    apply (induced_p2_isTree ey).induce_insert_of_unique_adj
      (show x ∉ ({y,z} : Finset V) by simp [eq,ex.ne]) (by simp) ex
    intro a ha ax
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact (nxy ax).elim
    · rfl
  let S := (N x \ N y) ∪ (N y \ N x)
  have choice (a : V) (ha : a ∈ S) :
      (G.Adj x a ∧ ¬ G.Adj y a) ∨ (G.Adj y a ∧ ¬ G.Adj x a) := by
    simpa only [S,mem_union,mem_sdiff,hn] using ha
  have touch (a : V) (ha : a ∈ S) : a ∈ G.neighborSet x ∪ G.neighborSet y := by
    rcases choice a ha with ⟨e,_⟩|⟨e,_⟩
    · exact Or.inl e
    · exact Or.inr e
  have hi : G.IsIndepSet (S : Set V) := ind.mono (fun {a} ha => touch a ha)
  have dis : Disjoint S ({x,y,z} : Finset V) := by
    refine disjoint_left.mpr fun a ha h => ?_
    have co := choice a ha
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · rcases co with ⟨e,_⟩|⟨e,_⟩
      · exact e.ne rfl
      exact nxy e.symm
    · rcases co with ⟨e,_⟩|⟨e,_⟩
      · exact nxy e
      exact e.ne rfl
    · tauto
  have bound := card_le_largestInducedTreeSize (tree_add_unique_leaves _ S hpath dis hi (by
    intro a ha
    have naz : ¬ G.Adj a z := fun h => ind (touch a ha) (Or.inl ex) h.ne h
    rcases choice a ha with ⟨e,ne⟩|⟨e,ne⟩
    · refine ⟨x,by simp,e.symm,?_⟩
      intro w hw aw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · rfl
      · exact (ne aw.symm).elim
      exact (naz aw).elim
    · refine ⟨y,by simp,e.symm,?_⟩
      intro w hw aw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact (ne aw.symm).elim
      · rfl
      exact (naz aw).elim))
  have dd : Disjoint (N x \ N y) (N y \ N x) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  rw [card_union_of_disjoint dis.symm,card_insert_of_notMem (by simp [eq,ex.ne]),
    card_insert_of_notMem (by simp [ey.ne]),card_singleton,
    card_union_of_disjoint dd] at bound
  omega

/- Shared-neighbor propagation, adapted from loris-olsem, PR 9001. -/
private theorem row_overlap_trans {U C : Type} [DecidableEq C]
    (R : U → Finset C) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ u, k ≤ (R u).card)
    (hdist : ∀ u v, u ≠ v → (R u ∩ R v).Nonempty →
      (R u \ R v).card + (R v \ R u).card < k)
    {u v w : U} (huv : (R u ∩ R v).Nonempty) (hvw : (R v ∩ R w).Nonempty) :
    (R u ∩ R w).Nonempty := by
  have hinter (a b : U) (h : (R a ∩ R b).Nonempty) :
      (R a).card + (R b).card < k + 2 * (R a ∩ R b).card := by
    by_cases e : a = b
    · subst b
      rw [inter_self]
      omega
    have h1 := card_sdiff_add_card_inter (R a) (R b)
    have h2 := card_sdiff_add_card_inter (R b) (R a)
    rw [inter_comm (R b)] at h2
    have h3 := hdist a b e h
    omega
  have h1 := hinter u v huv
  have h2 := hinter v w hvw
  have h3 := hcard u
  have h4 := hcard w
  have hlt : (R v).card < (R u ∩ R v).card + (R v ∩ R w).card := by omega
  obtain ⟨i,hi⟩ := inter_nonempty_of_card_lt_card_add_card inter_subset_right inter_subset_left hlt
  exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,
    (mem_inter.mp (mem_inter.mp hi).2).2⟩⟩

set_option maxHeartbeats 1800000 in
private theorem bipartite_of_no_pentagon [DecidableRel G.Adj]
    (hG : G.Connected) (hd : ∀ a, k ≤ (G.neighborFinset a).card)
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hno5 : ¬ ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    G.IsBipartite := by
  classical
  let N (v : V) : Finset V := G.neighborFinset v
  let same (u v : V) := (N u ∩ N v).Nonempty
  have hdeg (v : V) : k ≤ (N v).card := hd v
  have ti (a : V) : G.IsIndepSet (G.neighborSet a) := by
    intro b hb c hc' _ h
    have := hc a b hb
    have := hc a c hc'
    have := hc _ _ h
    omega
  have hsame (u v : V) :
      same u v ↔ ∃ z, G.Adj u z ∧ G.Adj v z := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨hu,hv⟩ := mem_inter.mp hz
      exact ⟨z,(G.mem_neighborFinset u z).mp hu,(G.mem_neighborFinset v z).mp hv⟩
    · rintro ⟨z,hu,hv⟩
      exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr hu,(G.mem_neighborFinset v z).mpr hv⟩⟩
  have no_adj_of_same {u v : V} (hs : same u v) : ¬ G.Adj u v := by
    obtain ⟨z,huz,hvz⟩ := (hsame u v).mp hs
    intro huv
    exact ti u huv huz hvz.ne hvz
  have hdist (u v : V) (hne : u ≠ v) (hs : same u v) :
      (N u \ N v).card + (N v \ N u).card < k := by
    obtain ⟨z,huz,hvz⟩ := (hsame u v).mp hs
    have hnot := no_adj_of_same hs
    have huInd := ti u
    have hvInd := ti v
    have hcross {x y : V} (hux : G.Adj u x) (hvy : G.Adj v y) : ¬ G.Adj x y := by
      intro hxy
      have hzx : z ≠ x := by
        intro he
        exact hvInd (he ▸ hvz) hvy hxy.ne hxy
      have hzy : z ≠ y := by
        intro he
        exact huInd hux (he ▸ huz) hxy.ne hxy
      have hvx : v ≠ x := fun he => hnot (he.symm ▸ hux)
      have hyu : y ≠ u := fun he => hnot (he ▸ hvy).symm
      let p : G.Walk u u :=
        .cons huz (.cons hvz.symm (.cons hvy (.cons hxy.symm (.cons hux.symm .nil))))
      have hp : p.IsCycle := by
        apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 5; decide⟩
        change [z,v,y,x,u].Nodup
        simp [hvz.ne.symm,hzy,hzx,huz.ne.symm,hvy.ne,hvx,hne.symm,hxy.ne.symm,hyu,hux.ne.symm]
      exact hno5 ⟨u,p,hp,rfl⟩
    have hind : G.IsIndepSet (G.neighborSet u ∪ G.neighborSet v) := by
      intro x hx y hy hne'
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact huInd hx hy hne'
      · exact hcross hx hy
      · exact fun h => hcross hy hx h.symm
      · exact hvInd hx hy hne'
    have h := exclusive_bound (N := N) (fun a b => G.mem_neighborFinset a b) hne hnot huz hvz hind
    change (N u \ N v).card + (N v \ N u).card + 3 ≤ _ at h
    omega
  have htrans {u v w : V} (huv : same u v) (hvw : same v w) : same u w := by
    change (N u ∩ N v).Nonempty at huv
    change (N v ∩ N w).Nonempty at hvw
    change (N u ∩ N w).Nonempty
    by_cases heq : u = v
    · exact heq.symm ▸ hvw
    have hk : 0 < k := Nat.zero_lt_of_lt (hdist u v heq huv)
    exact @row_overlap_trans V V (inferInstance : DecidableEq V) N (k)
      hk hdeg hdist u v w huv hvw
  by_cases empty : ∀ a b, ¬ G.Adj a b
  · have h : G.IsBipartiteWith ∅ Set.univ :=
      ⟨by simp, fun a b e => (empty a b e).elim⟩
    exact h.isBipartite
  push Not at empty
  obtain ⟨a,b,ab⟩ := empty
  let S : Set V := {x | same a x}
  have ha : a ∈ S := by
    change (N a ∩ N a).Nonempty
    rw [inter_self]
    exact ⟨b,(G.mem_neighborFinset a b).mpr ab⟩
  have step {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : same u w :=
    (hsame u w).mpr ⟨v,huv,hvw.symm⟩
  have hreach {x : V} (hr : Relation.ReflTransGen G.Adj a x) :
      x ∈ S ∨ ∃ y ∈ S, G.Adj y x := by
    induction hr with
    | refl => exact Or.inl ha
    | tail _ he ih =>
      rcases ih with hx | ⟨y,hy,hyx⟩
      · exact Or.inr ⟨_,hx,he⟩
      · exact Or.inl (htrans hy (step hyx he))
  have hbi : G.IsBipartiteWith S Sᶜ := by
    refine ⟨Set.disjoint_left.mpr (fun _ hx hy => hy hx),?_⟩
    intro u v he
    by_cases hu : u ∈ S
    · have hv : v ∉ S := by
        intro hv
        have hua : same u a := by
          change (N a ∩ N u).Nonempty at hu
          change (N u ∩ N a).Nonempty
          rwa [inter_comm]
        exact no_adj_of_same (htrans hua hv) he
      exact Or.inl ⟨hu,hv⟩
    · have hv : v ∈ S := by
        obtain ⟨y,hy,hyu⟩ := (hreach ((G.reachable_iff_reflTransGen _ _).mp (hG a u))).resolve_left hu
        exact htrans hy (step hyu he)
      exact Or.inr ⟨hu,hv⟩
  exact hbi.isBipartite

private theorem attach_bound {T A B D : Finset V}
    (ht : largestInducedTreeSize G ≤ k+2)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hab : Disjoint A B) (hd : Disjoint (A ∪ B) D)
    (hi : ∀ x ∈ A ∪ B ∪ D, ∀ y ∈ A ∪ B ∪ D, ¬ G.Adj x y)
    (hu : ∀ x ∈ A ∪ B ∪ D, x ∉ T ∧
      ∃ v ∈ T, G.Adj x v ∧ ∀ z ∈ T, G.Adj x z → z = v) :
    T.card + (A.card + B.card + D.card) ≤ k+2 := by
  have hs : Disjoint (A ∪ B ∪ D) T := disjoint_left.mpr fun _ hx => (hu _ hx).1
  have htree := tree_add_unique_leaves T _ hT hs
    (fun _ hx _ hy _ => hi _ hx _ hy) (fun x hx => (hu x hx).2)
  have h := (card_le_largestInducedTreeSize htree).trans ht
  rwa [card_union_of_disjoint hs.symm, card_union_of_disjoint hd,
    card_union_of_disjoint hab] at h

/- Attaching some successors of u instead of successors of v. -/
set_option maxHeartbeats 1800000 in
private theorem replace_leaves
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ x y, G.Adj x y → color y = color x + 1 ∨ color x = color y + 1)
    (hl : ∀ x y, y ∈ L x ↔ G.Adj x y ∧ color x = color y + 1)
    (hr : ∀ x y, y ∈ R x ↔ G.Adj x y ∧ color y = color x + 1)
    {u v : V} (uv : v ∈ R u)
    (T : Finset V) (hv : v ∉ T)
    (hT : ∀ x ∈ T, ∀ y ∈ R x, y ∈ T) :
    (L u).card + (R u ∩ T).card + (R v \ T).card ≤ k := by
  obtain ⟨hadj, cv⟩ := (hr _ _).mp uv
  have h := attach_bound (A := L u) (B := R u ∩ T) (D := R v \ T)
    ht (induced_p2_isTree hadj)
  have ab : Disjoint (L u) (R u ∩ T) := by
    refine disjoint_left.mpr fun x ax bx => ?_
    have := ((hl _ _).mp ax).2
    have := ((hr _ _).mp (mem_inter.mp bx).1).2
    omega
  have ad : Disjoint (L u ∪ R u ∩ T) (R v \ T) := by
    refine disjoint_left.mpr fun x ax dx => ?_
    have cx := ((hr _ _).mp (mem_sdiff.mp dx).1).2
    rcases mem_union.mp ax with ha|hb
    · have := ((hl _ _).mp ha).2
      omega
    · exact (mem_sdiff.mp dx).2 (mem_inter.mp hb).2
  have cases (x : V) (hx : x ∈ L u ∪ R u ∩ T ∪ (R v \ T)) :
      (G.Adj u x ∧ color u = color x + 1) ∨
      (G.Adj u x ∧ color x = color u + 1 ∧ x ∈ T) ∨
      (G.Adj v x ∧ color x = color v + 1 ∧ x ∉ T) := by
    simp only [mem_union, mem_inter, mem_sdiff, hl, hr] at hx
    tauto
  have hi : ∀ x ∈ L u ∪ R u ∩ T ∪ (R v \ T), ∀ y ∈ L u ∪ R u ∩ T ∪ (R v \ T), ¬ G.Adj x y := by
    intro x hx y hy xy
    have c := hc _ _ xy
    rcases cases x hx with ⟨_, hx⟩|⟨_,hx,tx⟩|⟨_,hx,tx⟩ <;>
      rcases cases y hy with ⟨_,hy⟩|⟨_,hy,ty⟩|⟨_,hy,ty⟩ <;> try omega
    · exact ty (hT _ tx _ ((hr _ _).mpr ⟨xy,by omega⟩))
    · exact tx (hT _ ty _ ((hr _ _).mpr ⟨xy.symm,by omega⟩))
  specialize h ab ad hi
  have hleaf (x : V) (hx : x ∈ L u ∪ R u ∩ T ∪ (R v \ T)) :
      x ∉ ({u,v} : Finset V) ∧
        ∃ a ∈ ({u,v} : Finset V), G.Adj x a ∧ ∀ z ∈ ({u,v} : Finset V), G.Adj x z → z = a := by
    rcases cases x hx with ⟨ax,cx⟩|⟨ax,cx,tx⟩|⟨ax,cx,_⟩
    · have nv : x ≠ v := fun e => by rw [e] at cx; omega
      refine ⟨by simp [ax.ne.symm,nv],u,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · exact eq
      rw [mem_singleton.mp h] at xz
      have := hc _ _ xz
      omega
    · have nv : x ≠ v := fun e => hv (e ▸ tx)
      refine ⟨by simp [ax.ne.symm,nv],u,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · exact eq
      rw [mem_singleton.mp h] at xz
      have := hc _ _ xz
      omega
    · have nu : x ≠ u := fun e => by rw [e] at cx; omega
      refine ⟨by simp [ax.ne.symm,nu],v,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · rw [eq] at xz
        have := hc _ _ xz
        omega
      exact mem_singleton.mp h
  specialize h hleaf
  rw [card_insert_of_notMem (by simp [hadj.ne]), card_singleton] at h
  omega

/- Across a successor-closed cut there are three independent groups of
leaves on a four-vertex path. -/
set_option maxHeartbeats 2200000 in
private theorem cut_path
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    {u v w x : V} (uv : v ∈ R u) (vw : w ∈ R v) (wx : x ∈ R w)
    (T : Finset V) (hu : u ∉ T) (hv : v ∈ T)
    (hT : ∀ a ∈ T, ∀ b ∈ R a, b ∈ T) :
    (L u).card + (L x \ T).card + (R x).card + 2 ≤ k := by
  obtain ⟨e1,c1⟩ := (hr _ _).mp uv
  obtain ⟨e2,c2⟩ := (hr _ _).mp vw
  obtain ⟨e3,c3⟩ := (hr _ _).mp wx
  have tx := hT _ (hT _ hv _ vw) _ wx
  have n1 : u ≠ w := fun e => by rw [e] at c1; omega
  have n2 : u ≠ x := fun e => hu (e.symm ▸ tx)
  have n3 : v ≠ x := fun e => by rw [e] at c2; omega
  have hp := induced_p4_isTree e1 e2 e3 (by intro h; have := hc _ _ h; omega)
    (by intro h; have := hc _ _ h; omega) (by intro h; have := hc _ _ h; omega)
    n1 n2 n3
  have ab : Disjoint (L u) (L x \ T) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have ca := ((hl _ _).mp ha).2
    have cb := ((hl _ _).mp (mem_sdiff.mp hb).1).2
    omega
  have ad : Disjoint (L u ∪ (L x \ T)) (R x) := by
    refine disjoint_left.mpr fun a ha hd => ?_
    have cd := ((hr _ _).mp hd).2
    rcases mem_union.mp ha with ax|bx
    · have := (hl _ _).mp ax
      exact hu (hT _ (hT _ tx _ hd) _ ((hr _ _).mpr ⟨this.1.symm,this.2⟩))
    · have := ((hl _ _).mp (mem_sdiff.mp bx).1).2
      omega
  let U := L u ∪ (L x \ T) ∪ R x
  have cases (a : V) (ha : a ∈ U) :
      (G.Adj u a ∧ color u = color a + 1 ∧ a ∉ T) ∨
      (G.Adj x a ∧ color x = color a + 1 ∧ a ∉ T) ∨
      (G.Adj x a ∧ color a = color x + 1 ∧ a ∈ T) := by
    rcases mem_union.mp ha with hab|ar
    · rcases mem_union.mp hab with au|ax
      · obtain ⟨e,c⟩ := (hl _ _).mp au
        exact Or.inl ⟨e,c,fun ta => hu (hT _ ta _ ((hr _ _).mpr ⟨e.symm,c⟩))⟩
      obtain ⟨axt,at'⟩ := mem_sdiff.mp ax
      exact Or.inr (Or.inl ⟨((hl _ _).mp axt).1,((hl _ _).mp axt).2,at'⟩)
    exact Or.inr (Or.inr ⟨((hr _ _).mp ar).1,((hr _ _).mp ar).2,hT _ tx _ ar⟩)
  have hi : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b := by
    intro a ha b hb e
    have := hc _ _ e
    rcases cases _ ha with ⟨_,ca,_⟩|⟨_,ca,_⟩|⟨_,ca,_⟩ <;>
      rcases cases _ hb with ⟨_,cb,_⟩|⟨_,cb,_⟩|⟨_,cb,_⟩ <;> omega
  have h := attach_bound ht hp ab ad hi
  have hleaf (a : V) (ha : a ∈ U) :
      a ∉ ({u,v,w,x} : Finset V) ∧
      ∃ b ∈ ({u,v,w,x} : Finset V), G.Adj a b ∧
        ∀ z ∈ ({u,v,w,x} : Finset V), G.Adj a z → z = b := by
    have out : a ∉ ({u,v,w,x} : Finset V) := by
      have tw := hT _ hv _ vw
      have hca : (color u = color a + 1) ∨ (color x = color a + 1 ∧ a ∉ T) ∨
          (color a = color x + 1) := by
        rcases cases _ ha with ⟨_,ca,_⟩|⟨_,ca,ta⟩|⟨_,ca,_⟩
        · exact Or.inl ca
        · exact Or.inr (Or.inl ⟨ca,ta⟩)
        · exact Or.inr (Or.inr ca)
      intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> rcases hca with e|⟨e,t⟩|e <;> try omega
      exact t tw
    refine ⟨out,?_⟩
    rcases cases _ ha with ⟨ea,ca,ta⟩|⟨ea,ca,ta⟩|⟨ea,ca,ta⟩
    · refine ⟨u,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · rfl
      · omega
      · omega
      · exact (ta (hT _ tx _ ((hr _ _).mpr ⟨e.symm,by omega⟩))).elim
    · refine ⟨x,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · omega
      · exact (ta (hT _ hv _ ((hr _ _).mpr ⟨e.symm,by omega⟩))).elim
      · omega
      · rfl
    · refine ⟨x,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact (hu (hT _ ta _ ((hr _ _).mpr ⟨e,by omega⟩))).elim
      · omega
      · omega
      · rfl
  specialize h hleaf
  rw [card_insert_of_notMem (by simp [e1.ne,n1,n2]),
    card_insert_of_notMem (by simp [e2.ne,n3]),
    card_insert_of_notMem (by simp [e3.ne]), card_singleton] at h
  omega

open Relation

variable {E : V → V → Prop}

omit [Fintype V] [DecidableEq V] in
private theorem back_path {a b : V} (h : ReflTransGen E a b) :
    ReflTransGen (Function.swap E) b a := ReflTransGen.swap (r := E) b a h

omit [Fintype V] in
private theorem count_path {a b : V} {T : Finset V}
    (cl : ∀ x ∈ T, ∀ y, E x y → y ∈ T)
    (step : ∀ x y, E x y → y ∉ T → (R y \ T).card ≤ (R x \ T).card)
    (p : ReflTransGen E a b) (hb : b ∉ T) :
    (R b \ T).card ≤ (R a \ T).card := by
  induction p with
  | refl => exact le_rfl
  | @tail b c _ e ih =>
    exact (step b c e hb).trans (ih (fun h => hb (cl _ h _ e)))

private theorem component_counts
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (T : Finset V) (cl : ∀ a ∈ T, ∀ b, E a b → b ∈ T)
    (a b : V) (ab : ReflTransGen E a b) (ba : ReflTransGen E b a)
    (na : a ∉ T) : (R a \ T).card = (R b \ T).card := by
  have step (x y : V) (e : E x y) (ny : y ∉ T) : (R y \ T).card ≤ (R x \ T).card := by
    have h := replace_leaves ht hc hl hr ((he _ _).mp e) T ny (by simpa only [he] using cl)
    have := hd x
    have := card_sdiff_add_card_inter (R x) T
    omega
  have nb : b ∉ T := by
    intro hb
    apply na
    clear na ab
    induction ba with
    | refl => exact hb
    | tail _ e ih => exact cl _ ih _ e
  exact le_antisymm (count_path cl step ba na) (count_path cl step ab nb)

omit [Fintype V] [DecidableEq V] in
private theorem cycle_reverse (a : V) :
    (∃ b, E a b ∧ ReflTransGen E b a) ↔
    (∃ b, Function.swap E a b ∧ ReflTransGen (Function.swap E) b a) := by
  constructor
  · rintro ⟨b,e,p⟩
    rcases p.cases_tail with eq|⟨c,q,h⟩
    · subst b
      exact ⟨a,e,.refl⟩
    exact ⟨c,h,back_path ((ReflTransGen.single e).trans q)⟩
  · rintro ⟨b,e,p⟩
    rcases p.cases_tail with eq|⟨c,q,h⟩
    · subst b
      exact ⟨a,e,.refl⟩
    exact ⟨c,h,back_path ((ReflTransGen.single e).trans q)⟩

/- A successor z of a cyclic vertex cannot form a singleton component.
If it did, its reachable set would remain closed after deleting z. -/
private theorem spread_out
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (tri : ∀ a b c, E a b → E a c → ¬ E b c)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    {a z : V} (cyc : ∃ b, E a b ∧ ReflTransGen E b a) (az : E a z) :
    ∃ b, E z b ∧ ReflTransGen E b z := by
  classical
  obtain ⟨b, e, p⟩ := cyc
  by_contra hn
  let T := univ.filter (ReflTransGen E z)
  have mk (x : V) : x ∈ T ↔ ReflTransGen E z x := by simp [T]
  have tz : z ∈ T := (mk z).mpr .refl
  have na : a ∉ T := by
    intro ha
    rcases ((mk a).mp ha).cases_head with eq|⟨c,h,q⟩
    · subst a
      exact hn ⟨z,az,.refl⟩
    exact hn ⟨c,h,q.tail az⟩
  have cl (x : V) (hx : x ∈ T) (y : V) (xy : E x y) : y ∈ T :=
    (mk y).mpr (((mk _).mp hx).tail xy)
  have cl' (x : V) (hx : x ∈ T.erase z) (y : V) (xy : E x y) : y ∈ T.erase z := by
    obtain ⟨xz,xt⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_,cl _ xt _ xy⟩
    rintro rfl
    rcases ((mk _).mp xt).cases_head with eq|⟨c,h,q⟩
    · exact xz eq.symm
    exact hn ⟨c,h,q.tail xy⟩
  have c₁ := hc T cl a b (.single e) p na
  have c₂ := hc (T.erase z) cl' a b (.single e) p
    (fun h => na (mem_erase.mp h).2)
  have za := (he _ _).mp az
  have zb : z ∉ R b := fun h => tri _ _ _ e az ((he _ _).mpr h)
  have A : R a \ T.erase z = insert z (R a \ T) := by
    ext x
    by_cases h : x = z <;> simp [h,za]
  have B : R b \ T.erase z = R b \ T := by
    ext x
    by_cases h : x = z <;> simp [h,zb]
  rw [A,B,card_insert_of_notMem (by simp [tz])] at c₂
  omega

/- Count arcs between two sets. This will be used both inside the
strong components and between two consecutive colors. -/
omit [Fintype V] in
private theorem count_between
    (dual : ∀ a b, b ∈ R a ↔ a ∈ L b)
    (S T : Finset V) :
    ∑ a ∈ S, (R a ∩ T).card = ∑ b ∈ T, (L b ∩ S).card := by
  have h₁ (a : V) :
      (R a ∩ T) = T.bipartiteAbove (fun x y => y ∈ R x) a := by
    ext b
    simp [bipartiteAbove, and_comm]
  have h₂ (b : V) :
      (L b ∩ S) = S.bipartiteBelow (fun x y => y ∈ R x) b := by
    ext a
    simp [bipartiteBelow, dual, and_comm]
  simp_rw [h₁,h₂]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _

private theorem internal_count
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    {a : V} {S : Finset V}
    (mem : ∀ x, x ∈ S ↔ ReflTransGen E a x ∧ ReflTransGen E x a)
    (b : V) (hb : b ∈ S) :
    (R b ∩ S).card = (R a ∩ S).card := by
  classical
  let T := univ.filter fun x => ¬ ReflTransGen E x a
  have mk (x : V) : x ∈ T ↔ ¬ ReflTransGen E x a := by simp [T]
  have cl (x : V) (hx : x ∈ T) (y : V) (xy : E x y) : y ∈ T :=
    (mk _).mpr fun p => (mk _).mp hx (p.head xy)
  have aux (x : V) (ax : ReflTransGen E a x) : R x ∩ S = R x \ T := by
    ext y
    rw [mem_inter, mem_sdiff, mem, mk, not_not]
    exact ⟨fun ⟨r,_,p⟩ => ⟨r,p⟩,fun ⟨r,p⟩ => ⟨r,ax.tail ((he _ _).mpr r),p⟩⟩
  obtain ⟨ab,ba⟩ := (mem _).mp hb
  rw [aux _ ab,aux a .refl]
  exact (hc _ cl a b ab ba (fun h => (mk a).mp h .refl)).symm

private theorem internal_balance
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    (hd : ∀ T : Finset V, (∀ a ∈ T, ∀ b, Function.swap E a b → b ∈ T) →
      ∀ a b, ReflTransGen (Function.swap E) a b → ReflTransGen (Function.swap E) b a →
        a ∉ T → (L a \ T).card = (L b \ T).card)
    {a : V} {S : Finset V}
    (mem : ∀ x, x ∈ S ↔ ReflTransGen E a x ∧ ReflTransGen E x a) :
    (R a ∩ S).card = (L a ∩ S).card := by
  have mem' (x : V) : x ∈ S ↔ ReflTransGen (Function.swap E) a x ∧
      ReflTransGen (Function.swap E) x a := by
    rw [mem]
    exact ⟨fun ⟨ax,xa⟩ => ⟨back_path xa,back_path ax⟩,
      fun ⟨xa,ax⟩ => ⟨back_path ax,back_path xa⟩⟩
  have h₁ := internal_count he hc mem
  have h₂ := internal_count (E := Function.swap E) hf hd mem'
  have d (x y : V) : y ∈ R x ↔ x ∈ L y := (he x y).symm.trans (hf y x)
  have s := count_between d S S
  rw [sum_congr rfl h₁,sum_congr rfl h₂, sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  have pos : 0 < S.card := card_pos.mpr ⟨a,(mem a).mpr ⟨.refl,.refl⟩⟩
  exact Nat.eq_of_mul_eq_mul_left pos s

/- An arc to a different cyclic component forces a strict increase
from total indegree to internal indegree. -/
private theorem cross_strict
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (counts : ∀ T : Finset V, (∀ a ∈ T, ∀ b, Function.swap E a b → b ∈ T) →
      ∀ a b, ReflTransGen (Function.swap E) a b → ReflTransGen (Function.swap E) b a →
        a ∉ T → (L a \ T).card = (L b \ T).card)
    {u v : V} (uv : E u v) (nv : ¬ ReflTransGen E v u)
    (cyc : ∃ w, E v w ∧ ReflTransGen E w v)
    {S : Finset V} (mem : ∀ a, a ∈ S ↔ ReflTransGen E v a ∧ ReflTransGen E a v) :
    (L u).card < (L v ∩ S).card := by
  classical
  obtain ⟨w,vw,wv⟩ := cyc
  obtain ⟨x,wx,xv⟩ : ∃ x, E w x ∧ ReflTransGen E x v := by
    rcases wv.cases_head with eq|h
    · subst w
      exact ⟨v,vw,.refl⟩
    exact h
  let T := univ.filter (ReflTransGen E v)
  have tv (a : V) : a ∈ T ↔ ReflTransGen E v a := by simp [T]
  have cl (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ R a) : b ∈ T :=
    (tv b).mpr (((tv a).mp ha).tail ((he _ _).mpr hb))
  have cp := cut_path ht hc hl hr ((he _ _).mp uv) ((he _ _).mp vw)
    ((he _ _).mp wx) T (fun hu => nv ((tv u).mp hu)) ((tv _).mpr .refl) cl
  have eq : L x ∩ T = L x ∩ S := by
    ext a
    rw [mem_inter, mem_inter, tv, mem]
    exact ⟨fun ⟨ax,p⟩ => ⟨ax,p,xv.head ((hf _ _).mpr ax)⟩,fun ⟨ax,p,_⟩ => ⟨ax,p⟩⟩
  have ms (a : V) : a ∈ S ↔ ReflTransGen (Function.swap E) v a ∧
      ReflTransGen (Function.swap E) a v := by
    rw [mem]
    exact ⟨fun ⟨ax,xa⟩ => ⟨back_path xa,back_path ax⟩,
      fun ⟨xa,ax⟩ => ⟨back_path ax,back_path xa⟩⟩
  have hsum := card_sdiff_add_card_inter (L x) T
  rw [eq,internal_count (E := Function.swap E) hf counts ms x
    ((mem x).mpr ⟨(ReflTransGen.single vw).tail wx,xv⟩)] at hsum
  have := hd x
  omega

/- A closed walk of length five in the pentagon runs consistently
in one direction, by considering its five signed increments. -/
set_option maxHeartbeats 1400000 in
omit [Fintype V] [DecidableEq V] in
private theorem oriented_pentagon
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (he : ∀ a b, E a b ↔ G.Adj a b ∧ color b = color a + 1)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ f : Fin 5 → V, (∀ i, color (f i) = i) ∧ ∀ i, E (f i) (f (i+1)) := by
  have build (v : Fin 5 → V) (e : ∀ i, E (v i) (v (i+1))) :
      ∃ f : Fin 5 → V, (∀ i, color (f i) = i) ∧ ∀ i, E (f i) (f (i+1)) := by
    have cv (i : Fin 5) : color (v i) = i + color (v 0) := by
      have c (j : Fin 5) := ((he _ _).mp (e j)).2
      have c0 : color (v 1) = color (v 0) + 1 := c 0
      have c1 : color (v 2) = color (v 1) + 1 := c 1
      have c2 : color (v 3) = color (v 2) + 1 := c 2
      have c3 : color (v 4) = color (v 3) + 1 := c 3
      fin_cases i <;> simp [c0,c1,c2,c3] <;> omega
    refine ⟨fun i => v (i - color (v 0)),?_,?_⟩
    · intro i
      exact (cv _).trans (sub_add_cancel _ _)
    · intro i
      change E (v (i-color (v 0))) (v (i+1-color (v 0)))
      rw [show i+1-color (v 0) = i-color (v 0)+1 by abel]
      exact e _
  obtain ⟨a,p,_,hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ ab p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ c _ bc p₂ =>
      cases p₂ with
      | nil => simp at hlen
      | @cons _ d _ cd p₃ =>
        cases p₃ with
        | nil => simp at hlen
        | @cons _ e _ de p₄ =>
          cases p₄ with
          | nil => simp at hlen
          | @cons _ f _ ea p₅ =>
            cases p₅ with
            | cons _ _ => simp at hlen
            | nil =>
              have signs : ∀ i j l m n : Fin 5,
                  (j = i+1 ∨ i = j+1) → (l = j+1 ∨ j = l+1) →
                  (m = l+1 ∨ l = m+1) → (n = m+1 ∨ m = n+1) →
                  (i = n+1 ∨ n = i+1) →
                  (j=i+1 ∧ l=j+1 ∧ m=l+1 ∧ n=m+1 ∧ i=n+1) ∨
                  (i=j+1 ∧ j=l+1 ∧ l=m+1 ∧ m=n+1 ∧ n=i+1) := by decide +kernel
              rcases signs _ _ _ _ _ (hc _ _ ab) (hc _ _ bc) (hc _ _ cd)
                  (hc _ _ de) (hc _ _ ea) with ⟨u,v,w,x,y⟩|⟨u,v,w,x,y⟩
              · refine build ![a,b,c,d,e] ?_
                intro i
                fin_cases i
                · exact (he _ _).mpr ⟨ab,u⟩
                · exact (he _ _).mpr ⟨bc,v⟩
                · exact (he _ _).mpr ⟨cd,w⟩
                · exact (he _ _).mpr ⟨de,x⟩
                · exact (he _ _).mpr ⟨ea,y⟩
              · refine build ![a,e,d,c,b] ?_
                intro i
                fin_cases i
                · exact (he _ _).mpr ⟨ea.symm,y⟩
                · exact (he _ _).mpr ⟨de.symm,x⟩
                · exact (he _ _).mpr ⟨cd.symm,w⟩
                · exact (he _ _).mpr ⟨bc.symm,v⟩
                · exact (he _ _).mpr ⟨ab.symm,u⟩

set_option maxHeartbeats 1800000 in
private theorem strong
    (hg : G.Connected) (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (f : Fin 5 → V) (hfive : ∀ i, E (f i) (f (i+1))) :
    ∀ a b, ReflTransGen E a b := by
  classical
  have flip : ∀ i j : Fin 5, -i = -j+1 ↔ j=i+1 := by decide
  have hc' (a b : V) (e : G.Adj a b) :
      -color b = -color a+1 ∨ -color a = -color b+1 := by
    rw [flip,flip]
    exact (hc _ _ e).symm
  have hl' (a b : V) : b ∈ R a ↔ G.Adj a b ∧ -color a = -color b+1 := by
    rw [flip,hr]
  have hr' (a b : V) : b ∈ L a ↔ G.Adj a b ∧ -color b = -color a+1 := by
    rw [flip,hl]
  have hd' (a : V) : k ≤ (R a).card + (L a).card := by rw [add_comm]; exact hd a
  have fwd := component_counts ht hc hl hr he hd
  have rev := component_counts (color := fun x => -color x) (E := Function.swap E)
    ht hc' hl' hr' hf hd'
  have dir (x y : V) (xy : G.Adj x y) : E x y ∨ E y x := by
    rcases hc _ _ xy with h|h
    · exact .inl ((he _ _).mpr ((hr _ _).mpr ⟨xy,h⟩))
    · exact .inr ((he _ _).mpr ((hr _ _).mpr ⟨xy.symm,h⟩))
  have ct (a b : V) (h : E a b) := ((hr _ _).mp ((he _ _).mp h)).2
  have tri (a b c : V) (ab : E a b) (ac : E a c) (bc : E b c) : False := by
    have := ct _ _ ab
    have := ct _ _ ac
    have := ct _ _ bc
    omega
  have tri' (a b c : V) (ab : E b a) (ac : E c a) (bc : E c b) : False :=
    tri _ _ _ bc ac ab
  have st : E (f 0) (f 1) := hfive 0
  have ts : ReflTransGen E (f 1) (f 0) := by
    exact (((ReflTransGen.single (hfive 1)).tail (hfive 2)).tail (hfive 3)).tail (hfive 4)
  have cyclic (x : V) : ∃ y, E x y ∧ ReflTransGen E y x := by
    have path := (G.reachable_iff_reflTransGen (f 0) x).mp (hg (f 0) x)
    induction path with
    | refl => exact ⟨f 1,st,ts⟩
    | @tail a b _ h ih =>
      rcases dir a b h with ab|ba
      · exact spread_out he tri fwd ih ab
      · exact (cycle_reverse b).mpr (spread_out (E := Function.swap E)
          hf tri' rev ((cycle_reverse a).mp ih) ba)
  have returns (u v : V) (e : E u v) : ReflTransGen E v u := by
    by_contra contra
    let S (a : V) := univ.filter fun z => ReflTransGen E a z ∧ ReflTransGen E z a
    have ms (a z : V) : z ∈ S a ↔ ReflTransGen E a z ∧ ReflTransGen E z a := by simp [S]
    have mf (a z : V) : z ∈ S a ↔ ReflTransGen (Function.swap E) a z ∧
        ReflTransGen (Function.swap E) z a := by
      rw [ms]
      exact ⟨fun ⟨az,za⟩ => ⟨back_path za,back_path az⟩,
        fun ⟨za,az⟩ => ⟨back_path az,back_path za⟩⟩
    have strict := cross_strict ht hc hl hr he hf hd rev e contra (cyclic v) (ms v)
    have strict' := cross_strict (color := fun x => -color x) (E := Function.swap E)
      (u := v) (v := u) ht hc' hl' hr' hf he hd' fwd e
      (fun p => contra (back_path p)) ((cycle_reverse u).mp (cyclic u)) (mf u)
    have bu := internal_balance he hf fwd rev (ms u)
    have bv := internal_balance he hf fwd rev (ms v)
    have iu : (L u ∩ S u).card ≤ (L u).card := card_le_card inter_subset_left
    have iv : (R v ∩ S v).card ≤ (R v).card := card_le_card inter_subset_left
    omega
  intro a b
  have path := (G.reachable_iff_reflTransGen a b).mp (hg a b)
  induction path with
  | refl => exact .refl
  | @tail x y _ h ih =>
    rcases dir x y h with xy|yx
    · exact ih.tail xy
    exact ih.trans (returns _ _ yx)

/- The two ends are in the same color class. Exclusive neighbors lie
in the two adjacent colors, hence form an independent set. -/
set_option maxHeartbeats 1200000 in
private theorem shared
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (dn : ∀ x, (N x).card = 2*r)
    (ht : largestInducedTreeSize G ≤ 2*r+2)
    {x y : V} (ce : color x = color y)
    (both : (N x ∩ N y).Nonempty) :
    r+1 ≤ (N x ∩ N y).card := by
  obtain ⟨z,hz⟩ := both
  obtain ⟨xz,yz⟩ := mem_inter.mp hz
  by_cases eq : x = y
  · subst y
    have pos := card_pos.mpr (show (N x).Nonempty from ⟨_,xz⟩)
    rw [inter_self,dn]
    rw [dn] at pos
    omega
  have ex := (hn _ _).mp xz
  have ey := (hn _ _).mp yz
  have nxy : ¬ G.Adj x y := by
    intro e
    have := hc _ _ e
    omega
  have hi : G.IsIndepSet (G.neighborSet x ∪ G.neighborSet y) := by
    intro a ha b hb _ ab
    have := hc _ _ ab
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · have := hc x a ha
      have := hc x b hb
      omega
    · have := hc x a ha
      have := hc y b hb
      omega
    · have := hc y a ha
      have := hc x b hb
      omega
    · have := hc y a ha
      have := hc y b hb
      omega
  have bound := (exclusive_bound hn eq nxy ex ey hi).trans ht
  have h₁ := card_sdiff_add_card_inter (N x) (N y)
  have h₂ := card_sdiff_add_card_inter (N y) (N x)
  rw [inter_comm, dn] at h₂
  rw [dn] at h₁
  omega

/- More than half of a neighborhood forces transitivity of sharing.
Propagate sharing along directed paths starting at a pentagon. -/
set_option maxHeartbeats 1500000 in
omit [Fintype V] in
private theorem all_share
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (dn : ∀ x, (N x).card = 2*r)
    (dr : ∀ x, (R x).card = r)
    (en : ∀ a b, E a b ↔ b ∈ R a)
    (sc : ∀ a b, ReflTransGen E a b) (pos : 0 < r)
    (f : Fin 5 → V) (cf : ∀ i, color (f i) = i) (ef : ∀ i, E (f i) (f (i+1)))
    (size : ∀ {x y}, color x = color y → (N x ∩ N y).Nonempty →
      r+1 ≤ (N x ∩ N y).card) :
    ∀ x y, color x = color y → r+1 ≤ (N x ∩ N y).card := by
  have merge {a b d : V} (hab : r+1 ≤ (N a ∩ N b).card) (hbd : r+1 ≤ (N b ∩ N d).card) :
      (N a ∩ N d).Nonempty := by
    have sub : (N a ∩ N b) ∪ (N b ∩ N d) ⊆ N b := union_subset inter_subset_right inter_subset_left
    have h := (card_le_card sub).trans_eq (dn b)
    have eq := card_inter_add_card_union (N a ∩ N b) (N b ∩ N d)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((N a ∩ N b) ∩ (N b ∩ N d)).card by omega)
    exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,
      (mem_inter.mp (mem_inter.mp hi).2).2⟩⟩
  have follow (a b : V) (c : color a = color b)
      (h : r+1 ≤ (N a ∩ N b).card) {x y : V} (ax : E a x) (by' : E b y) :
      r+1 ≤ (N x ∩ N y).card := by
    have sub : (N a ∩ N b) ∪ R a ⊆ N a := by
      refine union_subset inter_subset_left fun z hz => ?_
      exact (hn _ _).mpr ((hr _ _).mp hz).1
    have bound := (card_le_card sub).trans_eq (dn a)
    have eq := card_inter_add_card_union (N a ∩ N b) (R a)
    rw [dr] at eq
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((N a ∩ N b) ∩ R a).card by omega)
    obtain ⟨az,cz⟩ := (hr a z).mp (mem_inter.mp hz).2
    have bz := (hn b z).mp (mem_inter.mp (mem_inter.mp hz).1).2
    obtain ⟨ex,cx⟩ := (hr _ _).mp ((en _ _).mp ax)
    obtain ⟨ey,cy⟩ := (hr _ _).mp ((en _ _).mp by')
    have sxz := size (x := x) (y := z) (cx.trans cz.symm)
      ⟨a,mem_inter.mpr ⟨(hn _ _).mpr ex.symm,(hn _ _).mpr az.symm⟩⟩
    have szy := size (x := z) (y := y) (by rw [cz,cy,c])
      ⟨b,mem_inter.mpr ⟨(hn _ _).mpr bz.symm,(hn _ _).mpr ey.symm⟩⟩
    exact size (by rw [cx,cy,c]) (merge sxz szy)
  have anchor (x : V) : r+1 ≤ (N x ∩ N (f (color x))).card := by
    have p := sc (f 0) x
    induction p with
    | refl => rw [cf,inter_self,dn]; omega
    | @tail a b _ e ih =>
      have cb := ((hr _ _).mp ((en _ _).mp e)).2
      rw [cb]
      exact follow a _ (cf _).symm ih e (ef _)
  intro x y c
  have hy := anchor y
  rw [← c,inter_comm] at hy
  exact size c (merge (anchor x) hy)


/- Between consecutive colors the number of arcs counted from either
side is the size of the color class times r. Within a color class,
counting common neighbors with a fixed vertex gives m(r+1) ≤ 2r². -/
set_option maxHeartbeats 1500000 in
private theorem class_size
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (dn : ∀ x, (N x).card = 2*r)
    (dr : ∀ x, (R x).card = r) (dl : ∀ x, (L x).card = r) (pos : 0 < r)
    (f : Fin 5 → V) (cf : ∀ i, color (f i) = i)
    (share : ∀ x y, color x = color y → r+1 ≤ (N x ∩ N y).card) :
    ∃ m : ℕ, 0 < m ∧ m*(r+1) ≤ 2*r^2 ∧
      ∀ i : Fin 5, (univ.filter fun x => color x = i).card = m := by
  let S (i : Fin 5) := univ.filter fun x => color x = i
  have ms (i : Fin 5) (x : V) : x ∈ S i ↔ color x = i := by simp [S]
  have d (a b : V) : b ∈ R a ↔ a ∈ L b := by
    rw [hr,hl,adj_comm]
  have eq (i : Fin 5) : (S i).card = (S (i+1)).card := by
    have ct := count_between d (S i) (S (i+1))
    have a (x : V) (hx : x ∈ S i) : (R x ∩ S (i+1)).card = r := by
      have sub : R x ⊆ S (i+1) := fun _ h =>
        (ms _ _).mpr (((hr _ _).mp h).2.trans (congrArg (· + 1) ((ms _ _).mp hx)))
      rw [inter_eq_left.mpr sub,dr]
    have b (y : V) (hy : y ∈ S (i+1)) : (L y ∩ S i).card = r := by
      have sub : L y ⊆ S i := fun z h =>
        (ms _ _).mpr (add_right_cancel (((hl _ _).mp h).2.symm.trans ((ms _ _).mp hy)))
      rw [inter_eq_left.mpr sub,dl]
    rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ct
    exact Nat.eq_of_mul_eq_mul_right (by omega) ct
  have const (i : Fin 5) : (S i).card = (S 0).card := by
    have h₁ : (S 0).card = (S 1).card := eq 0
    have h₂ : (S 1).card = (S 2).card := eq 1
    have h₃ : (S 2).card = (S 3).card := eq 2
    have h₄ : (S 3).card = (S 4).card := eq 3
    fin_cases i <;> simp [← h₁,← h₂,← h₃,← h₄]
  refine ⟨(S 0).card,card_pos.mpr ⟨f 0,(ms _ _).mpr (cf _)⟩,?_,const⟩
  have symm (a b : V) : b ∈ N a ↔ a ∈ N b := by rw [hn,hn,adj_comm]
  have ct := count_between symm (S 0) (N (f 0))
  have side (y : V) (hy : y ∈ N (f 0)) : (N y ∩ S 0).card = r := by
    have c := hc _ _ ((hn _ _).mp hy)
    rw [cf] at c
    rcases c with c|c
    · have eql : N y ∩ S 0 = L y := by
        ext a
        rw [mem_inter,ms,hn,hl,c]
        constructor
        · rintro ⟨h,e⟩
          exact ⟨h,by rw [e]⟩
        rintro ⟨h,e⟩
        exact ⟨h,(add_right_cancel e).symm⟩
      rw [eql,dl]
    · have eqr : N y ∩ S 0 = R y := by
        ext a
        rw [mem_inter,ms,hn,hr,← c]
      rw [eqr,dr]
  rw [sum_congr rfl side,sum_const,smul_eq_mul,dn] at ct
  have lower : ∑ _ ∈ S 0, (r+1) ≤ ∑ a ∈ S 0, (N a ∩ N (f 0)).card :=
    sum_le_sum fun x hx => share x _ (((ms _ _).mp hx).trans (cf 0).symm)
  rw [ct,sum_const,smul_eq_mul] at lower
  nlinarith


set_option maxHeartbeats 1600000 in
theorem balanced_pentagon [DecidableRel G.Adj]
    (hg : G.Connected)
    (hdg : ∀ a, k ≤ (G.neighborFinset a).card)
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ r m : ℕ, 0 < r ∧ k = 2*r ∧ 0 < m ∧ m*(r+1) ≤ 2*r^2 ∧
      (∀ i : Fin 5, (univ.filter fun x => color x = i).card = m) ∧
      ∀ a, (univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card = r ∧
        (univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card = r := by
  classical
  let R (a : V) := univ.filter fun b => G.Adj a b ∧ color b = color a + 1
  let L (a : V) := univ.filter fun b => G.Adj a b ∧ color a = color b + 1
  let E (a b : V) := b ∈ R a
  have he (a b : V) : E a b ↔ b ∈ R a := Iff.rfl
  have hf (a b : V) : E b a ↔ b ∈ L a := by simp [E,R,L,adj_comm]
  have hr (a b : V) : b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1 := by simp [R]
  have hl (a b : V) : b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1 := by simp [L]
  have hn (a b : V) : b ∈ G.neighborFinset a ↔ G.Adj a b := G.mem_neighborFinset a b
  have dn (a : V) : (G.neighborFinset a).card = (L a).card + (R a).card := by
    have part : G.neighborFinset a = L a ∪ R a := by
      ext b
      rw [hn,mem_union,hl,hr]
      have := hc a b
      tauto
    have ds : Disjoint (L a) (R a) := by
      refine disjoint_left.mpr fun b u v => ?_
      have := ((hl _ _).mp u).2
      have := ((hr _ _).mp v).2
      omega
    rw [part,card_union_of_disjoint ds]
  have hd (a : V) : k ≤ (L a).card + (R a).card := (hdg a).trans_eq (dn a)
  obtain ⟨f,cf,ef⟩ := oriented_pentagon hc (fun a b => (he a b).trans (hr _ _)) h5
  have sc := strong hg ht hc hl hr he hf hd f ef
  have flip : ∀ i j : Fin 5, -i = -j+1 ↔ j=i+1 := by decide
  have hc' (a b : V) (e : G.Adj a b) :
      -color b = -color a+1 ∨ -color a = -color b+1 := by
    rw [flip,flip]
    exact (hc _ _ e).symm
  have hl' (a b : V) : b ∈ R a ↔ G.Adj a b ∧ -color a = -color b+1 := by rw [flip,hr]
  have hr' (a b : V) : b ∈ L a ↔ G.Adj a b ∧ -color b = -color a+1 := by rw [flip,hl]
  have hd' (a : V) : k ≤ (R a).card + (L a).card := by rw [add_comm]; exact hd a
  have fwd := component_counts ht hc hl hr he hd
  have rev := component_counts (color := fun x => -color x) (E := Function.swap E)
    ht hc' hl' hr' hf hd'
  let r := (R (f 0)).card
  have dr (a : V) : (R a).card = r := by
    simpa only [sdiff_empty] using
      fwd ∅ (by simp) a (f 0) (sc _ _) (sc _ _) (by simp)
  have dl (a : V) : (L a).card = r := by
    have mem (x : V) : x ∈ (univ : Finset V) ↔ ReflTransGen E a x ∧ ReflTransGen E x a :=
      iff_of_true (mem_univ x) ⟨sc _ _,sc _ _⟩
    have bal := internal_balance he hf fwd rev mem
    rw [inter_univ, inter_univ,dr] at bal
    exact bal.symm
  have tot (a : V) : (G.neighborFinset a).card = 2*r := by rw [dn,dl,dr,two_mul]
  have le : k ≤ 2*r := (hdg _).trans_eq (tot (f 0))
  have edge : f (0+1) ∈ R (f 0) := (he _ _).mp (ef 0)
  have pos : 0 < r := card_pos.mpr ⟨_,edge⟩
  have upper := replace_leaves ht hc hl hr edge ∅ (by simp) (by simp)
  simp only [inter_empty,sdiff_empty,card_empty,add_zero,dr,dl] at upper
  have big := all_share hn hr tot dr he sc (by omega) f cf ef
    (fun h => shared hc hn tot (ht.trans (by omega)) h)
  obtain ⟨m,pm,sz,eq⟩ := class_size hc hl hr hn tot dr dl (by omega) f cf big
  exact ⟨r,m,pos,by omega,pm,sz,eq,fun a => ⟨dr a,dl a⟩⟩

end

/-
Linking five dense interfaces. Perfect matchings along four interfaces
reduce the task to the directed minimum semidegree theorem of
Ghouila-Houri, as in the Hamiltonicity lemma of David Torcivia.
We prove the directed lemma here using a longest cycle and an outside path.
This formalization is by Alexander Richard Towell with Shannon
(OpenAI Codex, GPT-6).
-/

namespace DensePentagon
open SimpleGraph Finset

section Directed

variable {X : Type} {E : X → X → Prop} {P : List X}

private def Circuit (E : X → X → Prop) (P : List X) : Prop :=
  ∃ h : P ≠ [], P.Nodup ∧ P.IsChain E ∧ E (P.getLast h) (P.head h)

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma longest_list (ok : List X → Prop)
    (bd : ∀ P, ok P → P.Nodup) (some : ∃ P, ok P) :
    ∃ P, ok P ∧ ∀ Q, ok Q → Q.length ≤ P.length := by
  classical
  let s := (range (Fintype.card X+1)).filter fun n => ∃ P, ok P ∧ P.length = n
  have dock (l : List X) (hl : ok l) : l.length ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bd l hl).length_le_card),l,hl,rfl⟩
  obtain ⟨w,hw⟩ := some
  have ne : s.Nonempty := ⟨_,dock w hw⟩
  obtain ⟨P,hP,h⟩ := (mem_filter.mp (s.max'_mem ne)).2
  exact ⟨P,hP,fun Q hQ => h.symm ▸ le_max' s _ (dock Q hQ)⟩

private lemma path_on (E : X → X → Prop) (W : Finset X) (hw : W.Nonempty) :
    ∃ P : List X, ∃ h : P ≠ [], P.Nodup ∧ P.IsChain E ∧ (∀ x ∈ P, x ∈ W) ∧
       (∀ x ∈ W, E x (P.head h) → x ∈ P) ∧
       (∀ x ∈ W, E (P.getLast h) x → x ∈ P) := by
  let ok (l : List X) := l ≠ [] ∧ l.Nodup ∧ l.IsChain E ∧ ∀ x ∈ l, x ∈ W
  obtain ⟨a,ha⟩ := hw
  have h0 : ok [a] := ⟨by simp, by simp, List.isChain_singleton _, by simpa⟩
  obtain ⟨P,⟨hp,nd,ch,sub⟩,mx⟩ := longest_list ok (fun _ h => h.2.1) ⟨_,h0⟩
  refine ⟨P,hp,nd,ch,sub,?_,?_⟩
  · intro x hx ex
    by_contra missing
    have longer : ok ([x] ++ P) := by
      refine ⟨by simp, by simp [missing,nd], (List.isChain_singleton _).append ch ?_,?_⟩
      · simpa [List.head?_eq_some_head hp]
      intro y hy
      simp only [List.mem_append,List.mem_singleton] at hy
      exact hy.elim (fun e => e.symm ▸ hx) (sub y)
    simpa using mx _ longer
  · intro x hx ex
    by_contra missing
    have longer : ok (P ++ [x]) := by
      refine ⟨by simp, List.nodup_append.mpr ⟨nd,by simp,?_⟩, ch.append
        (List.isChain_singleton _) ?_,?_⟩
      · intro a ha b hb eq
        exact missing ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)
      · simpa [List.getLast?_eq_some_getLast hp]
      intro y hy
      simp only [List.mem_append,List.mem_singleton] at hy
      exact hy.elim (sub y) (fun e => e.symm ▸ hx)
    simpa using mx _ longer

omit [Fintype X] in
private lemma cycle_suffix (p : P ≠ []) (nd : P.Nodup) (ch : P.IsChain E)
    (B : Finset X) (ne : B.Nonempty) (sub : ∀ z ∈ B, z ∈ P)
    (out : ∀ z ∈ B, E (P.getLast p) z) (last : P.getLast p ∉ B) :
    ∃ C, Circuit E C ∧ B.card < C.length := by
  let I := univ.filter fun i : Fin P.length => P.get i ∈ B
  obtain ⟨x,hx⟩ := ne
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (sub x hx)
  have hI : I.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  let i := I.min' hI
  have hi := (mem_filter.mp (I.min'_mem hI)).2
  let C := P.drop i.val
  have c : C ≠ [] := by
    have : 0 < C.length := by rw [List.length_drop]; omega
    exact List.ne_nil_of_length_pos this
  have endeq : C.getLast c = P.getLast p := List.getLast_drop c
  have nc : C.Nodup := nd.sublist (List.drop_sublist _ _)
  refine ⟨C, ⟨c,nc,ch.drop _,?_⟩,?_⟩
  · rw [endeq]
    have start : C.head c = P.get i := List.head_drop c
    rw [start]
    exact out _ hi
  have subs : B ⊆ C.toFinset := by
    intro z hz
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp (sub z hz)
    have le : i.val ≤ l.val := I.min'_le l (mem_filter.mpr ⟨mem_univ _,hz⟩)
    apply List.mem_toFinset.mpr
    apply List.mem_iff_getElem.mpr
    refine ⟨l.val-i.val,by rw [List.length_drop]; omega,?_⟩
    rw [List.getElem_drop]
    simp only [Nat.add_sub_of_le le,List.get_eq_getElem]
  rw [← List.toFinset_card_of_nodup nc]
  exact card_lt_card ((ssubset_iff_of_subset subs).mpr
    ⟨_,List.mem_toFinset.mpr (List.getLast_mem c),by rwa [endeq]⟩)

private lemma long_cycle [DecidableRel E] [Nonempty X]
    (loop : ∀ x, ¬ E x x)
    (deg : ∀ x, Fintype.card X ≤ 2 * (univ.filter (E x)).card) :
    ∃ C : List X, Circuit E C ∧ Fintype.card X < 2*C.length ∧
      ∀ D, Circuit E D → D.length ≤ C.length := by
  obtain ⟨l,h,n,c,_,_,out⟩ := path_on E univ univ_nonempty
  let b := l.getLast h
  have d := deg b
  have one := Fintype.card_pos (α := X)
  obtain ⟨D,hd,big⟩ := cycle_suffix h n c (univ.filter (E b)) (card_pos.mp (by omega))
    (fun x hx => out x (mem_univ _) (mem_filter.mp hx).2)
    (fun _ hx => (mem_filter.mp hx).2) (fun h => loop b (mem_filter.mp h).2)
  obtain ⟨C,hC,hm⟩ := longest_list (Circuit E) (by rintro _ ⟨_,h,_⟩; exact h) ⟨D,hd⟩
  have := hm D hd
  exact ⟨C,hC,by omega,hm⟩
open scoped Fin.CommRing
open Fin.NatCast

/- The union of q consecutive positive translates of a nonempty set
of cycle positions gains at least one position per step until full. -/
omit [Fintype X] [DecidableEq X] in
private lemma shifts {n p : ℕ} [NeZero n] (A B : Finset (Fin n))
    (ha : A.Nonempty) (hb : B.Nonempty) (pos : 0 < p)
    (avoid : ∀ i ∈ A, ∀ d : ℕ, 1 ≤ d → d ≤ p → i + (d : Fin n) ∉ B) :
    A.card + B.card + p ≤ n+1 := by
  classical
  let W (q : ℕ) := univ.filter fun j => ∃ i ∈ A, ∃ d : ℕ, 1 ≤ d ∧ d ≤ q ∧ j = i + (d : Fin n)
  have mem (q : ℕ) (j : Fin n) : j ∈ W q ↔ ∃ i ∈ A, ∃ d : ℕ,
      1 ≤ d ∧ d ≤ q ∧ j = i + (d : Fin n) := by simp [W]
  have dis (q : ℕ) (h : q ≤ p) : Disjoint (W q) B := by
    refine disjoint_left.mpr fun j hj => ?_
    obtain ⟨i,hi,d,hd,le,rfl⟩ := (mem _ _).mp hj
    exact avoid i hi d hd (le.trans h)
  have base (q : ℕ) (h : 0 < q) : A.image (· + 1) ⊆ W q := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem _ _).mpr ⟨i,hi,1,le_rfl,h,by simp⟩
  have inc (q : ℕ) (h : 0 < q) (le : q ≤ p) : W q ⊂ W (q+1) := by
    refine (ssubset_iff_of_subset ?_).mpr ?_
    · intro j hj
      obtain ⟨i,hi,d,hd,hq,rfl⟩ := (mem _ _).mp hj
      exact (mem _ _).mpr ⟨i,hi,d,hd,by omega,rfl⟩
    obtain ⟨i,hi⟩ := ha
    obtain ⟨b,hb'⟩ := hb
    by_contra! hn
    have step (j : Fin n) (hj : j ∈ W q) : j+1 ∈ W q := by
      apply hn
      obtain ⟨a,hat,d,hd,hq,rfl⟩ := (mem _ _).mp hj
      exact (mem _ _).mpr ⟨a,hat,d+1,by omega,by omega,by rw [Nat.cast_add,Nat.cast_one,add_assoc]⟩
    have walk (l : ℕ) : i + 1 + (l : Fin n) ∈ W q := by
      induction l with
      | zero => simpa using base q h (mem_image_of_mem (· + 1) hi)
      | succ l ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact step _ ih
    have reach := walk (b-(i+1)).val
    have cast (x : Fin n) : ((x.val : ℕ) : Fin n) = x := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt x.isLt]
    rw [cast, show i+1+(b-(i+1))=b by abel] at reach
    exact disjoint_left.mp (dis _ le) reach hb'
  have grow (q : ℕ) (h : 0 < q) (le : q ≤ p) : A.card+q ≤ (W q).card+1 := by
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases z : q=0
      · subst q
        have h0 := card_le_card (base 1 (by decide))
        rw [card_image_of_injective _ (show Function.Injective (fun x : Fin n => x+1)
          from fun _ _ e => add_right_cancel e)] at h0
        simpa using h0
      have prev := ih (by omega) (by omega)
      have lt := card_lt_card (inc q (by omega) (by omega))
      omega
  have h := card_le_univ (W p ∪ B)
  rw [card_union_of_disjoint (dis p le_rfl), Fintype.card_fin] at h
  have := grow p pos le_rfl
  omega

omit [Fintype X] [DecidableEq X] in
private lemma cyclic_edge {C : List X} [NeZero C.length] (h : Circuit E C)
    (i : Fin C.length) : E (C.get i) (C.get (i+1)) := by
  obtain ⟨ne,_,ch,back⟩ := h
  by_cases l : i.val+1<C.length
  · have e : i+1 = (⟨i.val+1,l⟩ : Fin C.length) := Fin.ext (Fin.val_add_one_of_lt' l)
    rw [e]
    exact List.isChain_iff_getElem.mp ch i.val l
  have last : i.val+1=C.length := by omega
  have zero : i+1 = 0 := by
    calc
      _ = ((i.val+1 : ℕ) : Fin C.length) := by simp
      _ = 0 := by rw [last, Fin.natCast_self]
  rw [zero]
  have getlast : C.get i = C.getLast ne := by
    rw [List.getLast_eq_getElem, List.get_eq_getElem]
    congr 1
    omega
  have gethead : C.get 0 = C.head ne := by rw [List.head_eq_getElem]; rfl
  rwa [getlast,gethead]

/- Inserting an outside path of order p permits skipping up to p-1
vertices of a cycle. Keep the opposite cyclic arc as a list. -/
omit [Fintype X] [DecidableEq X] in
private lemma arc {C : List X} [NeZero C.length] (h : Circuit E C)
    (i : Fin C.length) {d : ℕ} (one : 1 ≤ d) (le : d ≤ C.length) :
    ∃ Q : List X, ∃ q : Q ≠ [], Q.Nodup ∧ Q.IsChain E ∧
      (∀ z ∈ Q, z ∈ C) ∧ Q.head q = C.get (i + (d : Fin C.length)) ∧
      Q.getLast q = C.get i ∧ Q.length = C.length - d + 1 := by
  let start := i + (d : Fin C.length)
  let f (j : Fin (C.length-d+1)) := C.get (start + (j.val : Fin C.length))
  let Q := List.ofFn f
  have len : Q.length = C.length-d+1 := List.length_ofFn
  have q : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨Q,q,List.nodup_ofFn.mpr ?_,List.isChain_ofFn.mpr ?_,?_,?_,?_,len⟩
  · intro a b e
    obtain ⟨_,nd,_⟩ := h
    have eq : start + (a.val : Fin C.length) = start + (b.val : Fin C.length) :=
      (List.nodup_iff_injective_get.mp nd) e
    have same := congrArg Fin.val (add_left_cancel eq)
    rw [Fin.val_cast_of_lt (by omega : a.val < C.length),
      Fin.val_cast_of_lt (by omega : b.val < C.length)] at same
    exact Fin.ext same
  · intro a ha
    change E (C.get (start + (a : Fin C.length)))
      (C.get (start + ((a+1 : ℕ) : Fin C.length)))
    rw [Nat.cast_succ,← add_assoc]
    exact cyclic_edge h _
  · intro z hz
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hz
    exact List.get_mem _ _
  · rw [List.head_ofFn]
    simp [f,start]
  · rw [List.getLast_ofFn]
    change C.get (start + ((C.length-d+1-1 : ℕ) : Fin C.length)) = _
    rw [Nat.add_sub_cancel]
    dsimp [start]
    rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le le,Fin.natCast_self,add_zero]

private lemma neighbor_count (C P : List X) (nd : P.Nodup)
    {v : X} (hv : v ∈ P) (F : X → Prop) [DecidablePred F] (loop : ¬ F v)
    (inside : ∀ x ∉ C, F x → x ∈ P) :
    (univ.filter F).card + 1 ≤
      (univ.filter fun i : Fin C.length => F (C.get i)).card + P.length := by
  let A := univ.filter fun i : Fin C.length => F (C.get i)
  have sub : univ.filter F ⊆ A.image C.get ∪ P.toFinset.erase v := by
    intro x hx
    have fx := (mem_filter.mp hx).2
    by_cases h : x ∈ C
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,fx⟩))
    exact mem_union_right _ (mem_erase.mpr ⟨fun eq => loop (eq ▸ fx),
      List.mem_toFinset.mpr (inside x h fx)⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have smaller : (A.image C.get).card ≤ A.card := card_image_le
  have er := card_erase_add_one (List.mem_toFinset.mpr hv)
  rw [List.toFinset_card_of_nodup nd] at er
  change (univ.filter F).card+1 ≤ A.card + P.length
  omega

omit [Fintype X] [DecidableEq X] in
private lemma longer {C : List X} [NeZero C.length] (c : Circuit E C)
    (p : P ≠ []) (nd : P.Nodup) (ch : P.IsChain E) (sub : ∀ x ∈ P, x ∉ C)
    (i : Fin C.length) (ha : E (C.get i) (P.head p)) (d : ℕ)
    (h1 : 1 ≤ d) (h2 : d ≤ P.length) (h3 : P.length ≤ C.length)
    (hb : E (P.getLast p) (C.get (i + (d : Fin C.length)))) :
    ∃ D, Circuit E D ∧ C.length < D.length := by
  obtain ⟨Q,q,nq,cq,inC,start,stop,len⟩ := arc c i h1 (h2.trans h3)
  have neq : P ++ Q ≠ [] := by simp [p]
  refine ⟨P ++ Q,⟨neq,List.nodup_append.mpr ⟨nd,nq,?_⟩,ch.append cq ?_,?_⟩,?_⟩
  · intro a ha b hb e
    exact sub _ ha (e.symm ▸ inC _ hb)
  · simpa [List.getLast?_eq_some_getLast p,List.head?_eq_some_head q,start]
  · rw [List.getLast_append_of_ne_nil neq q,List.head_append_of_ne_nil p,stop]
    exact ha
  rw [List.length_append]
  omega

/- Ghouila-Houri in the minimum semidegree form. An arc from the
cycle to an outside path and an arc back cannot be too close along a
longest cycle. The two degree bounds force a closer pair. -/
set_option maxHeartbeats 1000000 in
private theorem directed [DecidableRel E] [Nonempty X]
    (loop : ∀ x, ¬ E x x)
    (out : ∀ x, Fintype.card X ≤ 2 * (univ.filter (E x)).card)
    (inc : ∀ x, Fintype.card X ≤ 2 * (univ.filter (fun y => E y x)).card) :
    ∃ C : List X, Circuit E C ∧ ∀ x, x ∈ C := by
  classical
  obtain ⟨C,c,big,hm⟩ := long_cycle loop out
  refine ⟨C,c,?_⟩
  by_contra! miss
  obtain ⟨z,hz⟩ := miss
  let : NeZero C.length := ⟨by omega⟩
  let W := C.toFinsetᶜ
  have mw (x : X) : x ∈ W ↔ x ∉ C := by simp [W]
  obtain ⟨P,p,nd,ch,sub,lo,hi⟩ := path_on E W ⟨z,(mw z).mpr hz⟩
  have notin (x : X) (h : x ∈ P) : x ∉ C := (mw x).mp (sub x h)
  have nc : C.Nodup := by obtain ⟨_,h,_⟩ := c; exact h
  have room := (show (P++C).Nodup from List.nodup_append.mpr
    ⟨nd,nc,fun x hx y hy e => notin _ hx (e.symm ▸ hy)⟩).length_le_card
  rw [List.length_append] at room
  let a := P.head p
  let b := P.getLast p
  let A := univ.filter fun i : Fin C.length => E (C.get i) a
  let B := univ.filter fun i : Fin C.length => E b (C.get i)
  have first : (univ.filter fun x => E x a).card+1 ≤ A.card+P.length :=
    neighbor_count C P nd (List.head_mem p) (fun x => E x a) (loop a)
      (fun x nx => lo _ ((mw _).mpr nx))
  have last : (univ.filter (E b)).card+1 ≤ B.card+P.length :=
    neighbor_count C P nd (List.getLast_mem p) (E b) (loop b)
      (fun x nx => hi _ ((mw _).mpr nx))
  have := inc a
  have := out b
  have a0 : A.Nonempty := card_pos.mp (by omega)
  have b0 : B.Nonempty := card_pos.mp (by omega)
  have bound := shifts A B a0 b0 (List.length_pos_of_ne_nil p) (by
    intro i ia d hd dp ib
    obtain ⟨D,cD,lt⟩ := longer c p nd ch notin i (mem_filter.mp ia).2 d hd dp (by omega) (mem_filter.mp ib).2
    exact lt.not_ge (hm D cD))
  omega

end Directed

section Matching
variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem hall_dense (E : X → Y → Prop) [DecidableRel E]
    (m : ℕ) (sx : Fintype.card X = m) (sy : Fintype.card Y = m)
    (right : ∀ x, m+2 ≤ 2*(univ.filter (E x)).card)
    (left : ∀ y, m+2 ≤ 2*(univ.filter fun x => E x y).card) :
    ∃ f : X ≃ Y, ∀ x, E x (f x) := by
  classical
  suffices ∃ f : X → Y, Function.Injective f ∧ ∀ x, E x (f x) by
    obtain ⟨f,inj,h⟩ := this
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,sx.trans sy.symm⟩
    exact ⟨Equiv.ofBijective _ bij,h⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective E).mp
  intro S
  let T := univ.filter fun y => ∃ x ∈ S, E x y
  change S.card ≤ T.card
  by_contra! lt
  have us := card_le_univ S
  have tt := card_add_card_compl T
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Tᶜ.card by omega)
  have lower : univ.filter (E a) ⊆ T := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,a,ha,(mem_filter.mp hy).2⟩
  have upper : (univ.filter fun x => E x b) ⊆ Sᶜ := by
    intro x hx
    exact mem_compl.mpr fun xs => mem_compl.mp hb
      (mem_filter.mpr ⟨mem_univ _,x,xs,(mem_filter.mp hx).2⟩)
  have := card_le_card lower
  have := card_le_card upper
  have := card_add_card_compl S
  have := right a
  have := left b
  omega

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma lift_size (S : Finset V) (f : X ≃ ↥S) (D : V → Prop) [DecidablePred D] :
    (univ.filter fun x => D (f x).val).card = (S.filter D).card := by
  let g : X → V := fun x => (f x).val
  have inj : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  rw [← card_image_of_injective _ inj]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨(f x).property,(mem_filter.mp hx).2⟩
  · intro hy
    obtain ⟨ys,dy⟩ := mem_filter.mp hy
    obtain ⟨x,hx⟩ := f.surjective ⟨y,ys⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [hx]; exact dy⟩,
      by simp [g,hx]⟩

private lemma no_diagonal [DecidableEq X] (x : X) (D : X → Prop) [DecidablePred D]
    (h : Fintype.card X + 2 ≤ 2*(univ.filter D).card) :
    Fintype.card X ≤ 2*(univ.filter fun y => x ≠ y ∧ D y).card := by
  have subset : univ.filter D ⊆ insert x (univ.filter fun y => x ≠ y ∧ D y) := by
    intro y hy
    by_cases e : x=y
    · rw [e]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e,(mem_filter.mp hy).2⟩)
  have b := (card_le_card subset).trans (card_insert_le _ _)
  omega

end Matching


section Gluing

variable {V X : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/- Use the Hamiltonian ordering of paths to concatenate all five-vertex
rows. A vertex occurs once because its color and its row are unique. -/
omit [Fintype X] [DecidableEq X] in
private lemma concatenate
    (c : V → Fin 5) (rows : Fin 5 → X → V)
    (color : ∀ i x, c (rows i x) = i) (inj : ∀ i, Function.Injective (rows i))
    (cover : ∀ v, ∃ x, rows (c v) x = v)
    (inside : ∀ x, ∀ i : ℕ, ∀ h : i+1<5, G.Adj (rows ⟨i,by omega⟩ x) (rows ⟨i+1,h⟩ x))
    (P : List X) (np : P.Nodup) (all : ∀ x, x ∈ P) (ne : P ≠ [])
    (cross : P.IsChain fun x y => G.Adj (rows 4 x) (rows 0 y))
    (closing : G.Adj (rows 4 (P.getLast ne)) (rows 0 (P.head ne))) :
    ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  let row (x : X) := List.ofFn fun i => rows i x
  let L := P.flatMap row
  have rn (x : X) : row x ≠ [] := by
    intro h
    have len := congrArg List.length h
    simp [row] at len
  have distinct : L.Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro x _
      apply List.nodup_ofFn.mpr
      intro i j eq
      exact ((color i x).symm.trans (congrArg c eq)).trans (color j x)
    apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp np)
    intro x y h
    change List.Disjoint (row x) (row y)
    apply List.disjoint_iff_ne.mpr
    intro a ha b hb eq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    have ij : i=j := ((color i x).symm.trans (congrArg c eq)).trans (color j y)
    subst j
    exact h (inj i eq)
  have full (v : V) : v ∈ L := by
    obtain ⟨x,hx⟩ := cover v
    exact List.mem_flatMap.mpr ⟨x,all x,List.mem_ofFn.mpr ⟨c v,hx⟩⟩
  have ln := List.ne_nil_of_mem (full (rows 0 (P.head ne)))
  have steps : L.IsChain G.Adj := by
    have noempty : [] ∉ P.map row := by
      intro e
      obtain ⟨x,_,h⟩ := List.mem_map.mp e
      exact rn x h
    rw [show L = (P.map row).flatten from List.flatMap_def]
    apply (List.isChain_flatten noempty).mpr
    constructor
    · intro l hl
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
      exact List.isChain_ofFn.mpr (inside x)
    rw [List.isChain_map]
    apply List.IsChain.imp _ cross
    intro x y h
    have a : (row x).getLast? = some (rows 4 x) := by
      rw [List.getLast?_eq_some_getLast (rn x),List.getLast_ofFn]
      rfl
    have b : (row y).head? = some (rows 0 y) := by
      rw [List.head?_eq_some_head (rn y),List.head_ofFn]
      rfl
    simp [a,b,h]
  let p := Walk.ofSupport L ln steps
  have hp := Walk.support_ofSupport ln steps
  have path : p.IsPath := Walk.IsPath.mk' (hp.symm ▸ distinct)
  have first : L.head ln = rows 0 (P.head ne) := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head ln]
    have h : L = row (P.head ne) ++ P.tail.flatMap row := by
      rw [← List.flatMap_cons,List.cons_head_tail ne]
    rw [h,List.head?_append,List.head?_eq_some_head (rn _),List.head_ofFn]
    rfl
  have last : L.getLast ln = rows 4 (P.getLast ne) := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast ln]
    have h : L = P.dropLast.flatMap row ++ row (P.getLast ne) := by
      have h := congrArg (List.flatMap row) (List.dropLast_concat_getLast ne)
      simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h.symm
    rw [h,List.getLast?_append,List.getLast?_eq_some_getLast (rn _),List.getLast_ofFn]
    rfl
  have adj : G.Adj (L.getLast ln) (L.head ln) := by
    rw [first,last]
    exact closing
  have many : Function.Injective (fun i => rows i (P.head ne)) := by
    intro i j h
    exact (color _ _).symm.trans ((congrArg c h).trans (color _ _))
  have bound := Fintype.card_le_of_injective _ many
  rw [Fintype.card_fin] at bound
  have ham : p.IsHamiltonian := path.isHamiltonian_of_mem (fun x => hp.symm ▸ full x)
  refine ⟨_,Walk.cons adj p,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp only [Walk.getVert_cons_succ,Walk.tail_cons,Walk.isPath_copy,Walk.length_cons]
    exact ⟨path,by rw [ham.length_eq]; omega⟩
  · rw [Walk.length_cons,ham.length_eq]
    omega


/- Enumerate each fiber so that four consecutive pairs of enumerations
are matched. For the closing pair remove diagonal edges, which costs at
most one incoming and one outgoing edge per index. -/
set_option maxHeartbeats 1200000 in
theorem dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Fin 5) (m : ℕ) (pos : 0 < m)
    (sizes : ∀ i : Fin 5, (univ.filter fun x => color x = i).card = m)
    (deg : ∀ a, m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card ∧
      m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card) :
    ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  let S (i : Fin 5) := univ.filter fun v => color v = i
  let rep (i : Fin 5) : Fin m ≃ ↥(S i) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(S i) = m by
      rw [Fintype.card_coe]
      exact sizes i)).symm
  have col (i : Fin 5) (f : Fin m ≃ ↥(S i)) (x : Fin m) : color (f x).val = i :=
    (mem_filter.mp (f x).property).2
  have right (i : Fin 5) (f : Fin m ≃ ↥(S i)) (g : Fin m ≃ ↥(S (i+1))) (x : Fin m) :
      m+2 ≤ 2*(univ.filter fun y => G.Adj (f x).val (g y).val).card := by
    rw [lift_size _ g (G.Adj (f x).val)]
    convert (deg (f x).val).1 using 3
    ext v
    simp only [S,mem_filter,mem_univ,true_and,col i f x]
    exact and_comm
  have left (i : Fin 5) (f : Fin m ≃ ↥(S i)) (g : Fin m ≃ ↥(S (i+1))) (x : Fin m) :
      m+2 ≤ 2*(univ.filter fun y => G.Adj (f y).val (g x).val).card := by
    rw [lift_size _ f (fun v => G.Adj v (g x).val)]
    convert (deg (g x).val).2 using 3
    ext v
    simp only [S,mem_filter,mem_univ,true_and,col (i+1) g x,add_left_inj]
    exact ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩
  have step (i : Fin 5) (f : Fin m ≃ ↥(S i)) :
      ∃ g : Fin m ≃ ↥(S (i+1)), ∀ x, G.Adj (f x).val (g x).val := by
    obtain ⟨σ,h⟩ := hall_dense (fun x y => G.Adj (f x).val (rep (i+1) y).val)
      m (Fintype.card_fin m) (Fintype.card_fin m)
      (right i f (rep (i+1))) (left i f (rep (i+1)))
    exact ⟨σ.trans (rep (i+1)),h⟩
  let f0 := rep 0
  obtain ⟨f1,a⟩ := step 0 f0
  obtain ⟨f2,b⟩ := step 1 f1
  obtain ⟨f3,c⟩ := step 2 f2
  obtain ⟨f4,d⟩ := step 3 f3
  let f : ∀ i, Fin m ≃ ↥(S i) := fun i =>
    match i with
    | 0 => f0
    | 1 => f1
    | 2 => f2
    | 3 => f3
    | 4 => f4
  let rows (i : Fin 5) (x : Fin m) := (f i x).val
  have inj (i : Fin 5) : Function.Injective (rows i) :=
    fun _ _ h => (f i).injective (Subtype.ext h)
  have cover (v : V) : ∃ x, rows (color v) x = v := by
    obtain ⟨x,hx⟩ := (f (color v)).surjective ⟨v,mem_filter.mpr ⟨mem_univ v,rfl⟩⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  have inside (x : Fin m) (i : ℕ) (h : i+1<5) :
      G.Adj (rows ⟨i,by omega⟩ x) (rows ⟨i+1,h⟩ x) := by
    have hi : i ≤ 3 := by omega
    interval_cases i
    · exact a x
    · exact b x
    · exact c x
    · exact d x
  let E (x y : Fin m) := x ≠ y ∧ G.Adj (rows 4 x) (rows 0 y)
  let : DecidableRel E := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ G.Adj (rows 4 x) (rows 0 y)))
  let : NeZero m := ⟨pos.ne'⟩
  have out (x : Fin m) : Fintype.card (Fin m) ≤ 2*(univ.filter (E x)).card :=
    no_diagonal x (fun y => G.Adj (rows 4 x) (rows 0 y))
      (by rw [Fintype.card_fin]; exact right 4 (f 4) (f 0) x)
  have inc (x : Fin m) : Fintype.card (Fin m) ≤ 2*(univ.filter fun y => E y x).card := by
    have h := no_diagonal x (fun y => G.Adj (rows 4 y) (rows 0 x))
      (by rw [Fintype.card_fin]; exact left 4 (f 4) (f 0) x)
    simpa only [E,ne_comm] using h
  obtain ⟨P,⟨ne,nd,ch,closing⟩,all⟩ := directed (E := E) (fun x h => h.1 rfl) out inc
  exact concatenate color rows (fun i => col i (f i)) inj cover inside P nd all ne
    (ch.imp fun _ _ h => h.2) closing.2


end Gluing
end DensePentagon

set_option maxHeartbeats 1600000 in
/-- The coloring theorem. The bounds use only the minimum degree and the
largest order of an induced tree. In particular the step's extra connectivity,
independence and scattering hypotheses are unnecessary. -/
theorem hamiltonian_of_pentagon_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5) (k : ℕ)
    (hg : G.Connected) (hnb : ¬ G.IsBipartite)
    (hd : ∀ a, k ≤ (G.neighborFinset a).card)
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1) :
    ∃ r m : ℕ, 0 < r ∧ k = 2*r ∧ 0 < m ∧ m*(r+1) ≤ 2*r^2 ∧
      ((r = 1 ∧ m = 1) ∨ (2 ≤ r ∧ m+2 ≤ 2*r)) ∧
      (∀ i : Fin 5, (univ.filter fun x => color x = i).card = m) ∧
      (∀ a, (univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card = r ∧
        (univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card = r) ∧
      ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  classical
  have h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5 := by
    by_contra h
    exact hnb (bipartite_of_no_pentagon hg hd ht hc h)
  obtain ⟨r,m,pos,eq,pm,sz,fibers,deg⟩ := balanced_pentagon hg hd ht hc h5
  have cases : (r = 1 ∧ m = 1) ∨ (2 ≤ r ∧ m+2 ≤ 2*r) := by
    by_cases one : r = 1
    · subst r
      exact Or.inl ⟨rfl,by nlinarith⟩
    refine Or.inr ⟨by omega,?_⟩
    by_contra fail
    have b := Nat.mul_le_mul_right (r+1) (show 2*r ≤ m+1 by omega)
    have two : 2 ≤ r := by omega
    nlinarith
  refine ⟨r,m,pos,eq,pm,sz,cases,fibers,deg,?_⟩
  rcases cases with ⟨_,single⟩|⟨_,bound⟩
  · have inj : Function.Injective color := by
      intro x y e
      have h := card_le_one.mp ((fibers (color y)).trans single).le
      exact h x (mem_filter.mpr ⟨mem_univ _,e⟩) y (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    have onto : Function.Surjective color := by
      intro i
      obtain ⟨x,hx⟩ := card_pos.mp (pm.trans_eq (fibers i).symm)
      exact ⟨x,(mem_filter.mp hx).2⟩
    obtain ⟨a,p,cy,len⟩ := h5
    refine ⟨a,p,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cy,?_⟩⟩
    rw [Fintype.card_congr (Equiv.ofBijective color ⟨inj,onto⟩),Fintype.card_fin,len]
  · apply DensePentagon.dense G color m pm fibers
    intro a
    rw [(deg a).1,(deg a).2]
    exact ⟨bound,bound⟩

end PentagonColoring


#print axioms PentagonColoring.hamiltonian_of_pentagon_coloring
