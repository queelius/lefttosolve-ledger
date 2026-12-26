"""Assemble the complete Lean 4 reduction file eliminating connectivity 6 in
WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
Adapts the C++ iterative all-pentagons forest certificate of Shannon (Codex, GPT-6)
in ledger/evidence/wowii-199-pentagons/cycles.cpp and the Lean 4 k=5 proof framework
of ledger/proofs/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H1.lean.
"""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description="Assemble Lean 4 k=6 reduction for Conjecture 199.")
parser.add_argument("--data", type=Path, default=Path("k6_data.lean"), help="Certificate data file emitted by gen_c199_k6.cpp")
parser.add_argument("--out", type=Path, default=Path("WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.lean"))
args = parser.parse_args()
RAW_DATA = args.data.read_text(encoding="utf-8")

# Drop domCert3, dom3_ok, sc24..sc28, st24..st28, domCert4, dom4_ok:
# seeds 3 and 4 are exact pentagon reflections (dih 2 true) of seeds 1 and 0!
cut_idx = RAW_DATA.index("private def domCert3 : Cert :=")
DATA = RAW_DATA[:cut_idx]

# Ensure split theorems have generous heartbeats and zero unused simp args.
lines = DATA.splitlines()
out_lines = []
for line in lines:
    if line.startswith("private theorem "):
        prev = out_lines[-1] if out_lines else ""
        if not prev.startswith("set_option maxHeartbeats"):
            out_lines.append("set_option maxHeartbeats 16000000 in")
    out_lines.append(line)
DATA = "\n".join(out_lines) + "\n"
DATA = DATA.replace("simp only [covered, Bool.and_eq_true, and_true]", "simp only [covered, Bool.and_eq_true]")

HEADER = r"""import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
Eliminating connectivity six in the non-pentagon-colorable triangle-free step of
Written on the Wall II, Conjecture 199 (unrestricted graph order).

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
Adapts the induced-pentagon, minimum-degree and tree-order framework from our
connectivity-five proof (#325327) and parent reductions (#325766, selius-lab R2,
Apache-2.0), and formalizes the iterative all-pentagons and induced-forest
exclusion at minimum degree six from ledger/evidence/wowii-199-pentagons
(Shannon, Codex GPT-6).

Main unrestricted-order result proved inside this reduction (no_k6):
  Every connected finite simple triangle-free graph with minimum degree at least 6,
  containing a pentagon, with largest induced tree at most 8, has independence
  number at most 7 (in fact every pentagon dominates G, and no 8-independent set
  exists). This eliminates vertexConnectivity G = 6 completely and splits the
  remaining frontier cleanly into H1 (vertexConnectivity G = 7) and
  H2 (8 <= vertexConnectivity G).
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hmem : ∀ x : ↥(↑({v} : Finset V) : Set V), x.val = v :=
    fun x => Finset.mem_singleton.mp x.property
  let _ : Nonempty ↥(↑({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  let _ : Subsingleton ↥(↑({v} : Finset V) : Set V) :=
    ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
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

omit [Fintype V] in
private lemma no_triangle (htf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply htf {x, y, z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

private lemma deg_le_seven [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (ht : largestInducedTreeSize G ≤ 8) (v : V) :
    (G.neighborFinset v).card ≤ 7 := by
  let S := G.neighborFinset v
  have hdis : Disjoint S {v} := by
    rw [disjoint_singleton_right]
    simp [S]
  have hi : G.IsIndepSet (S : Set V) := by
    intro x hx y hy _ hxy
    exact no_triangle htf ((G.mem_neighborFinset v x).mp hx)
      ((G.mem_neighborFinset v y).mp hy) hxy
  have htree := tree_add_unique_leaves {v} S (singleton_isTree v) hdis hi (by
    intro x hx
    refine ⟨v, mem_singleton_self v, ((G.mem_neighborFinset v x).mp hx).symm, ?_⟩
    intro y hy _
    exact mem_singleton.mp hy)
  have hc := (card_le_largestInducedTreeSize htree).trans ht
  rw [card_union_of_disjoint hdis.symm, card_singleton] at hc
  dsimp only [S] at hc
  omega

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                exact no_triangle htf h1 hadj h2
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

/- Joining two disjoint induced trees across a unique bridge edge yields an induced tree. -/
omit [Fintype V] in
private def liftWalk {S T : Finset V} (hST : S ⊆ T) :
    ∀ {x y : ↥(↑S : Set V)}, (G.induce (↑S : Set V)).Walk x y →
      (G.induce (↑T : Set V)).Walk ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h q =>
    .cons (show (G.induce (↑T : Set V)).Adj ⟨x.1, hST x.2⟩ ⟨z.1, hST z.2⟩ from h) (liftWalk hST q)

omit [Fintype V] in
private lemma walk_no_cross {A B : Finset V} (_hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → (x.1 ∈ A ↔ y.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil => exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : a.1 ∈ A ↔ b.1 ∈ A := by
      constructor
      · intro haA
        by_contra hbA
        have hbB : b.1 ∈ B := (mem_union.mp b.2).resolve_left hbA
        obtain ⟨rfl, rfl⟩ := huniq a.1 haA b.1 hbB hab
        exact hne.1 rfl
      · intro hbA
        by_contra haA
        have haB : a.1 ∈ B := (mem_union.mp a.2).resolve_left haA
        obtain ⟨rfl, rfl⟩ := huniq b.1 hbA a.1 haB hab.symm
        exact hne.1 Sym2.eq_swap
    exact hstep.trans (ih hne.2)

omit [Fintype V] in
private lemma split_walk_at_edge {W : Type} {K : SimpleGraph W} {e : Sym2 W} :
    ∀ {x y : W} (p : K.Walk x y), p.edges.Nodup → e ∈ p.edges →
      ∃ a b : W, s(a, b) = e ∧
        (∃ q1 : K.Walk x a, e ∉ q1.edges) ∧
        (∃ q2 : K.Walk b y, e ∉ q2.edges)
  | _, _, .nil, _, he => by simp at he
  | x, _, .cons (v := z) h q, hnd, he => by
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact ⟨x, z, rfl, ⟨.nil, by simp⟩, ⟨q, hnd.1⟩⟩
    · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge q hnd.2 hmem
      have hxz : e ≠ s(x, z) := fun hs => hnd.1 (hs ▸ hmem)
      exact ⟨a, b, hab, ⟨.cons h q1, by rw [Walk.edges_cons, List.mem_cons, not_or]; exact ⟨hxz, hq1⟩⟩, ⟨q2, hq2⟩⟩

omit [Fintype V] in
private lemma support_mem_of_not_edge {A B : Finset V} (hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → ∀ z ∈ q.support, (z.1 ∈ A ↔ x.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : b.1 ∈ A ↔ a.1 ∈ A :=
      (walk_no_cross hdis hu hv huniq (.cons hab .nil)
        (by rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]; exact hne.1)).symm
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Iff.rfl
    · exact (ih hne.2 z hz').trans hstep

omit [Fintype V] [DecidableEq V] in
private def restrictWalk {S T : Finset V} :
    ∀ {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
      (hp : ∀ z ∈ p.support, z.1 ∈ S),
      (G.induce (↑S : Set V)).Walk
        ⟨x.1, hp x (Walk.start_mem_support p)⟩
        ⟨y.1, hp y (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := z) h q, hp =>
    .cons (show (G.induce (↑S : Set V)).Adj ⟨x.1, hp x (Walk.start_mem_support (.cons h q))⟩
        ⟨z.1, hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩ from h)
      (restrictWalk q (fun w hw => hp w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)))

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_support_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.support_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_edges_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.edges_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_length {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.length_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma isCycle_restrictWalk {S T : Finset V}
    {x : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x x)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) (hcyc : p.IsCycle) :
    (restrictWalk p hp).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hmap := restrictWalk_edges_map p hp
    have hnd : (p.edges.map (Sym2.map Subtype.val)).Nodup :=
      hcyc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd
  · intro hnil
    have hl := restrictWalk_length p hp
    rw [hnil, Walk.length_nil] at hl
    cases p with
    | nil => exact hcyc.ne_nil rfl
    | cons _ _ => simp at hl
  · have hmap : (restrictWalk p hp).support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
      rw [List.map_tail, List.map_tail, restrictWalk_support_map p hp]
    have hnd : (p.support.tail.map Subtype.val).Nodup :=
      hcyc.support_nodup.map Subtype.val_injective
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd

omit [Fintype V] in
private theorem isTree_union_bridge {A B : Finset V} (hdis : Disjoint A B)
    (hA : (G.induce (↑A : Set V)).IsTree) (hB : (G.induce (↑B : Set V)).IsTree)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    (G.induce (↑(A ∪ B) : Set V)).IsTree := by
  let H := G.induce (↑(A ∪ B) : Set V)
  let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
  let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
  let _ : Nonempty ↥(↑(A ∪ B) : Set V) := ⟨u'⟩
  have hreach_u : ∀ x : ↥(↑(A ∪ B) : Set V), H.Reachable x u' := by
    intro x
    rcases mem_union.mp x.2 with hxA | hxB
    · obtain ⟨q⟩ := hA.connected ⟨x.1, hxA⟩ ⟨u, hu⟩
      exact ⟨liftWalk subset_union_left q⟩
    · obtain ⟨q⟩ := hB.connected ⟨x.1, hxB⟩ ⟨v, hv⟩
      have q' : H.Walk x v' := liftWalk subset_union_right q
      exact ⟨q'.append (.cons (show H.Adj v' u' from huv.symm) .nil)⟩
  refine ⟨⟨fun x y => (hreach_u x).trans (hreach_u y).symm⟩, ?_⟩
  intro w p hp
  by_cases he : s(u', v') ∈ p.edges
  · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge p hp.edges_nodup he
    have hq21 : s(u', v') ∉ (q2.append q1).edges := by
      rw [Walk.edges_append, List.mem_append, not_or]
      exact ⟨hq2, hq1⟩
    have hiff := walk_no_cross hdis hu hv huniq (q2.append q1) hq21
    have hne : ¬ (u ∈ A ↔ v ∈ A) := by
      intro h
      exact Finset.disjoint_left.mp hdis (h.mp hu) hv
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hiff.symm
    · exact hne hiff
  · have hsame := support_mem_of_not_edge hdis hu hv huniq p he
    rcases mem_union.mp w.2 with hwA | hwB
    · have hall : ∀ z ∈ p.support, z.1 ∈ A := fun z hz => (hsame z hz).mpr hwA
      exact hA.isAcyclic _ (isCycle_restrictWalk p hall hp)
    · have hwNA : w.1 ∉ A := fun h => Finset.disjoint_left.mp hdis h hwB
      have hall : ∀ z ∈ p.support, z.1 ∈ B := fun z hz =>
        (mem_union.mp z.2).resolve_left (fun h => hwNA ((hsame z hz).mp h))
      exact hB.isAcyclic _ (isCycle_restrictWalk p hall hp)

/- Weighted path double-count at k = 6 (t(G) <= 8, alpha(G) >= 8). -/
private def path (k : Bool) (i : Fin 5) : Finset (Fin 5) :=
  if k then {i, i + 1, i + 2, i + 3} else {i, i + 1, i + 2}

private def cost (s e : Finset (Fin 5)) (k : Bool) (i : Fin 5) : ℕ :=
  if Disjoint e (path k i) ∧ (path k i ∩ s).card = 1 then 1 else 0

private def weight (s e : Finset (Fin 5)) : ℕ :=
  ∑ i, (2 * cost s e false i + cost s e true i)

set_option maxHeartbeats 2000000 in
private theorem cost_external : ∀ s : Finset (Fin 5),
    s.Nonempty → (∀ i ∈ s, i + 1 ∉ s) → weight s ∅ = 10 := by
  decide +kernel

private theorem cost_internal : ∀ j : Fin 5,
    weight (univ.filter fun i => i = j + 1 ∨ j = i + 1) {j} = 4 := by
  decide +kernel

private theorem cycle_alpha : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 1100000 in
omit [Fintype V] in
private lemma path_tree (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (k : Bool) (i : Fin 5) :
    (G.induce (↑((path k i).image v) : Set V)).IsTree := by
  have h1 : G.Adj (v i) (v (i + 1)) := (ha _ _).mpr (Or.inl rfl)
  have h2 : G.Adj (v (i + 1)) (v (i + 2)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have h3 : G.Adj (v (i + 2)) (v (i + 3)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have n2 : ¬ G.Adj (v i) (v (i + 2)) := by rw [ha]; fin_cases i <;> decide
  have ne : v i ≠ v (i + 2) := fun h => absurd (hv h) (by fin_cases i <;> decide)
  cases k
  · rw [show path false i = {i, i + 1, i + 2} from rfl, image_insert, image_insert, image_singleton]
    apply (induced_p2_isTree h2).induce_insert_of_unique_adj
      (show v i ∉ ({v (i + 1), v (i + 2)} : Finset V) by simp [h1.ne, ne]) (mem_insert_self _ _) h1
    intro y hy hiy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact (n2 hiy).elim
  · rw [show path true i = {i, i + 1, i + 2, i + 3} from rfl,
      image_insert, image_insert, image_insert, image_singleton]
    exact induced_p4_isTree h1 h2 h3 n2
      (by rw [ha]; fin_cases i <;> decide) (by rw [ha]; fin_cases i <;> decide)
      ne (fun h => absurd (hv h) (by fin_cases i <;> decide))
      (fun h => absurd (hv h) (by fin_cases i <;> decide))

variable [DecidableRel G.Adj]

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 5 → V) (x : V) :=
  univ.filter fun i => G.Adj x (v i)

private def place (v : Fin 5 → V) (x : V) := univ.filter fun i => v i = x

private lemma cost_path_le_eight (ht : largestInducedTreeSize G ≤ 8)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) (k : Bool) (i : Fin 5) :
    (∑ x ∈ I, cost (contacts G v x) (place v x) k i) + (path k i).card ≤ 8 := by
  let T := (path k i).image v
  let S := I.filter fun x =>
    Disjoint (place v x) (path k i) ∧ (path k i ∩ contacts G v x).card = 1
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨j, hj, hjx⟩ := mem_image.mp h
    exact Finset.disjoint_left.mp (mem_filter.mp hx).2.1
      (mem_filter.mpr ⟨mem_univ _, hjx⟩) hj
  have hsi : G.IsIndepSet (S : Set V) := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' := tree_add_unique_leaves T S (path_tree v hv ha k i) hd hsi (by
    intro x hx
    obtain ⟨j, hj⟩ := card_eq_one.mp (mem_filter.mp hx).2.2
    have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j :
      j ∈ path k i ∩ contacts G v x)
    refine ⟨v j, mem_image_of_mem _ hj'.1, (mem_filter.mp hj'.2).2, ?_⟩
    intro y hy hxy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    have hm : l ∈ path k i ∩ contacts G v x :=
      mem_inter.mpr ⟨hl, mem_filter.mpr ⟨mem_univ l, hxy⟩⟩
    rw [hj, mem_singleton] at hm
    rw [hm])
  have he := (card_le_largestInducedTreeSize ht').trans ht
  rw [card_union_of_disjoint hd.symm, show T.card = (path k i).card from
    card_image_of_injective _ hv, Nat.add_comm, show S.card = _ from card_filter _ _] at he
  exact he

private lemma dom_inter_eq_two (ht : largestInducedTreeSize G ≤ 8)
    (htf : G.CliqueFree 3) (hα : 8 ≤ G.indepNum)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hdom : ∀ x : V, ∃ i, G.Adj x (v i)) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ 8 ≤ I.card ∧ (I ∩ univ.image v).card = 2 := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hi := hI.isIndepSet
  have hc := G.maximumIndepSet_card_eq_indepNum I hI
  let C := univ.image v
  let J := univ.filter fun i => v i ∈ I
  have hj : J.card ≤ 2 := by
    apply cycle_alpha
    intro i hu hw
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hu).2 (mem_filter.mp hw).2 he.ne he
  have hic : (I ∩ C).card ≤ 2 := by
    have hsub : I ∩ C ⊆ J.image v := by
      intro x hx
      obtain ⟨hi', hm⟩ := mem_inter.mp hx
      obtain ⟨i, hu, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, hi'⟩)
    exact (card_le_card hsub).trans (card_image_le.trans hj)
  have hw (x : V) : weight (contacts G v x) (place v x) + (if x ∈ C then 6 else 0) = 10 := by
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hp : place v (v j) = {j} := by ext; simp [place, hv.eq_iff]
      have hm : contacts G v (v j) = univ.filter fun i => i = j + 1 ∨ j = i + 1 := by
        ext; simp [contacts, ha]
      rw [hp, hm, cost_internal]
    · have hp : place v x = ∅ := by
        ext i
        have hn : v i ≠ x := fun he => hx (mem_image.mpr ⟨i, mem_univ _, he⟩)
        simp [place, hn]
      rw [hp, if_neg hx, Nat.add_zero]
      apply cost_external
      · obtain ⟨j, hj'⟩ := hdom x
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj'⟩⟩
      · intro i hi' hj'
        exact no_triangle htf (mem_filter.mp hi').2 (mem_filter.mp hj').2
          ((ha i (i + 1)).mpr (Or.inl rfl))
  have hup : (∑ x ∈ I, weight (contacts G v x) (place v x)) ≤ 70 := by
    unfold weight
    rw [sum_comm]
    have hb : ∀ k i, (path k i).card = if k then 4 else 3 := by decide +kernel
    have h70 : 70 = ∑ _i : Fin 5, (14 : ℕ) := by simp
    rw [h70]
    refine sum_le_sum fun i _ => ?_
    rw [sum_add_distrib, ← mul_sum]
    have h3 := cost_path_le_eight ht v hv ha I hi false i
    have h4 := cost_path_le_eight ht v hv ha I hi true i
    rw [hb] at h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte] at h3 h4
    omega
  have hsum := sum_congr (s₁ := I) rfl (fun x _ => hw x)
  rw [sum_add_distrib, sum_ite_mem] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  have hic_eq : (I ∩ C).card = 2 := by omega
  exact ⟨I, hi, by omega, hic_eq⟩

omit [DecidableEq V] in
private lemma boundary (hg : G.Connected) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hf : ∃ x : V, ∀ i, ¬ G.Adj x (v i)) :
    ∃ x y : V, (∀ i, ¬ G.Adj x (v i)) ∧ G.Adj x y ∧ ∃ i, G.Adj y (v i) := by
  obtain ⟨a, ha'⟩ := hf
  by_contra hn
  have spread (b : V) : ∀ i, ¬ G.Adj b (v i) := by
    have hr := (G.reachable_iff_reflTransGen a b).mp (hg a b)
    induction hr with
    | refl => exact ha'
    | tail _ he ih => exact fun i h => hn ⟨_, _, ih, he, i, h⟩
  exact spread (v 0) (0 + 1) ((ha _ _).mpr (Or.inl rfl))

/- Dihedral action on C5 contact masks and canonical missed-seed tuples. -/
private def validMasks : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20]
private def singMasks  : List ℕ := [0, 1, 2, 4, 8, 16]
private def domMasks   : List ℕ := [2, 8, 10, 16, 18]

private def dih (a : Fin 5) (flip : Bool) (i : Fin 5) : Fin 5 :=
  if flip then a - i else a + i

private theorem dih_inj : ∀ a : Fin 5, ∀ flip : Bool, Function.Injective (dih a flip) := by
  intro a flip i j h
  fin_cases a <;> cases flip <;> fin_cases i <;> fin_cases j <;> simp [dih] at h ⊢

private theorem dih_adj : ∀ a : Fin 5, ∀ flip : Bool, ∀ i j : Fin 5,
    (dih a flip j = dih a flip i + 1 ∨ dih a flip i = dih a flip j + 1) ↔
      (j = i + 1 ∨ i = j + 1) := by
  decide +kernel

private def pullRot1 : ℕ → ℕ
  | 0 => 0 | 1 => 16 | 2 => 1 | 4 => 2 | 5 => 18 | 8 => 4
  | 9 => 20 | 10 => 5 | 16 => 8 | 18 => 9 | 20 => 10 | _ => 0

private def pullFlip0 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 16 | 4 => 8 | 5 => 9 | 8 => 4
  | 9 => 5 | 10 => 20 | 16 => 2 | 18 => 18 | 20 => 10 | _ => 0

private def pullRot : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => pullRot1 m
  | 2, m => pullRot1 (pullRot1 m)
  | 3, m => pullRot1 (pullRot1 (pullRot1 m))
  | 4, m => pullRot1 (pullRot1 (pullRot1 (pullRot1 m)))
  | _, _ => 0

private def pullMask (a : ℕ) (flip : Bool) (m : ℕ) : ℕ :=
  let r := pullRot a m
  if flip then pullFlip0 r else r

private def dihActions : List (ℕ × Bool) :=
  [(0, false), (1, false), (2, false), (3, false), (4, false),
   (0, true), (1, true), (2, true), (3, true), (4, true)]

private lemma nat_beq_true (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl
private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.beq_eq.mp h')
private lemma nat_ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.ble_eq.mp h')

private def insertSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertSort x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSort x (sortList xs)

private def insertBy {α : Type} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

private def sortByKey {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortByKey key xs)

private lemma perm_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma perm_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (perm_insertBy key x (sortByKey key xs)).trans (ih.cons x)

private lemma map_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).map key = insertSort (key x) (l.map key) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertBy, List.map_cons, insertSort]
    by_cases h : key x ≤ key y
    · simp [h, Nat.ble_eq]
    · have hf : Nat.ble (key x) (key y) = false := nat_ble_false h
      simp [h, hf, ih]

private lemma map_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).map key = sortList (l.map key) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortByKey, List.map_cons, sortList, map_insertBy, ih]

private def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if Nat.beq x y then lexLe xs ys else Nat.ble x y

private def minLex : List (List ℕ) → List ℕ
  | [] => []
  | [x] => x
  | x :: xs =>
    let m := minLex xs
    if lexLe x m then x else m

private def canon6 (xs : List ℕ) : List ℕ :=
  minLex (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2)))

/- 44-bit packed histogram keys for O(1) sub-multiset testing in checkMissFast. -/
private def maskWeight : ℕ → ℕ
  | 0 => 0x1 | 1 => 0x10 | 2 => 0x100 | 4 => 0x1000 | 5 => 0x10000
  | 8 => 0x100000 | 9 => 0x1000000 | 10 => 0x10000000 | 16 => 0x100000000
  | 18 => 0x1000000000 | 20 => 0x10000000000 | _ => 0

private def maskKey : List ℕ → ℕ
  | [] => 0
  | m :: ms => maskWeight m + maskKey ms

private def subKey (a b : ℕ) : Bool :=
  Nat.beq ((b + 0x88888888888 - a) &&& 0x88888888888) 0x88888888888

private lemma pullMask_inv : ∀ a : Fin 5, ∀ flip : Bool,
    ∃ p ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask a.val flip m) = m := by
  decide +kernel

private lemma pullMask_valid : ∀ a : Fin 5, ∀ flip : Bool, ∀ m ∈ validMasks,
    pullMask a.val flip m ∈ validMasks := by
  decide +kernel

private lemma pullMask_sing : ∀ a : Fin 5, ∀ m ∈ singMasks,
    pullMask a.val false m ∈ singMasks := by
  decide +kernel

private lemma pullMask_pair_to_five : ∀ m ∈ validMasks, m ∉ singMasks →
    ∃ a : Fin 5, pullMask a.val false m = 5 := by
  decide +kernel

private lemma pullMask_sing_to_one : ∀ m ∈ singMasks, m ≠ 0 →
    ∃ a : Fin 5, pullMask a.val false m = 1 := by
  decide +kernel

private lemma minLex_mem : ∀ {l : List (List ℕ)}, l ≠ [] → minLex l ∈ l
  | [], h => (h rfl).elim
  | [x], _ => List.mem_singleton_self x
  | x :: y :: xs, _ => by
    simp only [minLex]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (minLex_mem (List.cons_ne_nil y xs))

private lemma canon6_mem (xs : List ℕ) :
    ∃ p ∈ dihActions, canon6 xs = sortList (xs.map (pullMask p.1 p.2)) := by
  have hne : (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2))) ≠ [] := by
    simp [dihActions]
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (minLex_mem hne)
  exact ⟨p, hp, he.symm⟩

private lemma count_insertSort (x a : ℕ) (l : List ℕ) :
    (insertSort x l).count a = (x :: l).count a := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp only [List.count_cons, ih]
      omega

private lemma count_sortList (a : ℕ) (l : List ℕ) : (sortList l).count a = l.count a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sortList, count_insertSort, List.count_cons, List.count_cons, ih]

private lemma length_insertSort (x : ℕ) (l : List ℕ) : (insertSort x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp [ih]

private lemma length_sortList (l : List ℕ) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sortList, length_insertSort, ih, List.length_cons]

private lemma mem_insertSort {x a : ℕ} {l : List ℕ} :
    a ∈ insertSort x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    simp only [insertSort]
    split
    · simp
    · simp [ih, or_left_comm]

private lemma mem_sortList {a : ℕ} {l : List ℕ} : a ∈ sortList l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, mem_insertSort, ih]

private lemma sorted_insertSort {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertSort]
    split
    · rename_i hxy
      have hle : x ≤ y := Nat.ble_eq.mp hxy
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact hle.trans (hl.1 z hz')
    · rename_i hxy
      have hgt : y < x := by
        have hnf : ¬ x ≤ y := fun h => hxy (Nat.ble_eq.mpr h)
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      rcases mem_insertSort.mp hz with rfl | hz'
      · omega
      · exact hl.1 z hz'

private lemma sorted_sortList (l : List ℕ) : (sortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact sorted_insertSort ih

private lemma sortList_perm_eq {xs ys : List ℕ} (h : xs.Perm ys) :
    sortList xs = sortList ys := by
  have hcnt : ∀ a, (sortList xs).count a = (sortList ys).count a := by
    intro a
    rw [count_sortList, count_sortList]
    exact List.perm_iff_count.mp h a
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sorted_sortList _) (sorted_sortList _) (List.perm_iff_count.mpr hcnt)

private lemma canon6_perm {xs ys : List ℕ} (h : xs.Perm ys) : canon6 xs = canon6 ys := by
  unfold canon6
  congr 1
  apply List.map_congr_left
  intro p _
  exact sortList_perm_eq (h.map _)

private lemma lexLe_refl (l : List ℕ) : lexLe l l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lexLe, ih]

private lemma lexLe_trans {a b c : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b c = true) :
    lexLe a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      cases c with
      | nil => simp [lexLe] at h2
      | cons z zs =>
        simp only [lexLe] at h1 h2 ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [nat_beq_true, ↓reduceIte] at h1
          by_cases hyz : x = z
          · subst hyz
            simp only [nat_beq_true, ↓reduceIte] at h2 ⊢
            exact ih h1 h2
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact h2
        · simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h1
          by_cases hyz : y = z
          · subst hyz
            simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            exact h1
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h2
            have hxz : x ≠ z := by omega
            simp only [nat_beq_false hxz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            omega

private lemma lexLe_total (a b : List ℕ) : lexLe a b = true ∨ lexLe b a = true := by
  induction a generalizing b with
  | nil => left; rfl
  | cons x xs ih =>
    cases b with
    | nil => right; rfl
    | cons y ys =>
      simp only [lexLe]
      by_cases hxy : x = y
      · subst hxy; simp only [nat_beq_true, ↓reduceIte]; exact ih ys
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq]
        omega

private lemma lexLe_antisymm {a b : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b a = true) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp [lexLe] at h2
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      simp only [lexLe] at h1 h2
      by_cases hxy : x = y
      · subst hxy
        simp only [nat_beq_true, ↓reduceIte] at h1 h2
        rw [ih h1 h2]
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq] at h1 h2
        omega

private lemma minLex_le : ∀ {l : List (List ℕ)} {x : List ℕ}, x ∈ l → lexLe (minLex l) x = true
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    rw [List.mem_singleton.mp hx]; exact lexLe_refl a
  | a :: b :: xs, x, hx => by
    simp only [minLex]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact lexLe_refl _
      · rename_i h
        rcases lexLe_total _ (minLex (b :: xs)) with h1 | h2
        · exact (h h1).elim
        · exact h2
    · have hm := minLex_le hx'
      split
      · rename_i h; exact lexLe_trans h hm
      · exact hm

private lemma pullMask_comp : ∀ p ∈ dihActions, ∀ q ∈ dihActions,
    ∃ r ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask q.1 q.2 m) = pullMask r.1 r.2 m := by
  decide +kernel

private lemma canon6_dih_inv {xs : List ℕ} (hxs : ∀ m ∈ xs, m ∈ validMasks)
    (a : Fin 5) (flip : Bool) :
    canon6 (xs.map (pullMask a.val flip)) = canon6 xs := by
  have ha_mem : (a.val, flip) ∈ dihActions := by
    fin_cases a <;> cases flip <;> decide
  have hle1 : lexLe (canon6 xs) (canon6 (xs.map (pullMask a.val flip))) = true := by
    obtain ⟨p, hp, hcp⟩ := canon6_mem (xs.map (pullMask a.val flip))
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp p hp (a.val, flip) ha_mem
    have hEq : canon6 (xs.map (pullMask a.val flip)) = sortList (xs.map (pullMask r.1 r.2)) := by
      rw [hcp, List.map_map]
      congr 1
      exact List.map_congr_left fun m hm => hcomp m (hxs m hm)
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hle2 : lexLe (canon6 (xs.map (pullMask a.val flip))) (canon6 xs) = true := by
    obtain ⟨q, hq, hcq⟩ := canon6_mem xs
    obtain ⟨inv, hinv_mem, hinv_eq⟩ := pullMask_inv a flip
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp q hq inv hinv_mem
    have hEq : canon6 xs = sortList ((xs.map (pullMask a.val flip)).map (pullMask r.1 r.2)) := by
      rw [hcq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro m hm
      have hvm := pullMask_valid a flip m (hxs m hm)
      simp only [Function.comp_apply]
      rw [← hcomp _ hvm, hinv_eq m (hxs m hm)]
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact lexLe_antisymm hle2 hle1

private lemma maskKey_eq_sum (xs : List ℕ) (hxs : ∀ m ∈ xs, m ∈ validMasks) :
    maskKey xs = ∑ i : Fin 11, xs.count (validMasks.getD i.val 0) * 16 ^ i.val := by
  induction xs with
  | nil => simp [maskKey]
  | cons m ms ih =>
    have h1 : maskWeight m =
        ∑ i : Fin 11, (if m == validMasks.getD i.val 0 then 1 else 0) * 16 ^ i.val := by
      have hm := hxs m List.mem_cons_self
      simp only [validMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [maskWeight, Fin.sum_univ_succ, validMasks]
    rw [maskKey, h1, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [List.count_cons, Nat.add_mul]
    by_cases he : m = validMasks.getD i.val 0
    · simp [he]; omega
    · simp [Nat.add_comm]

private lemma subKey_of_count_le {a b : List ℕ}
    (ha : ∀ m ∈ a, m ∈ validMasks) (hb : ∀ m ∈ b, m ∈ validMasks)
    (hle : ∀ m ∈ validMasks, a.count m ≤ b.count m) (hblen : b.length ≤ 6) :
    subKey (maskKey a) (maskKey b) = true := by
  let c : ℕ → ℕ := fun i => 8 + b.count (validMasks.getD i 0) - a.count (validMasks.getD i 0)
  have hvm_all : ∀ i < 11, validMasks.getD i 0 ∈ validMasks := by
    intro i hi; interval_cases i <;> decide
  have hc_bd : ∀ i < 11, 8 ≤ c i ∧ c i < 16 := by
    intro i hi
    have h1 := hle _ (hvm_all i hi)
    have h2 : b.count (validMasks.getD i 0) ≤ 6 := (List.count_le_length).trans hblen
    dsimp only [c]
    omega
  have h8 : (0x88888888888 : ℕ) = ∑ i ∈ range 11, 8 * 16 ^ i := by
    norm_num [Finset.sum_range_succ]
  have hka : maskKey a = ∑ i ∈ range 11, a.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum a ha, Fin.sum_univ_eq_sum_range (fun i => a.count (validMasks.getD i 0) * 16 ^ i)]
  have hkb : maskKey b = ∑ i ∈ range 11, b.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum b hb, Fin.sum_univ_eq_sum_range (fun i => b.count (validMasks.getD i 0) * 16 ^ i)]
  have hdiff : maskKey b + 0x88888888888 - maskKey a = ∑ i ∈ range 11, c i * 16 ^ i := by
    rw [hkb, h8, hka, ← sum_add_distrib]
    apply Nat.sub_eq_of_eq_add
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi11 : i < 11 := mem_range.mp hi
    have hle_i := hle _ (hvm_all i hi11)
    dsimp only [c]
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  unfold subKey
  rw [Nat.beq_eq, hdiff]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases ht : (0x88888888888 : ℕ).testBit t = true
  · rw [ht, Bool.and_true]
    have ht_lt : t < 44 := by
      by_contra hge
      have hlt : (0x88888888888 : ℕ) < 2 ^ 44 := by norm_num
      rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at ht
      simp at ht
    have ht_mod : t % 4 = 3 := by
      have hdec : (List.range 44).all (fun k => !(0x88888888888 : ℕ).testBit k || (k % 4 == 3)) = true := by
        decide +kernel
      have hmem := (List.all_eq_true.mp hdec) t (List.mem_range.mpr ht_lt)
      simpa [ht] using hmem
    set q := t / 4
    have hq : q < 11 := by omega
    have ht_eq : t = 4 * q + 3 := by omega
    have hlow : ∑ i ∈ range q, c i * 16 ^ i < 16 ^ q := by
      have aux : ∀ m ≤ 11, ∑ i ∈ range m, c i * 16 ^ i < 16 ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ]
          have hcm := (hc_bd m (by omega)).2
          have hprev := ihm (by omega)
          have hpow : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
          have hle : c m * 16 ^ m ≤ 15 * 16 ^ m := Nat.mul_le_mul_right (16 ^ m) (by omega)
          omega
      exact aux q hq.le
    have hsplit : ∑ i ∈ range 11, c i * 16 ^ i =
        (∑ i ∈ range q, c i * 16 ^ i) + c q * 16 ^ q +
        16 ^ (q + 1) * (∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j) := by
      have h1 : ∑ i ∈ range 11, c i * 16 ^ i =
          (∑ i ∈ range (q + 1), c i * 16 ^ i) +
          ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ (q + 1 + j) := by
        rw [← sum_range_add, Nat.add_sub_cancel' (by omega)]
      rw [h1, sum_range_succ, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.pow_add]; ring
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ht_eq]
    have h2p : 2 ^ (4 * q + 3) = 8 * 16 ^ q := by
      rw [Nat.pow_add, Nat.pow_mul]; norm_num; ring
    have h16p : 16 ^ (q + 1) = 2 * (8 * 16 ^ q) := by
      rw [Nat.pow_succ]; ring
    rw [h2p, h16p]
    set L := ∑ i ∈ range q, c i * 16 ^ i
    set H := ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j
    have hcq := hc_bd q hq
    have hdiv : (L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H) / (8 * 16 ^ q) = 1 + 2 * H := by
      have hpos : 0 < 8 * 16 ^ q := by positivity
      have heq : L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H =
          (L + (c q - 8) * 16 ^ q) + (8 * 16 ^ q) * (1 + 2 * H) := by
        have : c q * 16 ^ q = (c q - 8) * 16 ^ q + 8 * 16 ^ q := by
          rw [← Nat.add_mul]; congr 1; omega
        linarith
      rw [heq, Nat.add_mul_div_left _ _ hpos]
      have hrem : L + (c q - 8) * 16 ^ q < 8 * 16 ^ q := by nlinarith
      rw [Nat.div_eq_of_lt hrem, Nat.zero_add]
    rw [hdiv]
    omega
  · have htf : (0x88888888888 : ℕ).testBit t = false := Bool.eq_false_iff.mpr ht
    simp [htf]

/- Finite labelled graphs, trees, forests, and fast kernel certificate verifier for k = 6. -/
private abbrev Rows := ℕ → ℕ

private def extend (r : Rows) (n m : ℕ) : Rows :=
  fun j => if Nat.beq j n then m else r j

private def edge (r : Rows) (i j : ℕ) : Bool :=
  if Nat.beq i j then false
  else if Nat.ble i j then (r j).testBit i
  else (r i).testBit j

private def neighbours (r : Rows) (n u : ℕ) : List ℕ :=
  (List.range n).filter (edge r u)

private def nbMask (r : Rows) (n i : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => if edge r i j then acc ||| 2 ^ j else acc) 0

private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, w => (w % 16) :: unpack d (w / 16)

private lemma length_unpack (d w : ℕ) : (unpack d w).length = d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp [unpack, ih]

private def isTreeOrder (r : Rows) (n : ℕ) : List ℕ → Bool
  | [] => false
  | i :: rest => Nat.ble (i + 1) n &&
    (rest.isEmpty || (!rest.contains i &&
      ((rest.filter (edge r i)).length == 1) && isTreeOrder r n rest))

private def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

private lemma nodup_of_nodupB {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

private def splitByMask (b : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | _, [], acc => [acc.reverse]
  | _, [x], acc => [(x :: acc).reverse]
  | p, x :: xs, acc =>
    if b.testBit p then (x :: acc).reverse :: splitByMask b (p + 1) xs []
    else splitByMask b (p + 1) xs (x :: acc)

private def unpackForest (code : ℕ) : List (List ℕ) :=
  splitByMask (code / 2 ^ 32) 0 (unpack 8 (code % 2 ^ 32)) []

private lemma flatten_splitByMask (b : ℕ) :
    ∀ (p : ℕ) (xs acc : List ℕ), (splitByMask b p xs acc).flatten.length = acc.length + xs.length
  | _, [], acc => by simp [splitByMask]
  | _, [x], acc => by simp [splitByMask]
  | p, x :: y :: ys, acc => by
    simp only [splitByMask]
    split
    · simp only [List.flatten_cons, List.length_append, List.length_reverse, List.length_cons]
      rw [flatten_splitByMask b (p + 1) (y :: ys) []]
      simp; omega
    · rw [flatten_splitByMask b (p + 1) (y :: ys) (x :: acc)]
      simp; omega

private lemma length_flatten_unpackForest (code : ℕ) :
    (unpackForest code).flatten.length = 8 := by
  unfold unpackForest
  rw [flatten_splitByMask, length_unpack]
  rfl

private def noCrossEdges (r : Rows) : List (List ℕ) → Bool
  | [] => true
  | c :: cs =>
    cs.all (fun c' => c.all fun x => c'.all fun y => !edge r x y) && noCrossEdges r cs

private def validForest (r : Rows) (n : ℕ) (comps : List (List ℕ)) : Bool :=
  nodupB comps.flatten &&
  comps.all (isTreeOrder r n) &&
  noCrossEdges r comps

private def compMask (c : List ℕ) : ℕ :=
  c.foldl (fun a v => a ||| 2 ^ v) 0

private def forestKillsMask (fms : List ℕ) (m : ℕ) : Bool :=
  fms.all fun cm =>
    let x := m &&& cm
    !Nat.beq x 0 && Nat.beq (x &&& (x - 1)) 0

private def forestKills (comps : List (List ℕ)) (m : ℕ) : Bool :=
  comps.all fun c => (c.filter fun v => m.testBit v).length == 1

private def popCountAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc => popCountAux n (m / 2) (acc + m % 2)

private def twinReqFor (nbs : List ℕ) (u i : ℕ) : ℕ :=
  let ni := nbs.getD i 0
  (List.range i).foldl (fun acc j =>
    if !Nat.beq j u && Nat.beq (nbs.getD j 0) ni then acc ||| 2 ^ j else acc) 0

private def masksFast (dom : Bool) (r : Rows) (nbs : List ℕ) (forb u : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | i + 1 =>
    let prev := masksFast dom r nbs forb u i
    let cur :=
      if Nat.beq i u then
        let ri := r i
        let bit := 2 ^ i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
      else if forb.testBit i then
        prev
      else
        let ri := r i
        let bit := 2 ^ i
        let treq := twinReqFor nbs u i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
            [mc, (mc.1 ||| bit, mc.2 + 1)]
          else [mc]
    if dom && Nat.beq i 4 then cur.filter fun mc => !Nat.beq mc.1 0 else cur

private def forbMaskFast (nbs : List ℕ) (n u : ℕ) : ℕ :=
  let nu := nbs.getD u 0
  (List.range n).foldl (fun acc i =>
    if Nat.ble 7 (popCountAux n (nbs.getD i 0) 0) || nu.testBit i then acc ||| 2 ^ i else acc) 0

private def isTwinCanonWith (nbs : List ℕ) (n u m : ℕ) : Bool :=
  (List.range n).all fun i =>
    if i == u || !m.testBit i then true
    else
      let ni := nbs.getD i 0
      (List.range i).all fun j =>
        if j == u || nbs.getD j 0 != ni then true else m.testBit j

private def isTwinCanon (r : Rows) (n u m : ℕ) : Bool :=
  isTwinCanonWith ((List.range n).map (nbMask r n)) n u m

private def validCanonMasks (dom : Bool) (r : Rows) (n u : ℕ) : List ℕ :=
  let nbs := (List.range n).map (nbMask r n)
  let forb := forbMaskFast nbs n u
  (masksFast dom r nbs forb u n).map Prod.fst

private def contactOn (r : Rows) (c0 c1 c2 c3 c4 w : ℕ) : ℕ :=
  (if edge r w c0 then 1 else 0) +
  (if edge r w c1 then 2 else 0) +
  (if edge r w c2 then 4 else 0) +
  (if edge r w c3 then 8 else 0) +
  (if edge r w c4 then 16 else 0)

private def checkMissFast (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) (r : Rows) (n pk : ℕ) : Bool :=
  let c0 := pk % 16
  let c1 := (pk / 16) % 16
  let c2 := (pk / 256) % 16
  let c3 := (pk / 4096) % 16
  let c4 := (pk / 65536) % 16
  let u  := (pk / 1048576) % 16
  let dr := (pk / 16777216) % 16
  let cyc := [c0, c1, c2, c3, c4]
  cyc.all (fun x => Nat.ble (x + 1) n) &&
  nodupB cyc &&
  edge r c0 c1 && edge r c1 c2 && edge r c2 c3 && edge r c3 c4 && edge r c4 c0 &&
  Nat.ble (u + 1) n &&
  cyc.all (fun x => !edge r u x) &&
  if dom then true
  else
    let nbs := neighbours r n u
    if Nat.ble nbs.length 6 then
      let M := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let mKeys := dihActions.map fun p => maskKey (M.map (pullMask p.1 p.2))
      M.any (fun m => !Nat.beq m 0) && !mKeys.any fun mk => liveKeys.any fun sk => subKey mk sk
    else if Nat.beq nbs.length 7 then
      Nat.ble (dr + 1) 7 &&
      let M := (nbs.eraseIdx dr).map (contactOn r c0 c1 c2 c3 c4)
      M.any (fun m => !Nat.beq m 0) && !live.contains (canon6 M)
    else false

private inductive Cert
  | tree (order : ℕ)
  | miss (pack : ℕ)
  | ask (vertex : ℕ) (forests : List ℕ) (subtrees : List Cert)

private def covered {α : Type} (p : ℕ → α → Bool) : List ℕ → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | [m], c :: _ => p m c
  | m :: ms, c :: cs => p m c && covered p ms cs

private def verifyAux (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) :
    ℕ → Rows → ℕ → Cert → Bool
  | 0, _, _, _ => false
  | _ + 1, r, n, .tree w => isTreeOrder r n (unpack 9 w)
  | _ + 1, r, n, .miss pk => checkMissFast dom live liveKeys r n pk
  | d + 1, r, n, .ask u fs cs =>
    Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
    let fComps := fs.map unpackForest
    fComps.all (validForest r n) &&
    let fMasks := fComps.map (·.map compMask)
    let surv := (validCanonMasks dom r n u).filter fun m =>
      !fMasks.any fun fm => forestKillsMask fm m
    covered (fun m c => verifyAux dom live liveKeys d (extend r n m) (n + 1) c) surv cs

private def verify (dom : Bool) (live : List (List ℕ)) (d : ℕ) (r : Rows) (n : ℕ) (c : Cert) : Bool :=
  verifyAux dom live (if dom then [] else live.map maskKey) d r n c

private lemma verify_ask_split {dom : Bool} {live : List (List ℕ)} {d : ℕ} {r : Rows} {n u : ℕ}
    {fs : List ℕ} {cs : List Cert} {surv : List ℕ}
    (hhead : (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
      (fs.map unpackForest).all (validForest r n)) = true)
    (hsurv : ((validCanonMasks dom r n u).filter fun m =>
      !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) = surv)
    (hcov : covered (fun m c => verify dom live d (extend r n m) (n + 1) c) surv cs = true) :
    verify dom live (d + 1) r n (.ask u fs cs) = true := by
  change (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
    ((fs.map unpackForest).all (validForest r n) &&
     covered (fun m c => verify dom live d (extend r n m) (n + 1) c)
       ((validCanonMasks dom r n u).filter fun m =>
         !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) cs)) = true
  rw [hsurv, hcov, Bool.and_true]
  exact hhead

/- Prefix-tree verifier for initial missed-seed 9-trees (avoids canon6 on dead tuples). -/
private inductive InitCert
  | tree (order : ℕ)
  | surv
  | branch (cs : List InitCert)

private def verifyInitGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n (m + 32)) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitGo rec r n chosen ms cs
  | _, _ => false

private def verifyInit (live : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .tree w => isTreeOrder r n (unpack 9 w)
  | 0, _, _, chosen, _, .surv => live.contains (canon6 chosen)
  | _ + 1, _, _, _, _, .surv => false
  | 0, _, _, _, _, .branch _ => false
  | rem + 1, r, n, chosen, alpha, .branch cs =>
    verifyInitGo (verifyInit live rem) r n chosen alpha cs

/- Soundness of Labelled embeddings, trees, forests, twin symmetry, and checkMissFast. -/
private structure Labelled (G : SimpleGraph V) (r : Rows) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i < n, ∀ j < n, edge r i j = true ↔ G.Adj (f i) (f j)

private lemma edge_self (r : Rows) (i : ℕ) : edge r i i = false := by
  simp [edge]

private lemma edge_of_lt (r : Rows) {i j : ℕ} (h : i < j) :
    edge r i j = (r j).testBit i := by
  have h1 : Nat.beq i j = false := nat_beq_false (Nat.ne_of_lt h)
  have h2 : Nat.ble i j = true := Nat.ble_eq.mpr h.le
  simp [edge, h1, h2]

private lemma edge_symm (r : Rows) (i j : ℕ) : edge r i j = edge r j i := by
  unfold edge
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : i ≤ j
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = true := Nat.ble_eq.mpr hle
      have h4 : Nat.ble j i = false := nat_ble_false (by omega)
      simp [h1, h2, h3, h4]
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = false := nat_ble_false (by omega)
      have h4 : Nat.ble j i = true := Nat.ble_eq.mpr (by omega)
      simp [h1, h2, h3, h4]

private lemma extend_self (r : Rows) (n m : ℕ) : extend r n m n = m := by
  simp [extend]

private lemma extend_ne (r : Rows) {n j : ℕ} (h : j ≠ n) (m : ℕ) : extend r n m j = r j := by
  simp [extend, nat_beq_false h]

private lemma edge_extend_lt (r : Rows) {n i j : ℕ} (hi : i < n) (hj : j < n) (m : ℕ) :
    edge (extend r n m) i j = edge r i j := by
  simp [edge, extend_ne r hi.ne, extend_ne r hj.ne]

private lemma foldl_or_bit (p : ℕ → Bool) :
    ∀ (l : List ℕ) (acc i : ℕ),
      (l.foldl (fun a j => if p j then a ||| 2 ^ j else a) acc).testBit i =
        (acc.testBit i || (l.contains i && p i)) := by
  intro l
  induction l with
  | nil => intro acc i; simp
  | cons x xs ih =>
    intro acc i
    simp only [List.foldl_cons, ih]
    by_cases hpx : p x = true
    · rw [if_pos hpx, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hxi : x = i
      · subst hxi; simp [hpx]
      · simp [hxi, Ne.symm hxi]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      rw [if_neg hpx]
      by_cases hxi : x = i
      · subst hxi; simp [hpxf]
      · simp [Ne.symm hxi]

private lemma nbMask_testBit (r : Rows) (n i j : ℕ) :
    (nbMask r n i).testBit j = (decide (j < n) && edge r i j) := by
  unfold nbMask
  rw [foldl_or_bit (edge r i) (List.range n) 0 j]
  simp [List.mem_range]

private lemma testBit_div_two (m j : ℕ) : (m / 2).testBit j = m.testBit (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, Nat.pow_succ']

private lemma popCountAux_eq : ∀ (k m acc : ℕ),
    popCountAux k m acc = acc + ((List.range k).filter fun j => m.testBit j).length
  | 0, _, acc => by simp [popCountAux]
  | k + 1, m, acc => by
    rw [popCountAux, popCountAux_eq k (m / 2), List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range k).filter (fun j => m.testBit (j + 1))).length =
        ((List.range k).filter (fun j => (m / 2).testBit j)).length := by
      congr 1
      apply List.filter_congr
      intro j _
      exact (testBit_div_two m j).symm
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h =>
      have h0 : m.testBit 0 = false := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]
    | inr h =>
      have h0 : m.testBit 0 = true := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]; omega

private lemma popCountAux_nbMask (r : Rows) (n i : ℕ) :
    popCountAux n (nbMask r n i) 0 = (neighbours r n i).length := by
  rw [popCountAux_eq, Nat.zero_add]
  unfold neighbours
  congr 1
  apply List.filter_congr
  intro j hj
  rw [nbMask_testBit, decide_eq_true (List.mem_range.mp hj), Bool.true_and]

private lemma forbMaskFast_testBit (r : Rows) (n u i : ℕ) (hu : u < n) :
    let nbs := (List.range n).map (nbMask r n)
    (forbMaskFast nbs n u).testBit i = true ↔
      i < n ∧ (7 ≤ (neighbours r n i).length ∨ edge r u i = true) := by
  intro nbs
  unfold forbMaskFast
  rw [foldl_or_bit _ (List.range n) 0 i]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.or_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨hi, h⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and]
    exact h

private lemma twinReqFor_testBit (r : Rows) (n u i j : ℕ) (hi : i < n) :
    let nbs := (List.range n).map (nbMask r n)
    (twinReqFor nbs u i).testBit j = true ↔
      j < i ∧ j ≠ u ∧ nbMask r n j = nbMask r n i := by
  intro nbs
  unfold twinReqFor
  rw [foldl_or_bit _ (List.range i) 0 j]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.not_eq_true', Nat.beq_eq]
  constructor
  · rintro ⟨hj, hju, hnb⟩
    rw [hget i hi, hget j (by omega)] at hnb
    exact ⟨hj, fun h => by subst h; simp at hju, hnb⟩
  · rintro ⟨hj, hju, hnb⟩
    refine ⟨hj, nat_beq_false hju, ?_⟩
    rw [hget i hi, hget j (by omega)]
    exact hnb

private lemma compMask_testBit (c : List ℕ) (v : ℕ) :
    (compMask c).testBit v = true ↔ v ∈ c := by
  unfold compMask
  have h := foldl_or_bit (fun _ => true) c 0 v
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_true, ite_true] at h
  rw [h, List.contains_iff_mem]

private lemma unique_bit_of_pow2 : ∀ (x : ℕ), x ≠ 0 → x &&& (x - 1) = 0 →
    ∀ a b : ℕ, x.testBit a = true → x.testBit b = true → a = b := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hand a b ha hb
    by_cases hx1 : x = 1
    · subst hx1
      have h0 : ∀ t, (1 : ℕ).testBit t = true → t = 0 := fun t ht => by
        cases t with
        | zero => rfl
        | succ t =>
          have hlt : (1 : ℕ) < 2 ^ (t + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le t))
            omega
          rw [Nat.testBit_lt_two_pow hlt] at ht; simp at ht
      exact (h0 a ha).trans (h0 b hb).symm
    · have hmod : x % 2 = 0 := by
        by_contra hne
        have hdiv : (x - 1) / 2 = x / 2 := by omega
        have hpos : x / 2 ≠ 0 := by omega
        have h0 : (x &&& (x - 1)) / 2 = 0 := by rw [hand]
        have hbit : ∀ t, ((x &&& (x - 1)) / 2).testBit t = (x / 2).testBit t := by
          intro t
          rw [testBit_div_two, Nat.testBit_and, ← testBit_div_two, ← testBit_div_two, hdiv, Bool.and_self]
        apply hpos
        apply Nat.eq_of_testBit_eq
        intro t
        rw [← hbit t, h0, Nat.zero_testBit]
      have hkx : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hk0 : x / 2 ≠ 0 := by omega
      have hkand : (x / 2) &&& (x / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        have hsub : (x - 1) / 2 = x / 2 - 1 := by omega
        rw [Nat.zero_testBit, Nat.testBit_and, ← hsub, testBit_div_two, testBit_div_two,
          ← Nat.testBit_and, hand, Nat.zero_testBit]
      have ha0 : a ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at ha; simp at ha
      have hb0 : b ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at hb; simp at hb
      have ha' : (x / 2).testBit (a - 1) = true := by
        rw [testBit_div_two, show a - 1 + 1 = a by omega]; exact ha
      have hb' : (x / 2).testBit (b - 1) = true := by
        rw [testBit_div_two, show b - 1 + 1 = b by omega]; exact hb
      have heq := ih (x / 2) hkx hk0 hkand (a - 1) (b - 1) ha' hb'
      omega

private lemma forestKills_of_mask {comps : List (List ℕ)} {m : ℕ}
    (hnd : comps.flatten.Nodup) (hk : forestKillsMask (comps.map compMask) m = true) :
    forestKills comps m = true := by
  unfold forestKills
  rw [List.all_eq_true]
  intro c hc
  rw [beq_iff_eq]
  unfold forestKillsMask at hk
  rw [List.all_eq_true] at hk
  have hcm := hk (compMask c) (List.mem_map_of_mem hc)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcm
  set x := m &&& compMask c
  have hx0 : x ≠ 0 := fun h => by rw [h] at hcm; simp at hcm
  have hex : ∃ v, x.testBit v = true := by
    by_contra hnone; push Not at hnone
    apply hx0; apply Nat.eq_of_testBit_eq; intro v
    rw [Nat.zero_testBit, Bool.eq_false_iff]; exact hnone v
  obtain ⟨v, hv⟩ := hex
  have hmem : ∀ w, w ∈ c.filter (fun u => m.testBit u) ↔ w = v := by
    intro w
    rw [List.mem_filter, ← compMask_testBit c w, ← Bool.and_eq_true, ← Nat.testBit_and]
    constructor
    · intro hw
      have hxw : x.testBit w = true := by
        dsimp only [x]; rw [Nat.testBit_and, Bool.and_eq_true]
        rw [Nat.testBit_and, Bool.and_eq_true] at hw
        exact ⟨hw.2, hw.1⟩
      exact unique_bit_of_pow2 x hx0 hcm.2 w v hxw hv
    · rintro rfl
      rw [Nat.testBit_and, Bool.and_eq_true]
      dsimp only [x] at hv
      rw [Nat.testBit_and, Bool.and_eq_true] at hv
      exact ⟨hv.2, hv.1⟩
  have hc_nd : c.Nodup := by
    clear hk hcm hx0 hv hmem
    induction comps with
    | nil => simp at hc
    | cons a as ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hc with rfl | hcas
      · exact hnd.1
      · exact ih hnd.2.1 hcas
  have hf_nd : (c.filter fun u => m.testBit u).Nodup := hc_nd.filter _
  cases hf : c.filter (fun u => m.testBit u) with
  | nil =>
    have : v ∈ ([] : List ℕ) := hf ▸ (hmem v).mpr rfl
    simp at this
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l' =>
      rw [hf, List.nodup_cons] at hf_nd
      have ha : a = v := (hmem a).mp (by rw [hf]; simp)
      have hb : b = v := (hmem b).mp (by rw [hf]; simp)
      subst ha; subst hb
      exact (hf_nd.1 List.mem_cons_self).elim

private lemma pullMask_testBit (a : Fin 5) (flip : Bool) {m : ℕ} (hm : m ∈ validMasks) (i : ℕ) :
    (pullMask a.val flip m).testBit i =
      (decide (i < 5) && m.testBit (if flip then (a.val + 5 - i) % 5 else (a.val + i) % 5)) := by
  by_cases hi : i < 5
  · have hdec : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, ∀ i : Fin 5,
        (pullMask a.val flip m).testBit i.val =
          m.testBit (if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5) := by
      decide +kernel
    simpa [hi] using hdec a flip m hm ⟨i, hi⟩
  · have hlt : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, pullMask a.val flip m < 2 ^ 5 := by
      decide +kernel
    rw [decide_eq_false hi, Bool.false_and,
      Nat.testBit_lt_two_pow ((hlt a flip m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma dih_val (a : Fin 5) (flip : Bool) (i : Fin 5) :
    (dih a flip i).val = if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5 := by
  fin_cases a <;> cases flip <;> fin_cases i <;> decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_of_order {n : ℕ} {r : Rows} {f : ℕ → V} (hl : Labelled G r n f)
    (l : List ℕ) (ht : isTreeOrder r n l = true) :
    (∀ i ∈ l, i < n) ∧ (l.toFinset.image f).card = l.length ∧
      (G.induce (↑(l.toFinset.image f) : Set V)).IsTree := by
  induction l with
  | nil => simp [isTreeOrder] at ht
  | cons i l ih =>
    rw [isTreeOrder, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨hi, ht⟩ := ht
    have hi' : i < n := by omega
    by_cases h : l = []
    · subst l
      rw [show [i].toFinset = {i} by ext; simp, image_singleton]
      simpa [hi'] using singleton_isTree (G := G) (f i)
    have hempty : l.isEmpty = false := by simpa using h
    simp only [hempty, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    obtain ⟨⟨hnot, hone⟩, hl'⟩ := ht
    have hne : i ∉ l := by simpa using hnot
    obtain ⟨hb, hc, htree⟩ := ih hl'
    have hn : f i ∉ l.toFinset.image f := by
      intro hm
      obtain ⟨j, hj, he⟩ := mem_image.mp hm
      have hj' := List.mem_toFinset.mp hj
      exact hne ((hl.inj j (hb j hj') i hi' he) ▸ hj')
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi'
      · exact hb _ hm
    · rw [List.toFinset_cons, image_insert, card_insert_of_notMem hn, hc, List.length_cons]
    · obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hone
      have hj' : j ∈ l.filter (edge r i) := by rw [hj]; simp
      obtain ⟨hm, he⟩ := List.mem_filter.mp hj'
      rw [List.toFinset_cons, image_insert]
      apply htree.induce_insert_of_unique_adj hn
        (mem_image_of_mem _ (List.mem_toFinset.mpr hm)) ((hl.adj _ hi' j (hb j hm)).mp he)
      intro y hy hay
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hk' := List.mem_toFinset.mp hk
      have hm' : k ∈ l.filter (edge r i) :=
        List.mem_filter.mpr ⟨hk', (hl.adj i hi' k (hb k hk')).mpr hay⟩
      rw [hj, List.mem_singleton] at hm'
      rw [hm']

private def Outside (n : ℕ) (f : ℕ → V) (x : V) := ∀ i < n, f i ≠ x

private def observe (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (y : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if G.Adj y (f k) then observe G f y k ||| 2 ^ k else observe G f y k

omit [Fintype V] [DecidableEq V] in
private lemma observe_bit (f : ℕ → V) (y : V) (k i : ℕ) :
    (observe G f y k).testBit i = true ↔ i < k ∧ G.Adj y (f i) := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    split
    · rename_i hk
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [or_iff_left he, show (i < k + 1) = (i < k) by apply propext; omega]
    · rename_i hk
      rw [ih]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [show (i < k + 1) = (i < k) by apply propext; omega]

omit [Fintype V] [DecidableEq V] in
private lemma observe_lt_two_pow (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y k < 2 ^ k := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    have hlt : observe G f y k < 2 ^ (k + 1) :=
      ih.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    split
    · exact Nat.or_lt_two_pow hlt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    · exact hlt

omit [Fintype V] [DecidableEq V] in
private lemma observe_five (f : ℕ → V) (y : V) {n : ℕ} (hn : 5 ≤ n) :
    observe G f y n % 32 = observe G f y 5 := by
  change observe G f y n % 2 ^ 5 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    observe_bit, observe_bit]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans_le hn, h.2⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma observe_dih (v : Fin 5 → V) (a : Fin 5) (flip : Bool) (y : V)
    (hm : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks) :
    observe G (fun i => v (dih a flip ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) y 5 =
      pullMask a.val flip (observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, observe_bit, pullMask_testBit a flip hm i, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hadj⟩
    refine ⟨hi, ?_⟩
    rw [observe_bit]
    have hlt : (dih a flip ⟨i, hi⟩).val < 5 := (dih a flip ⟨i, hi⟩).isLt
    rw [← dih_val a flip ⟨i, hi⟩]
    refine ⟨hlt, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val := Nat.mod_eq_of_lt hlt
    simpa [Fin.ext_iff, hmod, hmod2] using hadj
  · rintro ⟨hi, hbit⟩
    rw [← dih_val a flip ⟨i, hi⟩, observe_bit] at hbit
    refine ⟨hi, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val :=
      Nat.mod_eq_of_lt (dih a flip ⟨i, hi⟩).isLt
    simpa [Fin.ext_iff, hmod, hmod2] using hbit.2

omit [Fintype V] in
private lemma forestKills_tree {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y)
    (comps : List (List ℕ)) (hvf : validForest r n comps = true)
    (hk : forestKillsMask (comps.map compMask) (observe G f y n) = true) :
    let T := insert y (comps.flatten.toFinset.image f)
    T.card = comps.flatten.length + 1 ∧ (G.induce (↑T : Set V)).IsTree := by
  simp only [validForest, Bool.and_eq_true, List.all_eq_true] at hvf
  obtain ⟨⟨hndB, htrees⟩, hnc⟩ := hvf
  have hnd := nodup_of_nodupB hndB
  have hk' := forestKills_of_mask hnd hk
  simp only [forestKills, List.all_eq_true, beq_iff_eq] at hk'
  have aux : ∀ (cs : List (List ℕ)),
      cs.flatten.Nodup →
      (∀ c ∈ cs, isTreeOrder r n c = true) →
      noCrossEdges r cs = true →
      (∀ c ∈ cs, (c.filter fun v => (observe G f y n).testBit v).length = 1) →
      (∀ i ∈ cs.flatten, i < n) ∧
      (insert y (cs.flatten.toFinset.image f)).card = cs.flatten.length + 1 ∧
      (G.induce (↑(insert y (cs.flatten.toFinset.image f)) : Set V)).IsTree := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ _ _
      refine ⟨by simp, by simp, ?_⟩
      simpa using singleton_isTree (G := G) y
    | cons c cs ih =>
      intro hndc htc hncc hkc
      rw [List.flatten_cons, List.nodup_append] at hndc
      rw [noCrossEdges, Bool.and_eq_true, List.all_eq_true] at hncc
      obtain ⟨hbd_c, hcard_c, htree_c⟩ := tree_of_order hl c (htc c List.mem_cons_self)
      obtain ⟨hbd_cs, hcard_cs, htree_cs⟩ := ih hndc.2.1
        (fun c' hc' => htc c' (List.mem_cons_of_mem _ hc')) hncc.2
        (fun c' hc' => hkc c' (List.mem_cons_of_mem _ hc'))
      let A := insert y (cs.flatten.toFinset.image f)
      let B := c.toFinset.image f
      have hdis : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hzA with hzy | hzcs
        · exact ho j (hbd_c j hjc) hzy
        · obtain ⟨i, hi, hij⟩ := mem_image.mp hzcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          have heq : j = i := hl.inj j (hbd_c j hjc) i (hbd_cs i hics) hij.symm
          exact hndc.2.2 j hjc i hics heq
      obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp (hkc c List.mem_cons_self)
      have ha_mem : a ∈ c.filter (fun v => (observe G f y n).testBit v) := by rw [ha_eq]; simp
      obtain ⟨hac, hab⟩ := List.mem_filter.mp ha_mem
      have hy_a : G.Adj y (f a) := ((observe_bit f y n a).mp hab).2
      have huniq : ∀ x ∈ A, ∀ z ∈ B, G.Adj x z → x = y ∧ z = f a := by
        intro x hxA z hzB hxz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hxA with hxy | hxcs
        · rw [hxy] at hxz ⊢
          have hjf : j ∈ c.filter (fun v => (observe G f y n).testBit v) :=
            List.mem_filter.mpr ⟨hjc, (observe_bit f y n j).mpr ⟨hbd_c j hjc, hxz⟩⟩
          rw [ha_eq, List.mem_singleton] at hjf
          exact ⟨rfl, congrArg f hjf⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hxcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          obtain ⟨c', hc's, hic'⟩ := List.mem_flatten.mp hics
          have hno := hncc.1 c' hc's
          simp only [List.all_eq_true, Bool.not_eq_true'] at hno
          have hf1 := hno j hjc i hic'
          have hf2 := (hl.adj j (hbd_c j hjc) i (hbd_cs i hics)).mpr hxz.symm
          rw [hf1] at hf2; simp at hf2
      have hunion : insert y ((c :: cs).flatten.toFinset.image f) = A ∪ B := by
        ext z
        simp only [A, B, List.flatten_cons, List.toFinset_append, image_union, mem_insert,
          mem_union]
        tauto
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [List.flatten_cons, List.mem_append] at hi
        rcases hi with hic | hics
        · exact hbd_c i hic
        · exact hbd_cs i hics
      · rw [hunion, card_union_of_disjoint hdis, hcard_cs, hcard_c, List.flatten_cons,
          List.length_append]
        omega
      · rw [hunion]
        exact isTree_union_bridge hdis htree_cs htree_c (mem_insert_self y _)
          (mem_image_of_mem _ (List.mem_toFinset.mpr hac)) hy_a huniq
  have hres := aux comps hnd htrees hnc hk'
  exact ⟨hres.2.1, hres.2.2⟩

omit [Fintype V] in
private lemma valid_c5_mask (htf : G.CliqueFree 3) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks := by
  have hlt : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 < 32 :=
    observe_lt_two_pow _ y 5
  have hna : ∀ i : Fin 5,
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit i.val = true →
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit (i + 1).val = false := by
    intro i hi
    rw [Bool.eq_false_iff]
    intro hi1
    have h1 := ((observe_bit _ y 5 i.val).mp hi).2
    have h2 := ((observe_bit _ y 5 (i + 1).val).mp hi1).2
    have hm1 : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hm2 : (⟨(i + 1).val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i + 1 :=
      Fin.ext (Nat.mod_eq_of_lt (i + 1).isLt)
    rw [hm1] at h1; rw [hm2] at h2
    exact no_triangle htf h1 h2 ((ha i (i + 1)).mpr (Or.inl rfl))
  have hdec : ∀ m : Fin 32,
      (∀ i : Fin 5, m.val.testBit i.val = true → m.val.testBit (i + 1).val = false) →
      m.val ∈ validMasks := by decide +kernel
  exact hdec ⟨_, hlt⟩ hna

/- Swap two twins i, j != u in a Labelled embedding to reach twin-canonicality by descent on observe. -/
private def swapFn (f : ℕ → V) (i j : ℕ) : ℕ → V :=
  fun k => if k = i then f j else if k = j then f i else f k

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_swap {r : Rows} {n i j : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hi : i < n) (hj : j < n)
    (heq : nbMask r n i = nbMask r n j) :
    Labelled G r n (swapFn f i j) := by
  by_cases hij : i = j
  · subst hij
    have hfn : swapFn f i i = f := by funext k; by_cases hk : k = i <;> simp [swapFn, hk]
    rw [hfn]; exact hl
  have hnb : ∀ k < n, edge r i k = edge r j k := by
    intro k hk
    have hb := congrArg (fun m => m.testBit k) heq
    rw [nbMask_testBit, nbMask_testBit] at hb
    simpa [hk] using hb
  let sw : ℕ → ℕ := fun k => if k = i then j else if k = j then i else k
  have hsw_fn : ∀ k, swapFn f i j k = f (sw k) := fun k => by
    simp only [swapFn, sw]; split_ifs <;> rfl
  have hsw_inv : ∀ k, sw (sw k) = k := fun k => by
    simp only [sw]
    by_cases hki : k = i
    · rw [hki]; simp [Ne.symm hij]
    · by_cases hkj : k = j
      · rw [hkj]; simp [Ne.symm hij]
      · simp [hki, hkj]
  have hsw_lt : ∀ k < n, sw k < n := fun k hk => by
    simp only [sw]; split_ifs <;> assumption
  have hsw_edge : ∀ a < n, ∀ b < n, edge r (sw a) (sw b) = edge r a b := by
    intro a ha b hb
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [sw, hai, hbi, edge_self]
      · by_cases hbj : b = j
        · simp [sw, hai, hbj, Ne.symm hij, edge_symm]
        · simp [sw, hai, hbi, hbj, (hnb b hb).symm]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [sw, haj, hbi, Ne.symm hij, edge_symm]
        · by_cases hbj : b = j
          · simp [sw, haj, hbj, Ne.symm hij, edge_self]
          · simp [sw, haj, Ne.symm hij, hbi, hbj, hnb b hb]
      · by_cases hbi : b = i
        · simp only [sw, hai, haj, hbi, ↓reduceIte]
          rw [edge_symm r a j, ← hnb a ha, edge_symm r i a]
        · by_cases hbj : b = j
          · simp only [sw, hai, haj, hbj, Ne.symm hij, ↓reduceIte]
            rw [edge_symm r a i, hnb a ha, edge_symm r j a]
          · simp [sw, hai, haj, hbi, hbj]
  constructor
  · intro a ha b hb hab
    rw [hsw_fn, hsw_fn] at hab
    have h := hl.inj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb) hab
    have h2 := congrArg sw h
    rwa [hsw_inv, hsw_inv] at h2
  · intro a ha b hb
    rw [hsw_fn, hsw_fn, ← hsw_edge a ha b hb]
    exact hl.adj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb)

omit [Fintype V] [DecidableEq V] in
private lemma outside_swap {n i j : ℕ} {f : ℕ → V} {y : V}
    (hi : i < n) (hj : j < n) (ho : Outside n f y) :
    Outside n (swapFn f i j) y := by
  intro k hk
  simp only [swapFn]
  split
  · exact ho j hj
  · split
    · exact ho i hi
    · exact ho k hk

private lemma or_two_pow_eq_add {a k : ℕ} (ha : a < 2 ^ k) : a ||| 2 ^ k = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases htk : t < k
  · have hne : k ≠ t := by omega
    simp only [decide_eq_false hne, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ t * 2 ^ (k - t) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' htk.le]
    have hdiv : (a + 2 ^ k) / 2 ^ t = a / 2 ^ t + 2 ^ (k - t) := by
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    have heven : 2 ^ (k - t) % 2 = 0 := by
      have hk1 : k - t = (k - t - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ']
      omega
    rw [hdiv]
    have hmod : (a / 2 ^ t + 2 ^ (k - t)) % 2 = a / 2 ^ t % 2 := by omega
    rw [hmod]
  · by_cases hteq : t = k
    · subst hteq
      simp only [decide_true, Bool.or_true]
      symm
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.add_div_right a (Nat.two_pow_pos t), Nat.div_eq_of_lt ha]
    · have hne : k ≠ t := by omega
      have hlt1 : a < 2 ^ t := ha.trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hlt2 : a + 2 ^ k < 2 ^ t := by
        have h2 : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ'] at h2
        omega
      rw [decide_eq_false hne, Bool.or_false, Nat.testBit_lt_two_pow hlt1,
        Nat.testBit_lt_two_pow hlt2]

omit [Fintype V] [DecidableEq V] in
private lemma observe_succ_eq_add (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y (k + 1) = observe G f y k + if G.Adj y (f k) then 2 ^ k else 0 := by
  rw [observe]
  split
  · exact or_two_pow_eq_add (observe_lt_two_pow f y k)
  · simp

omit [Fintype V] [DecidableEq V] in
private lemma observe_swap_lt {n i j : ℕ} {f : ℕ → V} {y : V}
    (hj : j < i) (hi : i < n)
    (hbi : (observe G f y n).testBit i = true)
    (hbj : (observe G f y n).testBit j = false) :
    observe G (swapFn f i j) y n < observe G f y n := by
  have h1 : G.Adj y (f i) := ((observe_bit f y n i).mp hbi).2
  have h2 : ¬ G.Adj y (f j) := fun h => by
    have := (observe_bit f y n j).mpr ⟨by omega, h⟩
    rw [hbj] at this; simp at this
  have hbal : ∀ k, observe G (swapFn f i j) y k + (if i < k then 2 ^ i else 0) =
      observe G f y k + (if j < k then 2 ^ j else 0) := by
    intro k
    induction k with
    | zero => simp [observe]
    | succ k ih =>
      rw [observe_succ_eq_add, observe_succ_eq_add]
      by_cases hkj : k = j
      · rw [hkj] at ih ⊢
        have hji : j ≠ i := by omega
        have hfn : swapFn f i j j = f i := by simp [swapFn, hji]
        rw [hfn]
        simp only [if_pos h1, if_neg h2,
          if_neg (show ¬ i < j by omega), if_neg (show ¬ i < j + 1 by omega),
          if_neg (show ¬ j < j by omega), if_pos (show j < j + 1 by omega)] at ih ⊢
        omega
      · by_cases hki : k = i
        · rw [hki] at ih ⊢
          have hfn : swapFn f i j i = f j := by simp [swapFn]
          rw [hfn]
          simp only [if_neg h2, if_pos h1,
            if_neg (show ¬ i < i by omega), if_pos (show i < i + 1 by omega),
            if_pos hj, if_pos (show j < i + 1 by omega)] at ih ⊢
          omega
        · have hfn : swapFn f i j k = f k := by simp [swapFn, hki, hkj]
          rw [hfn]
          have hi_iff : (i < k + 1) ↔ (i < k) := by omega
          have hj_iff : (j < k + 1) ↔ (j < k) := by omega
          simp only [hi_iff, hj_iff]
          omega
  have hfinal := hbal n
  simp only [if_pos hi, if_pos (hj.trans hi)] at hfinal
  have hpow : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide) hj
  omega

omit [Fintype V] [DecidableEq V] in
private lemma make_twin_canon {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :
    ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
      isTwinCanon r n u (observe G f' y n) = true := by
  suffices ∀ (M : ℕ) (f : ℕ → V), observe G f y n ≤ M →
      Labelled G r n f → Outside n f y → G.Adj (f u) y →
      ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
        isTwinCanon r n u (observe G f' y n) = true by
    exact this (observe G f y n) f le_rfl hl ho huy
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro f hle hl ho huy
    by_cases hc : isTwinCanon r n u (observe G f y n) = true
    · exact ⟨f, hl, ho, huy, hc⟩
    · have hfalse : isTwinCanon r n u (observe G f y n) = false := Bool.eq_false_iff.mpr hc
      unfold isTwinCanon isTwinCanonWith at hfalse
      simp only [List.all_eq_false, List.mem_range] at hfalse
      obtain ⟨i, hi, hi_bad⟩ := hfalse
      by_cases hiu : i = u
      · subst hiu; simp at hi_bad
      by_cases hbi : (observe G f y n).testBit i = true
      · have hci : (i == u || !(observe G f y n).testBit i) = false := by simp [hiu, hbi]
        rw [hci] at hi_bad
        simp only [Bool.false_eq_true, ↓reduceIte] at hi_bad
        have hi_bad' := Bool.eq_false_iff.mpr hi_bad
        simp only [List.all_eq_false, List.mem_range] at hi_bad'
        obtain ⟨j, hj, hj_bad⟩ := hi_bad'
        by_cases hju : j = u
        · subst hju; simp at hj_bad
        have hget : ∀ k < n, ((List.range n).map (nbMask r n)).getD k 0 = nbMask r n k := by
          intro k hk
          simp [List.getD_eq_getElem?_getD, hk]
        rw [hget i hi, hget j (by omega)] at hj_bad
        by_cases hnb : nbMask r n j = nbMask r n i
        · have hcj : (j == u || (nbMask r n j != nbMask r n i)) = false := by simp [hju, hnb]
          rw [hcj] at hj_bad
          simp only [Bool.false_eq_true, ↓reduceIte] at hj_bad
          have hj_bad' : (observe G f y n).testBit j = false := Bool.eq_false_iff.mpr hj_bad
          have hlt := observe_swap_lt (G := G) hj hi hbi hj_bad'
          have hl' := labelled_swap hl hi (by omega) hnb.symm
          have ho' := outside_swap (i := i) (j := j) hi (by omega) ho
          have huy' : G.Adj (swapFn f i j u) y := by
            simp only [swapFn, Ne.symm hiu, Ne.symm hju, ↓reduceIte]; exact huy
          exact ih (observe G (swapFn f i j) y n) (hlt.trans_le hle) (swapFn f i j) le_rfl hl' ho' huy'
        · simp [hnb] at hj_bad
      · simp [hbi] at hi_bad

private def more (f : ℕ → V) (n : ℕ) (y : V) : ℕ → V := fun i => if i = n then y else f i

omit [Fintype V] [DecidableEq V] in
private lemma labelled_more {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) :
    Labelled G (extend r n (observe G f y n)) (n + 1) (more f n y) := by
  constructor
  · intro i hi j hj he
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · rfl
    · simp [more, hj.ne, (ho j hj).symm] at he
    · simp [more, hi.ne, ho i hi] at he
    · exact hl.inj i hi j hj (by simpa [more, hi.ne, hj.ne] using he)
  · intro i hi j hj
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · simp [edge_self, more]
    · rw [edge_symm, edge_of_lt _ hj, extend_self]
      simp [more, hj.ne, observe_bit, hj]
    · rw [edge_of_lt _ hi, extend_self]
      simp [more, hi.ne, observe_bit, hi, adj_comm]
    · rw [edge_extend_lt r hi hj]
      simpa [more, hi.ne, hj.ne] using hl.adj i hi j hj

private lemma new_neighbour (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    {r : Rows} {n u : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 6) :
    ∃ y, Outside n f y ∧ G.Adj (f u) y := by
  let S := (neighbours r n u).toFinset.image f
  have hs : S.card < (G.neighborFinset (f u)).card :=
    (card_image_le.trans (List.toFinset_card_le _)).trans_lt (hsmall.trans_le (hdeg _))
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card hs
  have he := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, ?_, he⟩
  intro i hi hei
  subst y
  apply hny
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, (hl.adj _ hu i hi).mpr he⟩))

private lemma masksFast_cover (htf : G.CliqueFree 3)
    (hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 7)
    {dom : Bool} {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hn5 : 5 ≤ n) (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n)
    (huy : G.Adj (f u) y) (htc : isTwinCanon r n u (observe G f y n) = true)
    (hdom_nz : dom = true → observe G f y n % 32 ≠ 0) :
    let nbs := (List.range n).map (nbMask r n)
    ∀ k ≤ n, (observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length) ∈
      masksFast dom r nbs (forbMaskFast nbs n u) u k := by
  intro nbs k hk
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [masksFast]
    have hstep_adj (hyk : G.Adj y (f k)) :
        ((List.range k).filter fun i => G.Adj y (f i)).length < 7 ∧
        r k &&& observe G f y k = 0 ∧
        (forbMaskFast nbs n u).testBit k = false := by
      have hlen : ((List.range k).filter fun i => G.Adj y (f i)).length < 7 := by
        let S := ((List.range k).filter fun i => G.Adj y (f i)).toFinset.image f
        have hsub : insert (f k) S ⊆ G.neighborFinset y := by
          intro z hz
          rw [G.mem_neighborFinset]
          rcases mem_insert.mp hz with rfl | hzS
          · exact hyk
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
            exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        have hfk : f k ∉ S := by
          intro h
          obtain ⟨i, hi, heq⟩ := mem_image.mp h
          have hik : i < k := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
          have := hl.inj i (by omega) k (by omega) heq
          omega
        have hcardS : S.card = ((List.range k).filter fun i => G.Adj y (f i)).length := by
          dsimp only [S]
          rw [card_image_of_injOn (fun a ha b hb hab =>
            hl.inj a (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1; omega)
              b (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1; omega) hab)]
          rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hle := (card_le_card hsub).trans (hdeg_hi y)
        rw [card_insert_of_notMem hfk, hcardS] at hle
        omega
      have hband : r k &&& observe G f y k = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, observe_bit]
        simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
        rintro ⟨hb, hi, hyi⟩
        have he : edge r i k = true := by rw [edge_of_lt r hi]; exact hb
        exact no_triangle htf hyi hyk ((hl.adj i (by omega) k (by omega)).mp he)
      have hforb : (forbMaskFast nbs n u).testBit k = false := by
        rw [Bool.eq_false_iff]
        intro hf
        obtain ⟨_, h7 | huk⟩ := (forbMaskFast_testBit r n u k hu).mp hf
        · let Sn := (neighbours r n k).toFinset.image f
          have hsub : insert y Sn ⊆ G.neighborFinset (f k) := by
            intro z hz
            rw [G.mem_neighborFinset]
            rcases mem_insert.mp hz with rfl | hzS
            · exact hyk.symm
            · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
              have hfi := List.mem_filter.mp (List.mem_toFinset.mp hi)
              exact (hl.adj k (by omega) i (List.mem_range.mp hfi.1)).mp hfi.2
          have hySn : y ∉ Sn := by
            intro h
            obtain ⟨i, hi, heq⟩ := mem_image.mp h
            exact ho i (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1) heq
          have hcardSn : Sn.card = (neighbours r n k).length := by
            dsimp only [Sn, neighbours]
            rw [card_image_of_injOn (fun a ha b hb hab =>
              hl.inj a (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
                b (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) hab)]
            rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          have hle := (card_le_card hsub).trans (hdeg_hi (f k))
          rw [card_insert_of_notMem hySn, hcardSn] at hle
          omega
        · exact no_triangle htf huy.symm hyk ((hl.adj u hu k (by omega)).mp huk)
      exact ⟨hlen, hband, hforb⟩
    have hcur_mem : (observe G f y (k + 1),
        ((List.range (k + 1)).filter fun i => G.Adj y (f i)).length) ∈
        (if Nat.beq k u then
          let ri := r k
          let bit := 2 ^ k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
        else if (forbMaskFast nbs n u).testBit k then
          masksFast dom r nbs (forbMaskFast nbs n u) u k
        else
          let ri := r k
          let bit := 2 ^ k
          let treq := twinReqFor nbs u k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
              [mc, (mc.1 ||| bit, mc.2 + 1)]
            else [mc]) := by
      rw [observe, List.range_succ, List.filter_append]
      by_cases hku : k = u
      · subst hku
        have hyk : G.Adj y (f k) := huy.symm
        obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
        simp only [nat_beq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
        have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 7 = true :=
          Nat.ble_eq.mpr (by omega)
        simp [hyk, hble, hband]
      · simp only [nat_beq_false hku, Bool.false_eq_true, ↓reduceIte]
        by_cases hforb : (forbMaskFast nbs n u).testBit k = true
        · simp only [hforb, ↓reduceIte]
          have hny : ¬ G.Adj y (f k) := fun hyk => by
            have := (hstep_adj hyk).2.2; rw [hforb] at this; simp at this
          simpa [hny] using hprev
        · have hforbf : (forbMaskFast nbs n u).testBit k = false := Bool.eq_false_iff.mpr hforb
          simp only [hforbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
          by_cases hyk : G.Adj y (f k)
          · obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
            have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 7 = true :=
              Nat.ble_eq.mpr (by omega)
            have htreq : observe G f y k &&& twinReqFor nbs u k = twinReqFor nbs u k := by
              apply Nat.eq_of_testBit_eq
              intro j
              rw [Nat.testBit_and]
              by_cases hj : (twinReqFor nbs u k).testBit j = true
              · rw [hj, Bool.and_true]
                obtain ⟨hjk, hju, hnb_eq⟩ := (twinReqFor_testBit r n u k j (by omega)).mp hj
                unfold isTwinCanon isTwinCanonWith at htc
                rw [List.all_eq_true] at htc
                have hk_ok := htc k (List.mem_range.mpr (by omega))
                have hbitk : (observe G f y n).testBit k = true :=
                  (observe_bit f y n k).mpr ⟨by omega, hyk⟩
                have hci : (k == u || !(observe G f y n).testBit k) = false := by simp [hku, hbitk]
                rw [hci] at hk_ok
                simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hk_ok
                have hj_ok := hk_ok j (List.mem_range.mpr hjk)
                have hget : ∀ t < n, ((List.range n).map (nbMask r n)).getD t 0 = nbMask r n t :=
                  fun t ht => by simp [List.getD_eq_getElem?_getD, ht]
                rw [hget k (by omega), hget j (by omega), hnb_eq] at hj_ok
                have hcj : (j == u || (nbMask r n k != nbMask r n k)) = false := by simp [hju]
                rw [hcj] at hj_ok
                simp only [Bool.false_eq_true, ↓reduceIte] at hj_ok
                exact (observe_bit f y k j).mpr ⟨hjk, ((observe_bit f y n j).mp hj_ok).2⟩
              · have hjf : (twinReqFor nbs u k).testBit j = false := Bool.eq_false_iff.mpr hj
                simp [hjf]
            simp [hyk, hble, hband, htreq]
          · simp only [if_neg hyk, List.filter_singleton, decide_eq_false hyk]
            split <;> simp
    by_cases hdom4 : dom = true ∧ k = 4
    · rcases hdom4 with ⟨rfl, rfl⟩
      simp only [nat_beq_true, Bool.and_self, ↓reduceIte, List.mem_filter, Bool.not_eq_true']
      refine ⟨hcur_mem, nat_beq_false ?_⟩
      rw [← observe_five f y hn5]
      exact hdom_nz rfl
    · have hf : (dom && Nat.beq k 4) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [Bool.and_eq_true, Nat.beq_eq] at h
        exact hdom4 h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact hcur_mem

private lemma covered_mem {α : Type} {p : ℕ → α → Bool} {l : List ℕ} {cs : List α}
    (h : covered p l cs = true) {m : ℕ} (hm : m ∈ l) : ∃ c, p m c = true := by
  induction l generalizing cs with
  | nil => simp at hm
  | cons a l ih =>
    cases cs with
    | nil => simp [covered] at h
    | cons c cs =>
      cases l with
      | nil =>
        simp only [covered] at h
        rw [List.mem_singleton.mp hm]
        exact ⟨c, h⟩
      | cons a' l' =>
        simp only [covered, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | hs
        · exact ⟨c, h.1⟩
        · exact ih h.2 hs

/- Round invariant I(live): every missed-pentagon 6-neighbor tuple has canon6 in live. -/
private def RoundInv (G : SimpleGraph V) [DecidableRel G.Adj] (live : List (List ℕ)) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ (x : V), (∀ i, ¬ G.Adj x (v i)) →
    ∀ (W : List V), W.Nodup → W.length = 6 → (∀ w ∈ W, G.Adj x w) →
      (∃ w ∈ W, ∃ i, G.Adj w (v i)) →
      canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) ∈ live

private def AllPentagonsDom (G : SimpleGraph V) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ x : V, ∃ i, G.Adj x (v i)

omit [Fintype V] [DecidableEq V] in
private lemma contactOn_eq_observe {r : Rows} {n c0 c1 c2 c3 c4 w : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (h0 : c0 < n) (h1 : c1 < n) (h2 : c2 < n) (h3 : c3 < n) (h4 : c4 < n)
    (hw : w < n) :
    let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
    contactOn r c0 c1 c2 c3 c4 w =
      observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 := by
  intro v
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · rw [Bool.eq_iff_iff, observe_bit]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hbit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit k.val =
        ![b0, b1, b2, b3, b4] k := by decide +kernel
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 0
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 0 = edge r w c0 at hb
      rw [hb]; simp [v, hl.adj w hw c0 h0]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 1
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 1 = edge r w c1 at hb
      rw [hb]; simp [v, hl.adj w hw c1 h1]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 2
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 2 = edge r w c2 at hb
      rw [hb]; simp [v, hl.adj w hw c2 h2]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 3
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 3 = edge r w c3 at hb
      rw [hb]; simp [v, hl.adj w hw c3 h3]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 4
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 4 = edge r w c4 at hb
      rw [hb]; simp [v, hl.adj w hw c4 h4]
  · have hlt1 : contactOn r c0 c1 c2 c3 c4 w < 2 ^ 5 := by
      unfold contactOn
      split <;> split <;> split <;> split <;> split <;> omega
    have hlt2 : observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 < 2 ^ 5 :=
      observe_lt_two_pow _ (f w) 5
    rw [Nat.testBit_lt_two_pow (hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma checkMiss_sound (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live)
    {r : Rows} {n pk : ℕ} {f : ℕ → V} (hl : Labelled G r n f)
    (hm : checkMissFast dom live (if dom then [] else live.map maskKey) r n pk = true) : False := by
  unfold checkMissFast at hm
  set c0 := pk % 16
  set c1 := (pk / 16) % 16
  set c2 := (pk / 256) % 16
  set c3 := (pk / 4096) % 16
  set c4 := (pk / 65536) % 16
  set u  := (pk / 1048576) % 16
  set dr := (pk / 16777216) % 16
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Nat.ble_eq, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbd, hndB⟩, he01⟩, he12⟩, he23⟩, he34⟩, he40⟩, hu'⟩, hmiss⟩, hrest⟩ := hm
  have h0 : c0 < n := by have := hbd c0 (Or.inl rfl); omega
  have h1 : c1 < n := by have := hbd c1 (Or.inr (Or.inl rfl)); omega
  have h2 : c2 < n := by have := hbd c2 (Or.inr (Or.inr (Or.inl rfl))); omega
  have h3 : c3 < n := by have := hbd c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
  have h4 : c4 < n := by have := hbd c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))); omega
  have hu : u < n := by omega
  have hnd := nodup_of_nodupB hndB
  let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
  have hvinj : Function.Injective v := by
    intro i j hij
    have hneq : ∀ a b : Fin 5, a ≠ b → ![c0, c1, c2, c3, c4] a ≠ ![c0, c1, c2, c3, c4] b := by
      intro a b hab
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> tauto
    by_contra hne
    have hlt : ∀ a : Fin 5, ![c0, c1, c2, c3, c4] a < n := by
      intro a; fin_cases a <;> assumption
    have hv_eq : ∀ a : Fin 5, v a = f (![c0, c1, c2, c3, c4] a) := by
      intro a; fin_cases a <;> rfl
    rw [hv_eq, hv_eq] at hij
    exact hneq i j hne (hl.inj _ (hlt i) _ (hlt j) hij)
  have hv_adj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact (hl.adj c0 h0 c1 h1).mp he01
    · exact (hl.adj c1 h1 c2 h2).mp he12
    · exact (hl.adj c2 h2 c3 h3).mp he23
    · exact (hl.adj c3 h3 c4 h4).mp he34
    · exact (hl.adj c4 h4 c0 h0).mp he40
  have hv_no_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
    intro i hadj
    have h_a := hv_adj_succ i
    have h_b : G.Adj (v (i + 1)) (v (i + 2)) :=
      (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hv_adj_succ (i + 1)
    exact no_triangle htf h_a hadj h_b
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    constructor
    · intro h
      by_contra hnot
      fin_cases i <;> fin_cases j <;> simp at hnot <;>
        first
        | exact h.ne rfl
        | exact hv_no_two 0 h | exact hv_no_two 1 h | exact hv_no_two 2 h
        | exact hv_no_two 3 h | exact hv_no_two 4 h
        | exact hv_no_two 0 h.symm | exact hv_no_two 1 h.symm | exact hv_no_two 2 h.symm
        | exact hv_no_two 3 h.symm | exact hv_no_two 4 h.symm
    · rintro (rfl | rfl)
      · exact hv_adj_succ i
      · exact (hv_adj_succ j).symm
  have humiss : ∀ i : Fin 5, ¬ G.Adj (f u) (v i) := by
    intro i hadj
    fin_cases i
    · have := (hl.adj u hu c0 h0).mpr hadj; rw [hmiss c0 (Or.inl rfl)] at this; simp at this
    · have := (hl.adj u hu c1 h1).mpr hadj; rw [hmiss c1 (Or.inr (Or.inl rfl))] at this; simp at this
    · have := (hl.adj u hu c2 h2).mpr hadj; rw [hmiss c2 (Or.inr (Or.inr (Or.inl rfl)))] at this; simp at this
    · have := (hl.adj u hu c3 h3).mpr hadj; rw [hmiss c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at this; simp at this
    · have := (hl.adj u hu c4 h4).mpr hadj; rw [hmiss c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at this; simp at this
  cases dom
  · simp only [Bool.false_eq_true, ↓reduceIte] at hinv hrest
    set nbs := neighbours r n u
    have hnbs_nd : nbs.Nodup := List.nodup_range.filter _
    have hnbs_lt : ∀ w ∈ nbs, w < n := fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1
    have hnbs_adj : ∀ w ∈ nbs, G.Adj (f u) (f w) := fun w hw =>
      (hl.adj u hu w (hnbs_lt w hw)).mp (List.mem_filter.mp hw).2
    have hmap_obs : ∀ l : List ℕ, (∀ w ∈ l, w < n) →
        l.map (contactOn r c0 c1 c2 c3 c4) =
          (l.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
      intro l hl'
      rw [List.map_map]
      apply List.map_congr_left
      intro w hw
      exact contactOn_eq_observe hl h0 h1 h2 h3 h4 (hl' w hw)
    by_cases hle6 : nbs.length ≤ 6
    · rw [if_pos hle6] at hrest
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', List.any_eq_false] at hrest
      obtain ⟨⟨m0, hm0_mem, hm0_nz_b⟩, hnot_sub⟩ := hrest
      have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
      let S := nbs.toFinset.image f
      have hSsub : S ⊆ G.neighborFinset (f u) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hnbs_adj w (List.mem_toFinset.mp hw))
      have hScard : S.card = nbs.length := by
        dsimp only [S]
        rw [card_image_of_injOn (fun a ha b hb hab =>
          hl.inj a (hnbs_lt a (List.mem_toFinset.mp ha)) b (hnbs_lt b (List.mem_toFinset.mp hb)) hab)]
        exact List.toFinset_card_of_nodup hnbs_nd
      have hextra_card : 6 - nbs.length ≤ (G.neighborFinset (f u) \ S).card := by
        rw [card_sdiff, inter_eq_left.mpr hSsub, hScard]
        have := hdeg (f u); omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hextra_card
      let W := nbs.map f ++ E.toList
      have hW_nd : W.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnbs_nd.map_on (fun a ha b hb hab => hl.inj a (hnbs_lt a ha) b (hnbs_lt b hb) hab),
          E.nodup_toList, ?_⟩
        intro z hz1 z2 hz2 heq
        subst heq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz1
        have hmemS : f w ∈ S := mem_image_of_mem _ (List.mem_toFinset.mpr hw)
        have hmemD := hEsub (Finset.mem_toList.mp hz2)
        exact (mem_sdiff.mp hmemD).2 hmemS
      have hW_len : W.length = 6 := by
        simp [W, hEcard]; omega
      have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw1
          exact hnbs_adj j hj
        · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw2))).1
      have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
        obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
        have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j hj)
        rw [hcm] at hobs
        have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
          rw [← hobs]; exact hm0_nz
        by_contra hnone
        push Not at hnone
        apply hnz
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit, Bool.eq_false_iff]
        intro hb
        obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
        exact hnone (f j) (List.mem_append_left _ (List.mem_map_of_mem hj)) _ hadj
      let M_nbs := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let M_W := W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
      have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
      set seed := canon6 M_W
      obtain ⟨p, hp, hseed_eq⟩ := canon6_mem M_W
      have hp_lt : p.1 < 5 := by
        simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hM_nbs_valid : ∀ m ∈ M_nbs, m ∈ validMasks := by
        intro m hm
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        rw [h1] at hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hM_W_valid : ∀ m ∈ M_W, m ∈ validMasks := by
        intro m hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hImg_valid : ∀ m ∈ M_nbs.map (pullMask p.1 p.2), m ∈ validMasks := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_nbs_valid x hx)
      have hSeed_valid : ∀ m ∈ seed, m ∈ validMasks := by
        intro m hm
        dsimp only [seed] at hm
        rw [hseed_eq, mem_sortList, List.mem_map] at hm
        obtain ⟨x, hx, rfl⟩ := hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_W_valid x hx)
      have hSeed_len : seed.length ≤ 6 := by
        dsimp only [seed]
        rw [hseed_eq, length_sortList, List.length_map, List.length_map, hW_len]
      have hCount_le : ∀ mk ∈ validMasks, (M_nbs.map (pullMask p.1 p.2)).count mk ≤ seed.count mk := by
        intro mk _
        dsimp only [seed]
        rw [hseed_eq, count_sortList]
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        have h2 : M_W = M_nbs ++ E.toList.map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
          dsimp only [M_W, W]; rw [List.map_append, h1]
        rw [h2, List.map_append, List.count_append]
        omega
      have hsk := subKey_of_count_le hImg_valid hSeed_valid hCount_le hSeed_len
      exact hnot_sub (maskKey (M_nbs.map (pullMask p.1 p.2)))
        (List.mem_map.mpr ⟨p, hp, rfl⟩) ⟨maskKey seed, List.mem_map.mpr ⟨seed, hlive, rfl⟩, hsk⟩
    · rw [if_neg hle6] at hrest
      by_cases h7 : nbs.length = 7
      · rw [if_pos (Nat.beq_eq.mpr h7)] at hrest
        simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, Bool.not_eq_true'] at hrest
        obtain ⟨hdr', ⟨m0, hm0_mem, hm0_nz_b⟩, hnot_live⟩ := hrest
        have hdr : dr < 7 := by omega
        have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
        let nbs' := nbs.eraseIdx dr
        have hsub_nbs : ∀ w ∈ nbs', w ∈ nbs := fun w hw => List.mem_of_mem_eraseIdx hw
        let W := nbs'.map f
        have hW_nd : W.Nodup :=
          (hnbs_nd.eraseIdx dr).map_on (fun a ha b hb hab =>
            hl.inj a (hnbs_lt a (hsub_nbs a ha)) b (hnbs_lt b (hsub_nbs b hb)) hab)
        have hW_len : W.length = 6 := by
          rw [List.length_map, List.length_eraseIdx_of_lt (by omega), h7]
        have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          exact hnbs_adj j (hsub_nbs j hj)
        have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
          obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
          have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j (hsub_nbs j hj))
          rw [hcm] at hobs
          have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
            rw [← hobs]; exact hm0_nz
          by_contra hnone; push Not at hnone
          apply hnz; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit, Bool.eq_false_iff]
          intro hb
          obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
          exact hnone (f j) (List.mem_map_of_mem hj) _ hadj
        have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
        rw [← hmap_obs nbs' (fun w hw => hnbs_lt w (hsub_nbs w hw))] at hlive
        have hcont : live.contains (canon6 (nbs'.map (contactOn r c0 c1 c2 c3 c4))) = true :=
          List.contains_iff_mem.mpr hlive
        rw [hcont] at hnot_live; simp at hnot_live
      · simp [nat_beq_false h7] at hrest
  · simp only [↓reduceIte] at hinv
    obtain ⟨i, hi⟩ := hinv v hvinj hva (f u)
    exact humiss i hi

omit [Fintype V] [DecidableEq V] in
private lemma observe_five_nonzero_of_dom (hdom : AllPentagonsDom G)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hn : 5 ≤ n) (hl : Labelled G r n f)
    (hc5 : ∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G f y n % 32 ≠ 0 := by
  rw [observe_five f y hn]
  let v : Fin 5 → V := fun i => f i.val
  have hvinj : Function.Injective v := fun i j h =>
    Fin.ext (hl.inj i.val (by omega) j.val (by omega) h)
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (hl.adj i.val (by omega) j.val (by omega)).symm.trans (hc5 i j)
  obtain ⟨i, hi⟩ := hdom v hvinj hva y
  intro hz
  have hb := (observe_bit f y 5 i.val).mpr ⟨i.isLt, hi⟩
  rw [hz] at hb; simp at hb

private theorem verify_sound (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8)
    {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hn : 5 ≤ n)
    (hc5 : ∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1)
    (hl : Labelled G r n f) {d : ℕ} {c : Cert}
    (hv : verify dom live d r n c = true) : False := by
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 7 := deg_le_seven htf ht
  unfold verify at hv
  induction d generalizing r n f c with
  | zero => simp [verifyAux] at hv
  | succ d ih =>
    cases c with
    | tree w =>
      rw [verifyAux] at hv
      obtain ⟨_, hc, ht'⟩ := tree_of_order hl _ hv
      have h := (card_le_largestInducedTreeSize ht').trans ht
      rw [hc, length_unpack] at h
      omega
    | miss pk =>
      rw [verifyAux] at hv
      exact checkMiss_sound hdeg htf hinv hl hv
    | ask u fs cs =>
      simp only [verifyAux, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hv
      obtain ⟨⟨hu', hsmall'⟩, hfvalid, hcov⟩ := hv
      have hu : u < n := by omega
      have hsmall : (neighbours r n u).length < 6 := by omega
      obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
      obtain ⟨f', hl', ho', huy', htc⟩ := make_twin_canon hl ho hu huy
      set m := observe G f' y n
      have hdom_nz : dom = true → m % 32 ≠ 0 := by
        intro hd; subst hd
        simp only [↓reduceIte] at hinv
        exact observe_five_nonzero_of_dom hinv hn hl' hc5 y
      have hm_cand : m ∈ validCanonMasks dom r n u := by
        unfold validCanonMasks
        rw [List.mem_map]
        exact ⟨(m, ((List.range n).filter fun i => G.Adj y (f' i)).length),
          masksFast_cover htf hdeg_hi hn hl' ho' hu huy' htc hdom_nz n le_rfl, rfl⟩
      by_cases hkill : ((fs.map unpackForest).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
      · rw [List.any_eq_true] at hkill
        obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
        obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
        obtain ⟨code, _, rfl⟩ := List.mem_map.mp hfc_mem
        obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest code) (hfvalid _ hfc_mem) hfm_kill
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hcard, length_flatten_unpackForest] at h
        omega
      · have hsurv : m ∈ (validCanonMasks dom r n u).filter
            (fun m => !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
          rw [List.mem_filter]
          exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
        obtain ⟨c', hc'⟩ := covered_mem hcov hsurv
        have hc5' : ∀ i j : Fin 5, edge (extend r n m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
          intro i j
          rw [edge_extend_lt r (by omega) (by omega)]
          exact hc5 i j
        exact ih (by omega) hc5' (labelled_more hl' ho') hc'

/- Initial seed constructors, prefix-tree soundness, and enumeration. -/
private def baseRows : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | _ => 0

private def extendSeq (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeq (extend r n (m + 32)) (n + 1) xs

private def seedRowsMissed (s : List ℕ) : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => 0
  | 6 => s.getD 0 0 + 32
  | 7 => s.getD 1 0 + 32
  | 8 => s.getD 2 0 + 32
  | 9 => s.getD 3 0 + 32
  | 10 => s.getD 4 0 + 32
  | 11 => s.getD 5 0 + 32
  | _ => 0

private def seedRowsDom (s : List ℕ) : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => s.getD 0 0
  | 6 => s.getD 1 0
  | 7 => s.getD 2 0
  | 8 => s.getD 3 0
  | 9 => s.getD 4 0
  | 10 => s.getD 5 0
  | _ => 0

private lemma extendSeq_eq_seedRowsMissed {s : List ℕ} (hs : s.length = 6) :
    ∀ i < 12, extendSeq baseRows 6 s i = seedRowsMissed s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeq_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeq r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeq] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n (m + 32)) (n + 1) f :=
      labelled_extendSeq_prefix xs (extend r n (m + 32)) (n + 1)
        (by simpa [extendSeq, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj (m + 32)]
    exact hl1.adj i (by omega) j (by omega)

omit [DecidableRel G.Adj] in
private lemma verifyInit_sound (ht : largestInducedTreeSize G ≤ 8) {live : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInit live rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeq r n xs) (n + rem) f →
      canon6 (xs.reverse ++ chosen) ∈ live := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | tree w =>
        rw [verifyInit] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeq] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack] at h
        omega
      | surv =>
        rw [verifyInit] at hv
        exact List.contains_iff_mem.mp hv
      | branch _ => simp [verifyInit] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | tree w =>
      rw [verifyInit] at hv
      have hl0 : Labelled G r n f := labelled_extendSeq_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack] at h
      omega
    | surv => simp [verifyInit] at hv
    | branch cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInit] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitGo (verifyInit live d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            canon6 ((a :: as).reverse ++ chosen) ∈ live := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitGo] at hgo
            | cons c cs'' =>
              rw [verifyInitGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : (a :: as).reverse ++ chosen = as.reverse ++ (a :: chosen) := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeq (extend r n (a + 32)) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeq, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n (a + 32)) (n + 1) (a :: chosen) (a :: ms) as c f
                  hgo.1 hal hlen_as hxs_cons.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hl'
              · have hsub_ms : ∀ y ∈ a :: as, y ∈ ms := by
                  intro y hy
                  rcases List.mem_cons.mp (hmem y hy) with rfl | hms
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact (ham rfl).elim
                    · have hle1 : a ≤ y := hxs_cons.1 y hy'
                      have ha_ms : a ∈ ms := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left ham
                      have hle2 : y ≤ a := (List.pairwise_cons.mp hal).1 a ha_ms
                      exact (ham (le_antisymm hle1 hle2)).elim
                  · exact hms
                exact ih_al cs'' hgo.2 (List.pairwise_cons.mp hal).2 hsub_ms
        exact aux alpha cs hv ha hsub

private def sortedTuplesGo (rec : List ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => (rec (x :: xs)).map (x :: ·) ++ sortedTuplesGo rec xs

private def sortedTuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, alpha => sortedTuplesGo (sortedTuples k) alpha

private lemma mem_sortedTuples : ∀ (k : ℕ) (alpha ys : List ℕ),
    alpha.Pairwise (· ≤ ·) → ys.length = k → ys.Pairwise (· ≤ ·) →
    (∀ x ∈ ys, x ∈ alpha) → ys ∈ sortedTuples k alpha
  | 0, _, ys, _, hlen, _, _ => by
    cases ys with | nil => simp [sortedTuples] | cons _ _ => simp at hlen
  | k + 1, alpha, ys, ha, hlen, hys, hsub => by
    induction alpha with
    | nil =>
      cases ys with
      | nil => simp at hlen
      | cons a _ => exact (List.not_mem_nil (hsub a List.mem_cons_self)).elim
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons a as =>
        simp only [sortedTuples, sortedTuplesGo, List.mem_append]
        by_cases hax : a = x
        · left
          subst hax
          rw [List.mem_map]
          refine ⟨as, mem_sortedTuples k (a :: xs) as ha (by simpa using hlen)
            (List.pairwise_cons.mp hys).2 ?_, rfl⟩
          intro y hy
          exact hsub y (List.mem_cons_of_mem _ hy)
        · right
          have has : ∀ y ∈ a :: as, y ∈ xs := by
            intro y hy
            have hmem := hsub y hy
            rcases List.mem_cons.mp hmem with rfl | hxs
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact (hax rfl).elim
              · have hle1 : a ≤ y := (List.pairwise_cons.mp hys).1 y hy'
                have ha_in : a ∈ xs := (List.mem_cons.mp (hsub a List.mem_cons_self)).resolve_left hax
                have hle2 : y ≤ a := (List.pairwise_cons.mp ha).1 a ha_in
                exact (hax (le_antisymm hle1 hle2)).elim
            · exact hxs
          exact ih (List.pairwise_cons.mp ha).2 has

private def allDomSeeds : List (List ℕ) :=
  sortedTuples 6 domMasks

"""

VALID_MASKS = [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20]
INIT_THMS = [
    "set_option maxHeartbeats 8000000 in\n"
    "private theorem initSing_ok :\n"
    "    verifyInit (liveSeeds 0) 5 (extend baseRows 6 33) 7 [1] singMasks initSingCert = true := by\n"
    "  decide +kernel\n"
]
for idx, mv in enumerate(VALID_MASKS):
    INIT_THMS.append(
        f"set_option maxHeartbeats 8000000 in\n"
        f"private theorem initPair{idx}_ok :\n"
        f"    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 {mv + 32}) 8 [{mv}, 5] (validMasks.drop {idx}) initPairCert{idx} = true := by\n"
        f"  decide +kernel\n"
    )
INIT_THMS_BLOCK = "\n".join(INIT_THMS)

FOOTER = r"""
/- Kernel checks of initial dead trees, 8 missed-seed rounds, and 3 unique dominating orbits. -/
""" + INIT_THMS_BLOCK + r"""
private def deadDomSeeds : List (List ℕ) :=
  allDomSeeds.filter fun s => !domSurvSeeds.contains s

private def coveredPairs {α : Type} (p : List ℕ → α → Bool) : List (List ℕ) → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, c :: cs => p s c && coveredPairs p ss cs

private lemma coveredPairs_mem {α : Type} {p : List ℕ → α → Bool}
    {ss : List (List ℕ)} {cs : List α} (h : coveredPairs p ss cs = true)
    {s : List ℕ} (hs : s ∈ ss) : ∃ c, p s c = true := by
  induction ss generalizing cs with
  | nil => simp at hs
  | cons a ss ih =>
    cases cs with
    | nil => simp [coveredPairs] at h
    | cons c cs =>
      rw [coveredPairs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨c, h.1⟩
      · exact ih h.2 hs'

set_option maxHeartbeats 4000000 in
private theorem deadDom_ok :
    coveredPairs (fun s w => isTreeOrder (seedRowsDom s) 11 (unpack 9 w))
      deadDomSeeds initTreesDom = true := by
  decide +kernel

private def checkRound (r : ℕ) (certs : List (List ℕ × Cert)) : Bool :=
  (liveSeeds r).all (fun s => (liveSeeds (r + 1)).contains s || certs.any (fun p => p.1 == s)) &&
  let lKeys := (liveSeeds r).map maskKey
  certs.all (fun p => verifyAux false (liveSeeds r) lKeys 10 (seedRowsMissed p.1) 12 p.2)

set_option maxHeartbeats 16000000 in
private theorem round0_ok : checkRound 0 roundCerts0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round1_ok : checkRound 1 roundCerts1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round2_ok : checkRound 2 roundCerts2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round3_ok : checkRound 3 roundCerts3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round4_ok : checkRound 4 roundCerts4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round5_ok : checkRound 5 roundCerts5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round6_ok : checkRound 6 roundCerts6 = true := by decide +kernel

private theorem round7_ok : checkRound 7 roundCerts7 = true := by
  unfold checkRound
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · decide +kernel
  · simp only [roundCerts7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨r7_0_ok, r7_1_ok⟩

private lemma seedRowsMissed_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsMissed s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edge, seedRowsMissed] <;> decide

private lemma seedRowsDom_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom] <;> decide

/- Embedding any ordered 6-neighbor list L around a missed pentagon into seedRowsMissed / extendSeq. -/
omit [Fintype V] in
private lemma labelled_ordered_missed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 6) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (seedRowsMissed (L.map obs)) 12 f := by
  intro obs
  let s := L.map obs
  let f : ℕ → V := fun i =>
    if h : i < 5 then v ⟨i, h⟩
    else if i = 5 then x
    else L.getD (i - 6) x
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_5 : f 5 = x := by simp [f]
  have hf_ge6 (i : ℕ) (hi : 6 ≤ i) (hi12 : i < 12) : f i = L[i - 6]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, show i ≠ 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 6 < L.length by omega)]
  have hx_ne_v (i : Fin 5) : x ≠ v i := by
    intro h
    have had := (ha i (i + 1)).mpr (Or.inl rfl)
    rw [← h] at had
    exact hx _ had
  have hw_ne_v (j : ℕ) (hj : j < 6) (i : Fin 5) : L[j]'(by omega) ≠ v i := by
    intro h
    have had := hL_adj (L[j]'(by omega)) (List.getElem_mem _)
    rw [h] at had
    exact hx i had
  have hw_ne_x (j : ℕ) (hj : j < 6) : L[j]'(by omega) ≠ x :=
    (hL_adj (L[j]'(by omega)) (List.getElem_mem _)).ne.symm
  have hs_get (j : ℕ) (hj : j < 6) : s.getD j 0 = obs (L[j]'(by omega)) := by
    dsimp only [s]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < L.length by omega)]
  have hobs_lt32 (j : ℕ) (hj : j < 6) : s.getD j 0 < 32 := by
    have hmem : s.getD j 0 ∈ validMasks := by
      rw [hs_get j hj]
      exact valid_c5_mask htf v ha _
    have hle : ∀ m ∈ validMasks, m < 32 := by decide +kernel
    exact hle _ hmem
  have hrow_ge6 (i : ℕ) (hi : 6 ≤ i) (hi12 : i < 12) : seedRowsMissed s i = s.getD (i - 6) 0 + 32 := by
    have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbit_add32 : ∀ m < 32, ∀ k < 12,
      (m + 32).testBit k = if k < 5 then m.testBit k else if k = 5 then true else false := by
    decide +kernel
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij
      exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5] at hij
      by_cases hj' : j = 5
      · subst hj'; rw [hf_5] at hij; exact (hx_ne_v _ hij.symm).elim
      · rw [hf_ge6 j (by omega) hj] at hij; exact (hw_ne_v (j - 6) (by omega) _ hij.symm).elim
    · rw [hf_lt5 j hj5] at hij
      by_cases hi' : i = 5
      · subst hi'; rw [hf_5] at hij; exact (hx_ne_v _ hij).elim
      · rw [hf_ge6 i (by omega) hi] at hij; exact (hw_ne_v (i - 6) (by omega) _ hij).elim
    · by_cases hi' : i = 5 <;> by_cases hj' : j = 5
      · omega
      · subst hi'; rw [hf_5, hf_ge6 j (by omega) hj] at hij
        exact (hw_ne_x (j - 6) (by omega) hij.symm).elim
      · subst hj'; rw [hf_5, hf_ge6 i (by omega) hi] at hij
        exact (hw_ne_x (i - 6) (by omega) hij).elim
      · rw [hf_ge6 i (by omega) hi, hf_ge6 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hL_nd).mp hij
        omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]
      exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]
      exact seedRowsMissed_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · by_cases hj' : j = 5
      · subst hj'
        rw [edge_of_lt _ hlt, hf_lt5 i (by omega), hf_5, adj_comm]
        simp [seedRowsMissed, hx]
      · rw [edge_of_lt _ hlt, hf_ge6 j (by omega) hj]
        have hrow := hrow_ge6 j (by omega) hj
        have hbit := hbit_add32 (s.getD (j - 6) 0) (hobs_lt32 (j - 6) (by omega)) i hi
        dsimp only [s] at hrow hbit
        rw [hrow, hbit]
        by_cases hi5 : i < 5
        · rw [if_pos hi5, hf_lt5 i hi5, hs_get (j - 6) (by omega)]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [if_neg hi5]
          by_cases hi' : i = 5
          · subst hi'
            rw [if_pos rfl, hf_5]
            simp [hL_adj (L[j - 6]'(by omega)) (List.getElem_mem _)]
          · rw [if_neg hi', hf_ge6 i (by omega) hi]
            simp only [Bool.false_eq_true, false_iff]
            intro hadj
            exact no_triangle htf (hL_adj _ (List.getElem_mem _))
              (hL_adj _ (List.getElem_mem _)) hadj

omit [Fintype V] in
private lemma labelled_ordered_extendSeq (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 6) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (extendSeq baseRows 6 (L.map obs)) 12 f := by
  intro obs
  obtain ⟨f, hl⟩ := labelled_ordered_missed htf v hv ha x hx L hL_nd hL_len hL_adj
  have heq := extendSeq_eq_seedRowsMissed (s := L.map obs) (by simp [hL_len])
  refine ⟨f, ⟨hl.inj, fun i hi j hj => ?_⟩⟩
  simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj

omit [Fintype V] in
private lemma labelled_missed_seed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 6) (hW_adj : ∀ w ∈ W, G.Adj x w) :
    let s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
    ∃ f : ℕ → V, Labelled G (seedRowsMissed s) 12 f := by
  intro s
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let v' : Fin 5 → V := fun i => v (dih a p.2 i)
  have hv'_inj : Function.Injective v' := hv.comp (dih_inj a p.2)
  have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha _ _).trans (dih_adj a p.2 i j)
  have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a p.2 i)
  let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 6 := by rw [hpermW.length_eq, hW_len]
  have hW'_adj : ∀ w ∈ W', G.Adj x w := fun w hw => hW_adj w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := by
    dsimp only [W', s]
    rw [map_sortByKey, hseq]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun w _ => observe_dih v a p.2 w (valid_c5_mask htf v ha w)
  rw [← hW'_map_eq]
  exact labelled_ordered_missed htf v' hv'_inj hv'_adj x hx' W' hW'_nd hW'_len hW'_adj

/- Phase 1: InitCert base case + 8-round induction proves AllPentagonsDom G. -/
private lemma validMasks_drop_mem : ∀ (i : Fin 11), ∀ y ∈ validMasks,
    validMasks.getD i.val 0 ≤ y → y ∈ validMasks.drop i.val := by
  decide +kernel

private lemma round0_inv (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8) :
    RoundInv G (liveSeeds 0) := by
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  let obs0 (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  have hvalid0 : ∀ w ∈ W, obs0 w ∈ validMasks := fun w _ => valid_c5_mask htf v ha w
  by_cases hpair : ∃ w ∈ W, obs0 w ∉ singMasks
  · obtain ⟨w0, hw0, hw0_pair⟩ := hpair
    obtain ⟨a, ha5⟩ := pullMask_pair_to_five (obs0 w0) (hvalid0 w0 hw0) hw0_pair
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_5 : obs w0 = 5 := by rw [hobs_eq, ha5]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 5 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 5 := by rw [hperm_rest.length_eq, hW_rest_len]
    have hW_rest'_sorted : (W_rest'.map obs).Pairwise (· ≤ ·) := by
      dsimp only [W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    cases hW_eq : W_rest' with
    | nil => simp [hW_eq] at hW_rest'_len
    | cons w1 W4 =>
      have hW4_len : W4.length = 4 := by simp [hW_eq] at hW_rest'_len; exact hW_rest'_len
      let L := w0 :: w1 :: W4
      have hpermL : L.Perm W := ((hW_eq ▸ hperm_rest).cons w0).trans hperm0
      have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
      have hL_len : L.length = 6 := by rw [hpermL.length_eq, hW_len]
      have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
      obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
      set m2 := obs w1
      set xs4 := W4.map obs
      have hxs4_len : xs4.length = 4 := by simp [xs4, hW4_len]
      have hpair_cons : (m2 :: xs4).Pairwise (· ≤ ·) := by
        simpa [hW_eq, m2, xs4] using hW_rest'_sorted
      have hxs4_sorted : xs4.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair_cons).2
      have hxs4_ge : ∀ y ∈ xs4, m2 ≤ y := (List.pairwise_cons.mp hpair_cons).1
      have hxs4_valid : ∀ y ∈ xs4, y ∈ validMasks := by
        intro y hy
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
        exact valid_c5_mask htf v' hv'_adj w
      have hm2_valid : m2 ∈ validMasks := valid_c5_mask htf v' hv'_adj w1
      have hhl_rw : Labelled G (extendSeq (extend (extend baseRows 6 37) 7 (m2 + 32)) 8 xs4) (8 + 4) f := by
        change Labelled G (extendSeq (extend (extend baseRows 6 (obs w0 + 32)) 7 (m2 + 32)) 8 xs4) (8 + 4) f at hl
        rwa [hw0_5] at hl
      have hcanon_eq : canon6 (xs4.reverse ++ [m2, 5]) = canon6 (W.map obs0) := by
        have hp1 : (xs4.reverse ++ [m2, 5]).Perm (5 :: m2 :: xs4) := by
          have h1 : (xs4.reverse ++ [m2, 5]).Perm ([m2, 5] ++ xs4.reverse) := List.perm_append_comm
          have h2 : ([m2, 5] ++ xs4.reverse).Perm ([5, m2] ++ xs4) :=
            (List.Perm.swap 5 m2 []).append (List.reverse_perm xs4)
          exact h1.trans h2
        have hp2 : (5 :: m2 :: xs4).Perm (W.map obs) := by
          have : 5 :: m2 :: xs4 = L.map obs := by simp [L, hw0_5, m2, xs4]
          rw [this]; exact hpermL.map obs
        have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
          rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
        rw [canon6_perm (hp1.trans hp2), hmap_pull]
        exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
      rw [← hcanon_eq]
      have hvm_drop_sorted : ∀ k : ℕ, (validMasks.drop k).Pairwise (· ≤ ·) := fun _ =>
        (by decide +kernel : validMasks.Pairwise (· ≤ ·)).drop
      have hm2_cases : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 4 ∨ m2 = 5 ∨ m2 = 8 ∨
          m2 = 9 ∨ m2 = 10 ∨ m2 = 16 ∨ m2 = 18 ∨ m2 = 20 := by
        simpa [validMasks] using hm2_valid
      rcases hm2_cases with h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [0, 5] (validMasks.drop 0) xs4 initPairCert0 f
          initPair0_ok (hvm_drop_sorted 0) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 0 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [1, 5] (validMasks.drop 1) xs4 initPairCert1 f
          initPair1_ok (hvm_drop_sorted 1) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 1 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [2, 5] (validMasks.drop 2) xs4 initPairCert2 f
          initPair2_ok (hvm_drop_sorted 2) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 2 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [4, 5] (validMasks.drop 3) xs4 initPairCert3 f
          initPair3_ok (hvm_drop_sorted 3) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 3 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [5, 5] (validMasks.drop 4) xs4 initPairCert4 f
          initPair4_ok (hvm_drop_sorted 4) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 4 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [8, 5] (validMasks.drop 5) xs4 initPairCert5 f
          initPair5_ok (hvm_drop_sorted 5) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 5 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [9, 5] (validMasks.drop 6) xs4 initPairCert6 f
          initPair6_ok (hvm_drop_sorted 6) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 6 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [10, 5] (validMasks.drop 7) xs4 initPairCert7 f
          initPair7_ok (hvm_drop_sorted 7) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 7 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [16, 5] (validMasks.drop 8) xs4 initPairCert8 f
          initPair8_ok (hvm_drop_sorted 8) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 8 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [18, 5] (validMasks.drop 9) xs4 initPairCert9 f
          initPair9_ok (hvm_drop_sorted 9) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 9 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [20, 5] (validMasks.drop 10) xs4 initPairCert10 f
          initPair10_ok (hvm_drop_sorted 10) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 10 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
  · push Not at hpair
    obtain ⟨w0, hw0, i0, hw0_i⟩ := hW_near
    have hw0_nz : obs0 w0 ≠ 0 := by
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w0 5 i0.val).mpr
        ⟨i0.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i0.isLt] using hw0_i⟩
      dsimp only [obs0] at hz
      rw [hz] at hb; simp at hb
    obtain ⟨a, ha1⟩ := pullMask_sing_to_one (obs0 w0) (hpair w0 hw0) hw0_nz
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_1 : obs w0 = 1 := by rw [hobs_eq, ha1]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 5 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 5 := by rw [hperm_rest.length_eq, hW_rest_len]
    let L := w0 :: W_rest'
    have hpermL : L.Perm W := (hperm_rest.cons w0).trans hperm0
    have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
    have hL_len : L.length = 6 := by rw [hpermL.length_eq, hW_len]
    have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
    obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
    set xs5 := W_rest'.map obs
    have hxs5_len : xs5.length = 5 := by simp [xs5, hW_rest'_len]
    have hxs5_sorted : xs5.Pairwise (· ≤ ·) := by
      dsimp only [xs5, W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    have hxs5_sing : ∀ y ∈ xs5, y ∈ singMasks := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hwW : w ∈ W := hperm0.subset (List.mem_cons_of_mem _ (hperm_rest.subset hw))
      rw [hobs_eq]
      exact pullMask_sing a (obs0 w) (hpair w hwW)
    have hhl_rw : Labelled G (extendSeq (extend baseRows 6 33) 7 xs5) (7 + 5) f := by
      change Labelled G (extendSeq (extend baseRows 6 (obs w0 + 32)) 7 xs5) (7 + 5) f at hl
      rwa [hw0_1] at hl
    have hcanon_eq : canon6 (xs5.reverse ++ [1]) = canon6 (W.map obs0) := by
      have hp1 : (xs5.reverse ++ [1]).Perm (1 :: xs5) :=
        List.perm_append_comm.trans ((List.reverse_perm xs5).cons 1)
      have hp2 : (1 :: xs5).Perm (W.map obs) := by
        have : 1 :: xs5 = L.map obs := by simp [L, hw0_1, xs5]
        rw [this]; exact hpermL.map obs
      have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
        rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
      rw [canon6_perm (hp1.trans hp2), hmap_pull]
      exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
    rw [← hcanon_eq]
    have hsm_sorted : singMasks.Pairwise (· ≤ ·) := by decide +kernel
    exact verifyInit_sound ht 5 _ 7 [1] singMasks xs5 initSingCert f
      initSing_ok hsm_sorted hxs5_len hxs5_sorted hxs5_sing hhl_rw

private lemma round_step (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8)
    {r : ℕ} {certs : List (List ℕ × Cert)}
    (hcheck : checkRound r certs = true) (hprev : RoundInv G (liveSeeds r)) :
    RoundInv G (liveSeeds (r + 1)) := by
  unfold checkRound at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hcheck
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  have hcur := hprev v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  rcases hcheck.1 s hcur with hnext | ⟨⟨s', c⟩, hmem, hs'⟩
  · exact hnext
  · subst hs'
    obtain ⟨f, hl⟩ := labelled_missed_seed htf v hv ha x hx W hW_nd hW_len hW_adj
    have hv_ok : verify false (liveSeeds r) 10 (seedRowsMissed s) 12 c = true := hcheck.2 (s, c) hmem
    exact (verify_sound hdeg htf ht (dom := false) (live := liveSeeds r)
      (by simpa using hprev) (by omega) (seedRowsMissed_c5 s) hl hv_ok).elim

private lemma all_pentagons_dom (hg : G.Connected)
    (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8) :
    AllPentagonsDom G := by
  have r0 := round0_inv htf ht
  have r1 := round_step hdeg htf ht round0_ok r0
  have r2 := round_step hdeg htf ht round1_ok r1
  have r3 := round_step hdeg htf ht round2_ok r2
  have r4 := round_step hdeg htf ht round3_ok r3
  have r5 := round_step hdeg htf ht round4_ok r4
  have r6 := round_step hdeg htf ht round5_ok r5
  have r7 := round_step hdeg htf ht round6_ok r6
  have r8 := round_step hdeg htf ht round7_ok r7
  intro v hv ha
  by_contra! hf
  obtain ⟨x, y, hx, hxy, i0, hyi⟩ := boundary hg v ha hf
  have hcard : 5 ≤ (G.neighborFinset x \ {y}).card := by
    have hy_in : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    rw [card_sdiff, inter_eq_left.mpr (singleton_subset_iff.mpr hy_in), card_singleton]
    have := hdeg x; omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hcard
  let W := y :: E.toList
  have hW_nd : W.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hyE => (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hyE))).2 (mem_singleton_self y),
      E.nodup_toList⟩
  have hW_len : W.length = 6 := by simp [W, hEcard]
  have hW_adj : ∀ w ∈ W, G.Adj x w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hxy
    · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw'))).1
  have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := ⟨y, List.mem_cons_self, i0, hyi⟩
  have hmem := r8 v hv ha x hx W hW_nd hW_len hW_adj hW_near
  simp [liveSeeds] at hmem

/- Phase 2: AllPentagonsDom + alpha >= 8 gives a dominating seed -> contradiction! -/
omit [Fintype V] [DecidableRel G.Adj] in
private lemma rotate_inter_zero_two (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hi : G.IsIndepSet (I : Set V))
    (hic : (I ∩ univ.image v).card = 2) :
    ∃ a : Fin 5, v a ∈ I ∧ v (a + 2) ∈ I := by
  let J := univ.filter fun i : Fin 5 => v i ∈ I
  have hJ_card : J.card = 2 := by
    have heq : I ∩ univ.image v = J.image v := by
      ext x
      simp only [mem_inter, mem_image, mem_univ, true_and, J, mem_filter]
      constructor
      · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
      · rintro ⟨i, hiI, rfl⟩; exact ⟨hiI, i, rfl⟩
    rw [heq, card_image_of_injective _ hv] at hic
    exact hic
  have hJ_ind : ∀ i ∈ J, i + 1 ∉ J := by
    intro i hiJ hi1J
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hiJ).2 (mem_filter.mp hi1J).2 he.ne he
  have hfin : ∀ S : Finset (Fin 5), S.card = 2 → (∀ i ∈ S, i + 1 ∉ S) →
      ∃ a : Fin 5, a ∈ S ∧ a + 2 ∈ S := by decide +kernel
  obtain ⟨a, ha1, ha2⟩ := hfin J hJ_card hJ_ind
  exact ⟨a, (mem_filter.mp ha1).2, (mem_filter.mp ha2).2⟩

omit [Fintype V] in
private lemma labelled_dom_seed (htf : G.CliqueFree 3)
    (hdom : AllPentagonsDom G)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hi : G.IsIndepSet (I : Set V))
    (h0I : v 0 ∈ I) (h2I : v 2 ∈ I)
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 6)
    (hW_I : ∀ w ∈ W, w ∈ I) (hW_out : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v i) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    let s := sortList (W.map obs)
    s ∈ allDomSeeds ∧ ∃ f : ℕ → V, Labelled G (seedRowsDom s) 11 f := by
  intro obs s
  have hobs_dom : ∀ w ∈ W, obs w ∈ domMasks := by
    intro w hw
    have hvm := valid_c5_mask htf v ha w
    have hnz : obs w ≠ 0 := by
      obtain ⟨i, hwi⟩ := hdom v hv ha w
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w 5 i.val).mpr
        ⟨i.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i.isLt] using hwi⟩
      dsimp only [obs] at hz
      rw [hz] at hb; simp at hb
    have hb0 : (obs w).testBit 0 = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5 0).mp hb
      exact hi (hW_I w hw) h0I hadj.ne hadj
    have hb2 : (obs w).testBit 2 = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5 2).mp hb
      exact hi (hW_I w hw) h2I hadj.ne hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m.testBit 2 = false → m ∈ domMasks := by
      decide +kernel
    exact hdec (obs w) hvm hnz hb0 hb2
  have hs_dom : s ∈ allDomSeeds := by
    unfold allDomSeeds
    have hdm_sorted : domMasks.Pairwise (· ≤ ·) := by decide +kernel
    refine mem_sortedTuples 6 domMasks s hdm_sorted (by rw [length_sortList, List.length_map, hW_len])
      (sorted_sortList _) ?_
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    exact hobs_dom w hw
  refine ⟨hs_dom, ?_⟩
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 6 := by rw [hpermW.length_eq, hW_len]
  have hW'_I : ∀ w ∈ W', w ∈ I := fun w hw => hW_I w (hpermW.subset hw)
  have hW'_out : ∀ w ∈ W', ∀ i : Fin 5, w ≠ v i := fun w hw => hW_out w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := map_sortByKey obs W
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi5 : i < 5) : f i = v ⟨i, hi5⟩ := dif_pos hi5
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi11 : i < 11) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hs_get (j : ℕ) (hj : j < 6) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map_eq]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi11 : i < 11) : seedRowsDom s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi11 j hj11 hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij
      exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj11] at hij
      exact (hW'_out _ (List.getElem_mem _) _ hij.symm).elim
    · rw [hf_ge5 i (by omega) hi11, hf_lt5 j hj5] at hij
      exact (hW'_out _ (List.getElem_mem _) _ hij).elim
    · rw [hf_ge5 i (by omega) hi11, hf_ge5 j (by omega) hj11] at hij
      have heq := (List.Nodup.getElem_inj_iff hW'_nd).mp hij
      omega
  · intro i hi11 j hj11
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]
      exact this j hj11 i hi11 (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]
      exact seedRowsDom_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · rw [edge_of_lt _ hlt, hf_ge5 j (by omega) hj11]
      have hrow := hrow_ge5 j (by omega) hj11
      rw [hrow, hs_get (j - 5) (by omega)]
      by_cases hi5 : i < 5
      · rw [hf_lt5 i hi5]
        simp only [obs, observe_bit, hi5, true_and, adj_comm]
        have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi5)
        rw [hm]
      · rw [hf_ge5 i (by omega) hi11]
        have hlt32 : obs (W'[j - 5]'(by omega)) < 2 ^ 5 := by
          have hm := hobs_dom (W'[j - 5]'(by omega)) (hpermW.subset (List.getElem_mem _))
          have hle : ∀ m ∈ domMasks, m < 32 := by decide +kernel
          exact hle _ hm
        rw [Nat.testBit_lt_two_pow (hlt32.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp only [Bool.false_eq_true, false_iff]
        intro hadj
        exact hi (hW'_I _ (List.getElem_mem _)) (hW'_I _ (List.getElem_mem _)) hadj.ne hadj

/- Main unrestricted-order k = 6 impossibility theorem. -/
private theorem no_k6 (hg : G.Connected)
    (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (hα : 8 ≤ G.indepNum) (ht : largestInducedTreeSize G ≤ 8)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) : False := by
  have hdom : AllPentagonsDom G := all_pentagons_dom hg hdeg htf ht
  obtain ⟨v0, hv0, ha0⟩ := exists_induced_c5 htf h5
  obtain ⟨I, hI_ind, hI_card, hIC_card⟩ := dom_inter_eq_two ht htf hα v0 hv0 ha0 (hdom v0 hv0 ha0)
  obtain ⟨a, ha1, ha2⟩ := rotate_inter_zero_two v0 hv0 ha0 hI_ind hIC_card
  let v : Fin 5 → V := fun i => v0 (dih a false i)
  have hv : Function.Injective v := hv0.comp (dih_inj a false)
  have ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha0 _ _).trans (dih_adj a false i j)
  have h0I : v 0 ∈ I := by simpa [v, dih] using ha1
  have h2I : v 2 ∈ I := by simpa [v, dih] using ha2
  have hC_eq : univ.image v = univ.image v0 := by
    ext x
    simp only [mem_image, mem_univ, true_and, v]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨dih a false i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j - a, by simp [dih]⟩
  have hdiff_card : 6 ≤ (I \ univ.image v).card := by
    rw [card_sdiff, inter_comm, hC_eq, hIC_card]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hdiff_card
  let W := E.toList
  have hW_nd : W.Nodup := E.nodup_toList
  have hW_len : W.length = 6 := by simp [W, hEcard]
  have hW_I : ∀ w ∈ W, w ∈ I := fun w hw => (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw))).1
  have hW_out : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v i := by
    intro w hw i hwi
    exact (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw))).2 (hwi ▸ mem_image_of_mem v (mem_univ i))
  obtain ⟨hs_dom, f, hl⟩ := labelled_dom_seed htf hdom v hv ha hI_ind h0I h2I W hW_nd hW_len hW_I hW_out
  set s := sortList (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hreflect : ∀ (target : List ℕ), sortList (s.map (pullMask 2 true)) = target →
      ∃ f' : ℕ → V, Labelled G (seedRowsDom target) 11 f' := by
    intro target htgt
    let v' : Fin 5 → V := fun i => v (dih 2 true i)
    have hv' : Function.Injective v' := hv.comp (dih_inj 2 true)
    have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj 2 true i j)
    have h0I' : v' 0 ∈ I := by simpa [v', dih] using h2I
    have h2I' : v' 2 ∈ I := by simpa [v', dih] using h0I
    have hW_out' : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v' i := fun w hw i => hW_out w hw (dih 2 true i)
    obtain ⟨_, f', hl'⟩ := labelled_dom_seed htf hdom v' hv' ha' hI_ind h0I' h2I' W hW_nd hW_len hW_I hW_out'
    have hs'_eq : sortList (W.map fun w => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) = target := by
      have hmap : (W.map fun w => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) =
          (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5).map (pullMask 2 true) := by
        rw [List.map_map]
        exact List.map_congr_left fun w _ => observe_dih v 2 true w (valid_c5_mask htf v ha w)
      rw [hmap, ← htgt]
      have hperm : (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5).Perm s :=
        List.perm_iff_count.mpr fun k => (count_sortList k _).symm
      exact sortList_perm_eq (hperm.map (pullMask 2 true))
    rw [hs'_eq] at hl'
    exact ⟨f', hl'⟩
  by_cases hsurv : s ∈ domSurvSeeds
  · have hcases : s = domSurvSeeds.getD 0 [] ∨ s = domSurvSeeds.getD 1 [] ∨
        s = domSurvSeeds.getD 2 [] ∨ s = domSurvSeeds.getD 3 [] ∨ s = domSurvSeeds.getD 4 [] := by
      simp only [domSurvSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢
      exact hsurv
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · rw [h0] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom0_ok
    · rw [h1] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom1_ok
    · rw [h2] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom2_ok
    · obtain ⟨f', hl'⟩ := hreflect (domSurvSeeds.getD 1 []) (by rw [h3]; decide +kernel)
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl' dom1_ok
    · obtain ⟨f', hl'⟩ := hreflect (domSurvSeeds.getD 0 []) (by rw [h4]; decide +kernel)
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl' dom0_ok
  · have hdead : s ∈ deadDomSeeds := by
      unfold deadDomSeeds
      rw [List.mem_filter]
      exact ⟨hs_dom, by simp [hsurv]⟩
    obtain ⟨w, hw⟩ := coveredPairs_mem deadDom_ok hdead
    obtain ⟨_, hc, htree⟩ := tree_of_order hl (unpack 9 w) hw
    have h := (card_le_largestInducedTreeSize htree).trans ht
    rw [hc, length_unpack] at h
    omega

end

/-- Connectivity seven case (next finite degree barrier). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → vertexConnectivity G = 7 →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Connectivity eight and above, where the 25-vertex extremal family starts. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 8 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro h7 h8 V _ _ G hg hgc hk hα ht hs hb htri hgirth h5 hnp
  by_cases hk6 : vertexConnectivity G = 6
  · have hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card := fun x =>
      hk6 ▸ connectivity_le_neighbor_card (G := G) x
    exact (no_k6 hg hdeg (by omega) (by omega) htri h5).elim
  · by_cases hk7 : vertexConnectivity G = 7
    · exact h7 G hg hgc hk7 hα ht hs hb htri hgirth h5 hnp
    · exact h8 G hg hgc (by omega) hα ht hs hb htri hgirth h5 hnp

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
"""

full = HEADER + DATA + FOOTER
assert '"' not in full, "Found double quote!"
out = args.out
out.write_text(full, encoding="utf-8")
print(f"Wrote {out} ({len(full.encode())} bytes, {full.count(chr(10))} lines)")
