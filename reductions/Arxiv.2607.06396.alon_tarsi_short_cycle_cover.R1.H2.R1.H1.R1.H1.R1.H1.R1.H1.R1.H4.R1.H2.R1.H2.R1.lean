import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H2.R1.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H2.R1.H2
-- Credit: @queelius

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-- Two-cycle 2-factors of order at most 14: [5,5], [5,7], [5,9], [7,7]. -/
def H1 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V → V) (rs : List (Σ a : V, F.Walk a a)),
    (∀ p ∈ rs, p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v, ∃ p ∈ rs, v ∈ p.2.toSubgraph.verts) →
    (∀ v, (F.neighborSet v).ncard = 2) →
    Function.Involutive mate → (∀ v, mate v ≠ v) →
    (∀ v, ¬F.Adj v (mate v)) → (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) →
    G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    (∀ L, P V G L → P V G Lᶜ → 4 ≤ C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    rs.map (fun p => p.2.length) ∈ [[5, 5], [5, 7], [5, 9], [7, 7]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧ 5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

/-- Two-cycle 2-factors of order 16: [5,11], [7,9]. -/
def H2 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V → V) (rs : List (Σ a : V, F.Walk a a)),
    (∀ p ∈ rs, p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v, ∃ p ∈ rs, v ∈ p.2.toSubgraph.verts) →
    (∀ v, (F.neighborSet v).ncard = 2) →
    Function.Involutive mate → (∀ v, mate v ≠ v) →
    (∀ v, ¬F.Adj v (mate v)) → (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) →
    G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    (∀ L, P V G L → P V G Lᶜ → 4 ≤ C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    rs.map (fun p => p.2.length) ∈ [[5, 11], [7, 9]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧ 5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

/-- Asymmetric two-cycle 2-factors of order 18: [5,13], [7,11]. -/
def H3 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V → V) (rs : List (Σ a : V, F.Walk a a)),
    (∀ p ∈ rs, p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v, ∃ p ∈ rs, v ∈ p.2.toSubgraph.verts) →
    (∀ v, (F.neighborSet v).ncard = 2) →
    Function.Involutive mate → (∀ v, mate v ≠ v) →
    (∀ v, ¬F.Adj v (mate v)) → (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) →
    G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    (∀ L, P V G L → P V G Lᶜ → 4 ≤ C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    rs.map (fun p => p.2.length) ∈ [[5, 13], [7, 11]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧ 5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

/-- Balanced two-cycle 2-factor of order 18: [9,9]. -/
def H4 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V → V) (rs : List (Σ a : V, F.Walk a a)),
    (∀ p ∈ rs, p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v, ∃ p ∈ rs, v ∈ p.2.toSubgraph.verts) →
    (∀ v, (F.neighborSet v).ncard = 2) →
    Function.Involutive mate → (∀ v, mate v ≠ v) →
    (∀ v, ¬F.Adj v (mate v)) → (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) →
    G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    (∀ L, P V G L → P V G Lᶜ → 4 ≤ C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    rs.map (fun p => p.2.length) = [9, 9] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧ 5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 V _ _ G F _ mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h
  · exact h1 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h1 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h1 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h2 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h3 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h1 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h2 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h3 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp (by rw [h]; decide)
  · exact h4 V G F mate rs hC hd hu hF hm hn hsep ha hf hc hcut hp h

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
