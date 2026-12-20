import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# A repeated-neighbor bound for directed path partitions

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6).
Adapted from YhuiYin's two-copy argument for the induced-forest
parameter in Left to Solve note 1014033 on Written on the Wall II, 40.

This file proves a conditional equivalence. The Hamilton path assertion
for all two-sided double Hall matrices is an open hypothesis. A matrix is
a reflexive relation. Diagonal entries certify the prescribed matching.
A path has no repeated vertices, so no diagonal entry can be a path step.
-/

namespace Repeated

variable {V : Type} [Fintype V]

/-- Columns hit by at least two different rows of S. -/
noncomputable def twice (R : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ R x y ∧ R z y

theorem mem_twice {R : V → V → Prop} {S : Finset V} {y : V} :
    y ∈ twice R S ↔ ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ R x y ∧ R z y := by
  classical
  simp [twice]

def Double (R : V → V → Prop) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → S.card ≤ (twice R S).card

def DefectLE (R : V → V → Prop) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ (twice R S).card + d

def Traceable (R : V → V → Prop) : Prop :=
  ∃ p : List V, p.Nodup ∧ p.IsChain R ∧ ∀ x, x ∈ p

def Cover (R : V → V → Prop) (d : ℕ) : Prop :=
  ∃ k ≤ d, ∃ paths : Fin k → List V,
    (∀ i, (paths i).Nodup ∧ (paths i).IsChain R) ∧ ∀ x, ∃! i, x ∈ paths i

def HamiltonAssertion : Prop :=
  ∀ (X : Type) [Fintype X] (R : X → X → Prop), (∀ x, R x x) →
    Double R → Double (flip R) → Traceable R

def CoverAssertion : Prop :=
  ∀ (X : Type) [Fintype X] (R : X → X → Prop), (∀ x, R x x) →
    ∀ d : ℕ, DefectLE R d → DefectLE (flip R) d → Cover R d

/-- Two separate copies, with 2d further vertices adjacent in both directions. -/
abbrev Expanded (V : Type) (d : ℕ) := (Bool × V) ⊕ Fin (2*d)

private def localEdge (R : V → V → Prop) (x y : Bool × V) : Prop :=
  x.1 = y.1 ∧ R x.2 y.2

def augment (R : V → V → Prop) (d : ℕ) : Expanded V d → Expanded V d → Prop
  | .inl x, .inl y => localEdge R x y
  | _, _ => True

omit [Fintype V] in
theorem augment_refl {R : V → V → Prop} (refl : ∀ x, R x x) (d : ℕ) :
    ∀ x, augment R d x x := by
  rintro (⟨i,x⟩|j)
  · exact ⟨rfl, refl x⟩
  · trivial

omit [Fintype V] in
theorem augment_flip (R : V → V → Prop) (d : ℕ) :
    flip (augment R d) = augment (flip R) d := by
  funext x y
  apply propext
  cases x <;> cases y <;> simp [flip, augment, localEdge, eq_comm]

private def copy (d : ℕ) (i : Bool) : V ↪ Expanded V d where
  toFun x := .inl (i,x)
  inj' := by intro x y h; simpa using h

private def extra (V : Type) (d : ℕ) : Fin (2*d) ↪ Expanded V d where
  toFun x := .inr x
  inj' := by intro x y h; simpa using h

theorem double_augment {R : V → V → Prop} {d : ℕ} (refl : ∀ x, R x x)
    (h : DefectLE R d) : Double (augment R d) := by
  classical
  intro S hs
  by_cases hu : ∃ u, (Sum.inr u : Expanded V d) ∈ S
  · obtain ⟨u, hu⟩ := hu
    apply Finset.card_le_card
    intro x hx
    apply mem_twice.mpr
    by_cases he : x = .inr u
    · subst x
      obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne hs (.inr u)
      exact ⟨y, hy, .inr u, hu, hne, by cases y <;> trivial, trivial⟩
    · exact ⟨x, hx, .inr u, hu, he, augment_refl refl d x, by cases x <;> trivial⟩
  let X := fun i => Finset.univ.filter fun x : V => copy d i x ∈ S
  have mem (i : Bool) (x : V) : x ∈ X i ↔ copy d i x ∈ S := by simp [X]
  have apart (U W : Finset V) :
      Disjoint (U.map (copy d false)) (W.map (copy d true)) := by
    rw [Finset.disjoint_left]
    rintro _ hu hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hw
    have bad : true = false := congrArg Prod.fst (Sum.inl.inj hb)
    cases bad
  have eq : S = (X false).map (copy d false) ∪ (X true).map (copy d true) := by
    ext x
    rw [Finset.mem_union]
    constructor
    · intro hx
      rcases x with ⟨(_|_),x⟩|u
      · exact Or.inl (Finset.mem_map.mpr ⟨x, (mem _ _).mpr hx, rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨x, (mem _ _).mpr hx, rfl⟩)
      · exact (hu ⟨u,hx⟩).elim
    · rintro (ha|ha) <;> obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha <;>
        exact (mem _ _).mp hx
  have count : S.card = (X false).card + (X true).card := by
    rw [eq, Finset.card_union_of_disjoint (apart _ _), Finset.card_map, Finset.card_map]
  let Y := fun i => (twice R (X i)).map (copy d i)
  let Z := Finset.univ.map (extra V d)
  have hit (i : Bool) : Y i ⊆ twice (augment R d) S := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x,hx,z,hz,hne,hxv,hzv⟩ := mem_twice.mp hv
    exact mem_twice.mpr ⟨_, (mem _ _).mp hx, _, (mem _ _).mp hz,
      (copy d i).injective.ne hne, ⟨rfl,hxv⟩, ⟨rfl,hzv⟩⟩
  have allZ : Z ⊆ twice (augment R d) S := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x,hx,z,hz,hne⟩ := Finset.one_lt_card.mp hs
    exact mem_twice.mpr ⟨x,hx,z,hz,hne, by cases x <;> trivial, by cases z <;> trivial⟩
  have separate : Disjoint (Y false ∪ Y true) Z := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx'
    rcases Finset.mem_union.mp hx with h'|h' <;>
      obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h' <;> cases hz
  have hjoin := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (hit false) (hit true)) allZ)
  rw [Finset.card_union_of_disjoint separate,
      Finset.card_union_of_disjoint (apart _ _)] at hjoin
  simp only [Z, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hjoin
  have := h (X false)
  have := h (X true)
  omega

section Cut
omit [Fintype V]

private def foldLeft {X Y : Type} : X ⊕ Y → Option X
  | .inl x => some x
  | .inr _ => none

private def foldRight {X Y : Type} : X ⊕ Y → Option Y
  | .inl _ => none
  | .inr y => some y

private theorem keepLeft {X Y : Type} {p : List (X ⊕ Y)} (hp : p.Nodup) :
    (p.filterMap foldLeft).Nodup :=
  List.Nodup.filterMap (by
    rintro (a|a) (b|b) x ha hb <;> simp [foldLeft] at ha hb ⊢; exact ha.trans hb.symm) hp

private theorem keepRight {X Y : Type} {p : List (X ⊕ Y)} (hp : p.Nodup) :
    (p.filterMap foldRight).Nodup :=
  List.Nodup.filterMap (by
    rintro (a|a) (b|b) x ha hb <;> simp [foldRight] at ha hb ⊢; exact ha.trans hb.symm) hp

/-- Cutting a chain at the universal vertices yields one more block than
the number of cuts. Empty blocks are allowed. -/
private theorem cut {R : V → V → Prop} {d : ℕ} {p : List (Expanded V d)}
    (hc : p.IsChain (augment R d)) :
    ∃ (a : List (Bool × V)) (L : List (List (Bool × V))),
      L.length = (p.filterMap foldRight).length ∧
      (a :: L).flatten = p.filterMap foldLeft ∧
      (∀ l ∈ a :: L, l.IsChain (localEdge R)) ∧
      (∀ y t, a = y :: t → ∃ q, p = .inl y :: q) := by
  induction p with
  | nil =>
    refine ⟨[], [], rfl, rfl, ?_, ?_⟩
    · simp
    · simp
  | cons x p ih =>
    obtain ⟨a,L,hlen,he,hchain,hfront⟩ := ih hc.tail
    rcases x with x|u
    · refine ⟨x::a,L,?_,?_,?_,?_⟩
      · simpa [List.filterMap_cons, foldRight] using hlen
      · simp only [List.filterMap_cons, foldLeft, List.flatten_cons, List.cons_append] at he ⊢
        rw [he]
      · intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · cases a with
          | nil => simp
          | cons y t =>
            obtain ⟨q,rfl⟩ := hfront y t rfl
            exact List.IsChain.cons_cons (List.isChain_cons_cons.mp hc).1
              (hchain _ (List.mem_cons_self ..))
        · exact hchain _ (List.mem_cons_of_mem _ hl)
      · intro y t heq
        cases heq
        exact ⟨_,rfl⟩
    · refine ⟨[], a::L, ?_, ?_, ?_, ?_⟩
      · simp [hlen, foldRight]
      · simpa [List.filterMap_cons, foldLeft] using he
      · intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · simp
        · exact hchain l hl
      · simp

private def color : List (Bool × V) → Bool
  | [] => false
  | x::_ => x.1

private theorem same_color {R : V → V → Prop} {p : List (Bool × V)}
    (hc : p.IsChain (localEdge R)) {x} (hx : x ∈ p) : x.1 = color p := by
  induction p with
  | nil => simp at hx
  | cons y p ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    · have hc' := ih hc.tail hx
      cases p with
      | nil => simp at hx
      | cons z t => exact hc'.trans (List.isChain_cons_cons.mp hc).1.1.symm

private def chosen (b : Bool) (L : List (List (Bool × V))) :=
  L.filter fun p => color p == b

private theorem part_length (L : List (List (Bool × V))) :
    (chosen false L).length + (chosen true L).length = L.length := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    unfold chosen at *
    cases h : color l <;> simp [h] at ih ⊢ <;> omega

private theorem project {R : V → V → Prop} {L : List (List (Bool × V))}
    (hd : L.flatten.Nodup) (hc : ∀ l ∈ L, l.IsChain (localEdge R))
    (hall : ∀ y, y ∈ L.flatten) (b : Bool) {d : ℕ}
    (bound : (chosen b L).length ≤ d) : Cover R d := by
  let B := chosen b L
  let path : Fin B.length → List V := fun i => (B.get i).map Prod.snd
  have exists_mem (i : Fin B.length) : B.get i ∈ L ∧ color (B.get i) = b := by
    have h := List.mem_filter.mp (B.get_mem i)
    exact ⟨h.1, beq_iff_eq.mp h.2⟩
  have index {i : Fin B.length} {x : V} (hx : x ∈ path i) : (b,x) ∈ B.get i := by
    obtain ⟨⟨a,y⟩,hy,rfl⟩ := List.mem_map.mp hx
    have ha : a = b := (same_color (hc _ (exists_mem i).1) hy).trans (exists_mem i).2
    exact ha ▸ hy
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp hd
  refine ⟨B.length,bound,path,?_,?_⟩
  · intro i
    have h := hc _ (exists_mem i).1
    constructor
    · apply List.Nodup.map_on _ (hn _ (exists_mem i).1)
      exact fun x hx y hy hxy => Prod.ext ((same_color h hx).trans (same_color h hy).symm) hxy
    · exact (List.isChain_map Prod.snd).mpr (h.imp fun _ _ e => e.2)
  · intro x
    obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp (hall (b,x))
    have hcol : b = color l := same_color (hc _ hl) hx
    have hin : l ∈ B := List.mem_filter.mpr ⟨hl,beq_iff_eq.mpr hcol.symm⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hin
    refine ⟨i, List.mem_map.mpr ⟨(b,x),hx,rfl⟩, ?_⟩
    intro j hj
    have pairs : B.Pairwise List.Disjoint := hp.filter _
    have no := List.pairwise_iff_get.mp pairs
    rcases lt_trichotomy j i with h|h|h
    · exact (List.disjoint_left.mp (no j i h) (index hj) hx).elim
    · exact h
    · exact (List.disjoint_left.mp (no i j h) hx (index hj)).elim

theorem cover_of_traceable {R : V → V → Prop} {d : ℕ}
    (padded : Traceable (augment R d)) : Cover R d := by
  obtain ⟨p,hd,hc,ha⟩ := padded
  obtain ⟨a,L,hsize,he,hchain,_⟩ := cut hc
  have nod : (a::L).flatten.Nodup := he.symm ▸ keepLeft hd
  have has : ∀ x, x ∈ (a::L).flatten := by
    intro x
    rw [he]
    exact List.mem_filterMap.mpr ⟨.inl x,ha _,rfl⟩
  have size := (keepRight hd).length_le_card
  rw [Fintype.card_fin] at size
  have total := part_length (a::L)
  rw [List.length_cons] at total
  by_cases h : (chosen true (a::L)).length ≤ d
  · exact project nod hchain has true h
  · exact project nod hchain has false (by omega)

end Cut

theorem hamilton_implies_cover (h : HamiltonAssertion) : CoverAssertion := by
  intro X inst R hr d hout hin
  apply cover_of_traceable
  apply h _ _ (augment_refl hr d) (double_augment hr hout)
  rw [augment_flip]
  exact double_augment hr hin

theorem defect_one_of_double {R : V → V → Prop} (h : Double R) :
    DefectLE R 1 := by
  intro S
  by_cases hs : 2 ≤ S.card
  · exact (h S hs).trans (Nat.le_succ _)
  · omega

theorem cover_implies_hamilton (h : CoverAssertion) : HamiltonAssertion := by
  intro X inst R hr hout hin
  obtain ⟨k,hk,paths,hpath,hcov⟩ := h X R hr 1
    (defect_one_of_double hout) (defect_one_of_double hin)
  by_cases he : k = 0
  · subst k
    refine ⟨[], by simp, by simp, ?_⟩
    intro x
    obtain ⟨i,_⟩ := hcov x
    exact Fin.elim0 i
  · have heq : k = 1 := by omega
    subst k
    refine ⟨paths 0,(hpath _).1,(hpath _).2,?_⟩
    intro x
    obtain ⟨i,hi,_⟩ := hcov x
    rwa [Subsingleton.elim i 0] at hi

theorem hamilton_iff_cover : HamiltonAssertion ↔ CoverAssertion :=
  ⟨hamilton_implies_cover, cover_implies_hamilton⟩

end Repeated

#print axioms Repeated.hamilton_iff_cover
