import Repeated

/-!
# From a Hamilton problem of Gutin, Rafiey, Severini and Yeo to repeated neighbors

Conjecture 1.1 in https://arxiv.org/abs/math/0409228 (2006) asks for a
Hamilton cycle in every strong s-quadrangular digraph. Even its path
conclusion would suffice for the two-sided double Hall assertion here.
All universal Hamilton claims in this file are hypotheses or definitions.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
-/

namespace Repeated.Quadrangular

variable {V : Type} [Fintype V]

/-- The directed cut characterization of strong connectivity. -/
def Strong (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, ∀ y, D x y → y ∈ S) → ∀ y, y ∈ S

/-- Outgoing half of s-quadrangularity. Each member of the test set has
a different partner in it with a common out-neighbor. -/
def OutQuadrangular (D : V → V → Prop) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card →
    (∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ z, D x z ∧ D y z) →
    S.card ≤ (twice D S).card

def Cycle (D : V → V → Prop) : Prop :=
  ∃ p : List V, p.Nodup ∧ p.IsChain D ∧ (∀ x, x ∈ p) ∧
    ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ D y x

def Universal (goal : ∀ {X : Type}, (X → X → Prop) → Prop) : Prop :=
  ∀ (X : Type) [Fintype X] (D : X → X → Prop), 2 ≤ Fintype.card X →
    (∀ x, ¬ D x x) → Strong D → OutQuadrangular D → OutQuadrangular (flip D) → goal D

/-- The cycle conjecture, restricted to finite loopless digraphs of order ≥ 2. -/
def GRSY : Prop := Universal @Cycle

/-- A closed nonempty set of rows already contains every index. Otherwise
adjoining one outside row forces a repeated column outside the set. -/
theorem strong_of_double {R : V → V → Prop} (h : Double R) : Strong R := by
  classical
  intro S hs closed y
  by_contra hy
  have big : 2 ≤ (insert y S).card := by
    rw [Finset.card_insert_of_notMem hy]
    have := Finset.card_pos.mpr hs
    omega
  have sub : twice R (insert y S) ⊆ S := by
    intro z hz
    obtain ⟨a,ha,b,hb,ne,ra,rb⟩ := mem_twice.mp hz
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact closed b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm ne)) z rb
    · exact closed a ha z ra
  have lt := (h _ big).trans (Finset.card_le_card sub)
  rw [Finset.card_insert_of_notMem hy] at lt
  omega

/-- At the chosen side s use the whole matrix. At the other side use
only the fixed matching. The graph is loopless even when R is reflexive. -/
def lift (s : Bool) (R : V → V → Prop) (x y : Bool × V) : Prop :=
  y.1 = (!x.1) ∧ (if x.1 = s then R x.2 y.2 else x.2 = y.2)

omit [Fintype V] in
theorem flip_lift (R : V → V → Prop) :
    flip (lift false R) = lift true (flip R) := by
  funext x y
  apply propext
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩ <;> simp [lift, flip, eq_comm]

theorem strong_lift {R : V → V → Prop} (hr : ∀ x, R x x) (h : Strong R) :
    Strong (lift false R) := by
  classical
  intro S hs closed
  let T := Finset.univ.filter fun x : V => (false,x) ∈ S
  have mem (x : V) : x ∈ T ↔ (false,x) ∈ S := by simp [T]
  have back (x : V) (hx : (true,x) ∈ S) : (false,x) ∈ S :=
    closed _ hx _ (by simp [lift])
  have ht : T.Nonempty := by
    obtain ⟨⟨s,x⟩,hx⟩ := hs
    exact ⟨x, (mem x).mpr (by cases s; exact hx; exact back x hx)⟩
  have step (x : V) (hx : x ∈ T) (y : V) (r : R x y) : y ∈ T :=
    (mem y).mpr (back y (closed _ ((mem x).mp hx) _ (by simpa [lift] using r)))
  have all (x : V) := (mem x).mp (h T ht step x)
  rintro ⟨_|_,x⟩
  · exact all x
  · exact closed _ (all x) _ (by simpa [lift] using hr x)

private def side (s : Bool) : V ↪ Bool × V where
  toFun x := (s,x)
  inj' := fun _ _ h => congrArg Prod.snd h

theorem quad_lift (s : Bool) {R : V → V → Prop} (h : Double R) :
    OutQuadrangular (lift s R) := by
  classical
  intro S big pairs
  have src (x : Bool × V) (hx : x ∈ S) : x.1 = s := by
    obtain ⟨y,_,ne,z,hxz,hyz⟩ := pairs x hx
    have same : x.1 = y.1 := by
      have eq := hxz.1.symm.trans hyz.1
      simpa using eq
    by_contra other
    have a : x.2 = z.2 := by simpa [other] using hxz.2
    have b : y.2 = z.2 := by simpa [← same, other] using hyz.2
    exact ne (Prod.ext same (a.trans b.symm))
  let A := S.image Prod.snd
  have card : A.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((src x hx).trans (src y hy).symm) hxy
  have atSide (x : V) (hx : x ∈ A) : (s,x) ∈ S := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    simpa [← src z hz] using hz
  have sub : (twice R A).map (side (!s)) ⊆ twice (lift s R) S := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    change (!s,v) ∈ twice (lift s R) S
    obtain ⟨x,hx,y,hy,ne,rx,ry⟩ := mem_twice.mp hv
    exact mem_twice.mpr ⟨(s,x),atSide x hx,(s,y),atSide y hy,
      fun e => ne (congrArg Prod.snd e),⟨rfl,by simpa using rx⟩,⟨rfl,by simpa using ry⟩⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_map] at le
  rw [← card] at big ⊢
  exact (h A big).trans le

private def readRow : Bool × V → Option V
  | (false,x) => some x
  | (true,_) => none

omit [Fintype V] in
private theorem rows_chain {R : V → V → Prop} {p : List (Bool × V)}
    (hc : p.IsChain (lift false R)) : (p.filterMap readRow).IsChain R := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have rest := ih hc.tail
    rcases a with ⟨_|_,x⟩
    · cases t with
      | nil => simp [List.filterMap_cons, readRow]
      | cons b t =>
        obtain ⟨first,tail⟩ := List.isChain_cons_cons.mp hc
        rcases b with ⟨b,y⟩
        have hb : b = true := first.1
        subst b
        have r : R x y := by simpa [lift] using first
        cases t with
        | nil => simp [List.filterMap_cons, readRow]
        | cons c t =>
          have second := (List.isChain_cons_cons.mp tail).1
          have eq : c = (false,y) := Prod.ext second.1
            (by simpa [lift, eq_comm] using second.2)
          subst c
          simp only [List.filterMap_cons, readRow] at rest ⊢
          exact List.IsChain.cons_cons r rest
    · simpa [List.filterMap_cons, readRow] using rest

theorem project {R : V → V → Prop} (h : Traceable (lift false R)) : Traceable R := by
  obtain ⟨p,hp,hc,ha⟩ := h
  refine ⟨p.filterMap readRow, ?_, rows_chain hc, ?_⟩
  · exact List.Nodup.filterMap (by
      rintro ⟨_|_,a⟩ ⟨_|_,b⟩ x ha hb <;> simp [readRow] at ha hb ⊢
      exact ha.trans hb.symm) hp
  · intro x
    exact List.mem_filterMap.mpr ⟨(false,x),ha _,rfl⟩

theorem of_paths (h : Universal @Traceable) : HamiltonAssertion := by
  intro X inst R refl rows cols
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨[], by simp, by simp, fun x => isEmptyElim x⟩
  | inr some =>
    have size : 2 ≤ Fintype.card (Bool × X) := by
      rw [Fintype.card_prod, Fintype.card_bool]
      have := Fintype.card_pos (α := X)
      omega
    apply project
    refine h _ _ size ?_ (strong_lift refl (strong_of_double rows)) (quad_lift false rows) ?_
    · rintro ⟨_|_,x⟩ <;> simp [lift]
    · rw [flip_lift]
      exact quad_lift true cols

theorem of_grsy (h : GRSY) : HamiltonAssertion := by
  apply of_paths
  intro X inst D size loops strong out incoming
  obtain ⟨p,nod,chain,all,_⟩ := h X D size loops strong out incoming
  exact ⟨p,nod,chain,all⟩

end Repeated.Quadrangular

#print axioms Repeated.Quadrangular.of_grsy
