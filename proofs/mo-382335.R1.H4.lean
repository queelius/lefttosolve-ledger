import OMAReductions.R_mo_382335_R1
import Mathlib

-- Credit: @queelius

namespace OMA.Proof_mo_382335_R1_H4

open OMA.S_mo_382335

/-! ### Part A: `symCount` representation of `vertexTensorHom` and permutation invariance -/

private def evalPair (x y : Nat → Int) (bs : List Bool) (p : List Nat) : Int :=
  ((bs.zip p).map fun bp => spinorHom x y bp.2 bp.1).prod

private def symCount (x y : Nat → Int) : List Nat → Nat → Int
  | [], 0 => 1
  | [], _ + 1 => 0
  | a :: tl, 0 => ((tl.length + 1 : Nat) : Int) * x a * symCount x y tl 0
  | a :: tl, k + 1 =>
      ((k + 1 : Nat) : Int) * y a * symCount x y tl k +
      ((tl.length - k : Nat) : Int) * x a * symCount x y tl (k + 1)

private lemma list_sum_flatMap {α : Type} (l : List α) (g : α → List Int) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_sum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
    (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil =>
    induction l2 with
    | nil => simp
    | cons b bs ih2 => simp [ih2]
  | cons a as ih1 =>
    simp only [List.map_cons, List.sum_cons, ih1]
    clear ih1
    induction l2 with
    | nil => simp
    | cons b bs ih2 =>
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma evalPair_cons (x y : Nat → Int) (b : Bool) (bs : List Bool) (u : Nat) (p : List Nat) :
    evalPair x y (b :: bs) (u :: p) = spinorHom x y u b * evalPair x y bs p := by
  simp [evalPair]

private lemma sum_insertEverywhere (x y : Nat → Int) (a : Nat) :
    ∀ (bs : List Bool) (p : List Nat), bs.length = p.length + 1 →
      ((insertEverywhere a p).map (evalPair x y bs)).sum =
        ((List.finRange bs.length).map fun i =>
          spinorHom x y a (bs.get i) * evalPair x y (bs.eraseIdx i.1) p).sum
  | [], p, h => by simp at h
  | [b], [], _ => by
    simp [insertEverywhere, evalPair, List.finRange_succ, List.finRange_zero]
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h
  | b :: b' :: bs', u :: p', h => by
    have hlen : (b' :: bs').length = p'.length + 1 := by simpa using h
    have ih := sum_insertEverywhere x y a (b' :: bs') p' hlen
    simp only [insertEverywhere, List.map_cons, List.sum_cons, List.map_map]
    have hmap :
        (List.map (evalPair x y (b :: b' :: bs') ∘ fun x_1 => u :: x_1) (insertEverywhere a p')).sum =
        spinorHom x y u b * ((insertEverywhere a p').map (evalPair x y (b' :: bs'))).sum := by
      rw [← list_sum_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q _
      exact evalPair_cons x y b (b' :: bs') u q
    rw [hmap, ih, ← list_sum_mul_left]
    change _ = (List.map (fun i : Fin ((b' :: bs').length + 1) =>
      spinorHom x y a ((b :: b' :: bs').get i) * evalPair x y ((b :: b' :: bs').eraseIdx i.1) (u :: p'))
      (List.finRange ((b' :: bs').length + 1))).sum
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    apply congrArg₂ (· + ·)
    · simp [evalPair]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ]
      rw [evalPair_cons]
      ring

private lemma count_true_eraseIdx (bs : List Bool) (i : Fin bs.length) :
    (bs.eraseIdx i.1).count true =
      if bs.get i = true then bs.count true - 1 else bs.count true := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b tl ih =>
    cases i using Fin.cases with
    | zero =>
      cases b <;> simp
    | succ j =>
      have ihj := ih j
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, List.count_cons] at ihj ⊢
      cases hb : tl[j.1]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ihj ⊢
        rw [ihj]
      · simp only [hb, ↓reduceIte] at ihj ⊢
        have hpos : 0 < tl.count true := List.count_pos_iff.mpr (by
          rw [← hb]; exact List.getElem_mem j.2)
        cases b
        · simp [ihj]
        · simp [ihj]; omega

private lemma sum_finRange_bool (bs : List Bool) (cTrue cFalse : Int) :
    ((List.finRange bs.length).map fun i => if bs.get i then cTrue else cFalse).sum =
      ((bs.count true : Nat) : Int) * cTrue +
      (((bs.length - bs.count true : Nat) : Int)) * cFalse := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    change (List.map (fun i : Fin (tl.length + 1) => if (b :: tl).get i then cTrue else cFalse)
      (List.finRange (tl.length + 1))).sum = _
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have htail :
        (List.map ((fun i : Fin (tl.length + 1) => if (b :: tl).get i then cTrue else cFalse) ∘ Fin.succ)
          (List.finRange tl.length)).sum =
        ((tl.count true : Nat) : Int) * cTrue +
        (((tl.length - tl.count true : Nat) : Int)) * cFalse := by
      rw [← ih]
      rfl
    rw [htail]
    have hle : tl.count true ≤ tl.length := List.count_le_length
    cases b
    · simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Bool.false_eq_true,
        ↓reduceIte, List.count_cons, List.length_cons]
      have : tl.length + 1 - tl.count true = (tl.length - tl.count true) + 1 := by omega
      simp [this]; ring
    · simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, ↓reduceIte,
        List.count_cons, beq_self_eq_true, List.length_cons]
      have : tl.length + 1 - (tl.count true + 1) = tl.length - tl.count true := by omega
      simp [this]; ring

private lemma sum_perms_evalPair (x y : Nat → Int) :
    ∀ (l : List Nat) (bs : List Bool), bs.length = l.length →
      ((perms l).map (evalPair x y bs)).sum = symCount x y l (bs.count true)
  | [], bs, h => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero h
    subst hbs
    simp [perms, evalPair, symCount]
  | a :: tl, bs, h => by
    simp only [perms, List.map_flatMap, list_sum_flatMap]
    have h1 :
        ((perms tl).map fun p => ((insertEverywhere a p).map (evalPair x y bs)).sum).sum =
        ((perms tl).map fun p =>
          ((List.finRange bs.length).map fun i =>
            spinorHom x y a (bs.get i) * evalPair x y (bs.eraseIdx i.1) p).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro p hp
      have hplen : p.length = tl.length := by
        -- every p ∈ perms tl has p.length = tl.length
        have haux : ∀ (m : List Nat) (q : List Nat), q ∈ perms m → q.length = m.length := by
          intro m
          induction m with
          | nil => intro q hq; simp [perms] at hq; simp [hq]
          | cons z zs ihz =>
            intro q hq
            simp only [perms, List.mem_flatMap] at hq
            rcases hq with ⟨r, hr, hqr⟩
            have hins : ∀ (v : Nat) (s t : List Nat), t ∈ insertEverywhere v s → t.length = s.length + 1 := by
              intro v s
              induction s with
              | nil => intro t ht; simp [insertEverywhere] at ht; simp [ht]
              | cons w ws ihw =>
                intro t ht
                simp only [insertEverywhere, List.mem_cons, List.mem_map] at ht
                rcases ht with rfl | ⟨t', ht', rfl⟩
                · simp
                · simp [ihw t' ht']
            rw [hins z r q hqr, ihz r hr, List.length_cons]
        exact haux tl p hp
      exact sum_insertEverywhere x y a bs p (by rw [h, hplen, List.length_cons])
    rw [h1, list_sum_swap]
    have h2 :
        ((List.finRange bs.length).map fun i =>
          ((perms tl).map fun p => spinorHom x y a (bs.get i) * evalPair x y (bs.eraseIdx i.1) p).sum).sum =
        ((List.finRange bs.length).map fun i =>
          if bs.get i then y a * symCount x y tl (bs.count true - 1)
          else x a * symCount x y tl (bs.count true)).sum := by
      congr 1
      apply List.map_congr_left
      intro i _
      rw [list_sum_mul_left]
      have hlen_er : (bs.eraseIdx i.1).length = tl.length := by
        rw [List.length_eraseIdx_of_lt i.2, h, List.length_cons]; omega
      rw [sum_perms_evalPair x y tl (bs.eraseIdx i.1) hlen_er, count_true_eraseIdx bs i]
      cases bs.get i <;> simp [spinorHom]
    rw [h2, sum_finRange_bool]
    have hblen : bs.length = tl.length + 1 := by simpa using h
    rw [hblen]
    cases hc : bs.count true with
    | zero =>
      simp [symCount]; ring
    | succ k =>
      have hsub : tl.length + 1 - (k + 1) = tl.length - k := by omega
      simp only [symCount, hsub, Nat.add_sub_cancel]
      ring

private lemma symCount_swap (x y : Nat → Int) (a b : Nat) (tl : List Nat) (k : Nat) :
    symCount x y (a :: b :: tl) k = symCount x y (b :: a :: tl) k := by
  cases k with
  | zero => simp [symCount]; ring
  | succ k =>
    cases k with
    | zero => simp [symCount]; ring
    | succ k =>
      simp only [symCount, List.length_cons, Nat.succ_sub_succ_eq_sub]
      ring

private lemma symCount_perm (x y : Nat → Int) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    ∀ k : Nat, symCount x y l1 k = symCount x y l2 k := by
  induction hp with
  | nil => intro k; rfl
  | cons a hp ih =>
    intro k
    cases k with
    | zero => simp [symCount, hp.length_eq, ih 0]
    | succ k => simp [symCount, hp.length_eq, ih k, ih (k + 1)]
  | swap a b tl => intro k; exact symCount_swap x y b a tl k
  | trans _ _ ih1 ih2 => intro k; exact (ih1 k).trans (ih2 k)

private lemma symCount_map (x y : Nat → Int) (f : Nat → Nat) :
    ∀ (l : List Nat) (k : Nat),
      symCount x y (l.map f) k = symCount (fun v => x (f v)) (fun v => y (f v)) l k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | a :: tl, 0 => by simp [symCount, symCount_map x y f tl 0]
  | a :: tl, k + 1 => by simp [symCount, symCount_map x y f tl k, symCount_map x y f tl (k + 1)]

private lemma vertexTensorHom_eq_symCount (edges : List (Nat × Nat)) (x y : Nat → Int)
    (A : Nat → Nat → Bool) (v : Nat) :
    vertexTensorHom edges x y A v =
      symCount x y (neighbors edges v) (((neighbors edges v).map (A v)).count true) := by
  unfold vertexTensorHom
  dsimp only
  set nbrs := neighbors edges v
  have hmap :
      (perms nbrs).map (fun p => ((nbrs.zip p).map fun jp => spinorHom x y jp.2 (A v jp.1)).prod) =
      (perms nbrs).map (evalPair x y (nbrs.map (A v))) := by
    apply List.map_congr_left
    intro p _
    unfold evalPair
    congr 1
    have hzip : ∀ (l1 l2 : List Nat),
        ((l1.map (A v)).zip l2).map (fun bp => spinorHom x y bp.2 bp.1) =
        (l1.zip l2).map (fun jp => spinorHom x y jp.2 (A v jp.1)) := by
      intro l1
      induction l1 with
      | nil => intro l2; simp
      | cons a as ih =>
        intro l2
        cases l2 with
        | nil => simp
        | cons b bs => simp [ih]
    exact (hzip nbrs p).symm
  rw [hmap]
  exact sum_perms_evalPair x y nbrs (nbrs.map (A v)) (List.length_map _)

/-! ### Part B: `Fintype` half-edge assignment reformulation of `spinorIGHom` -/

private def ValidEdges : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: rest => i ≠ j ∧ (i, j) ∉ rest ∧ (j, i) ∉ rest ∧ ValidEdges rest

private lemma validEdges_of_isValidGraph {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) : ValidEdges edges := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  induction edges with
  | nil => trivial
  | cons e rest ih =>
    rcases e with ⟨i, j⟩
    rw [List.nodup_cons] at hnodup
    refine ⟨(hbounds (i, j) (by simp)).2.2, hnodup.1, ?_, ?_⟩
    · intro hmem
      exact hnoopp (i, j) (by simp) (List.mem_cons_of_mem _ hmem)
    · apply ih hnodup.2
      · intro e' he'; exact hbounds e' (List.mem_cons_of_mem _ he')
      · intro e' he' hopp
        exact hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)

private def toAssign (edges : List (Nat × Nat))
    (g : { e : Nat × Nat // e ∈ edges } → Bool × Bool) : Nat → Nat → Bool :=
  fun u v =>
    if h1 : (u, v) ∈ edges then (g ⟨(u, v), h1⟩).1
    else if h2 : (v, u) ∈ edges then (g ⟨(v, u), h2⟩).2
    else false

private lemma toAssign_edge {edges : List (Nat × Nat)} (hv : ValidEdges edges)
    (g : { e // e ∈ edges } → Bool × Bool) (e : { e // e ∈ edges }) :
    toAssign edges g e.1.1 e.1.2 = (g e).1 ∧ toAssign edges g e.1.2 e.1.1 = (g e).2 := by
  have hnoopp : ∀ x ∈ edges, (x.2, x.1) ∉ edges := by
    clear g e
    induction edges with
    | nil => intro x hx; cases hx
    | cons p rest ih =>
      rcases p with ⟨i, j⟩
      rcases hv with ⟨hij, h1, h2, hrest⟩
      intro x hx hopp
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hopp with h | h
        · exact hij (Prod.mk.inj h).1.symm
        · exact h2 h
      · rcases List.mem_cons.mp hopp with h | h
        · have : x = (j, i) := by cases x; simp_all
          rw [this] at hx'
          exact h2 hx'
        · exact ih hrest x hx' h
  rcases e with ⟨⟨u, v⟩, he⟩
  constructor
  · simp [toAssign, he]
  · have hvu : (v, u) ∉ edges := hnoopp (u, v) he
    simp [toAssign, hvu, he]

private lemma sum_allEdgeAssignments_eq_fintype :
    ∀ (edges : List (Nat × Nat)), ValidEdges edges →
    ∀ (φ : (Nat → Nat → Bool) → Int),
      (∀ A B, (∀ e ∈ edges, A e.1 e.2 = B e.1 e.2 ∧ A e.2 e.1 = B e.2 e.1) → φ A = φ B) →
      ((allEdgeAssignments edges).map φ).sum =
        ∑ g : { e // e ∈ edges } → Bool × Bool, φ (toAssign edges g)
  | [], _, φ, hdep => by
    have huniq : Unique ({ e : Nat × Nat // e ∈ ([] : List (Nat × Nat)) } → Bool × Bool) :=
      ⟨⟨fun x => False.elim (by cases x.2)⟩, fun f => funext fun x => False.elim (by cases x.2)⟩
    simp only [allEdgeAssignments, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Fintype.sum_unique]
    exact hdep _ _ (fun e he => by cases he)
  | (i, j) :: rest, ⟨hij, h1, h2, hrest⟩, φ, hdep => by
    set e0 : { e : Nat × Nat // e ∈ (i, j) :: rest } := ⟨(i, j), by simp⟩
    let upd (A : Nat → Nat → Bool) (ab : Bool × Bool) : Nat → Nat → Bool :=
      fun u v => if u == i && v == j then ab.1 else if u == j && v == i then ab.2 else A u v
    have hupd_ij : ∀ A ab, upd A ab i j = ab.1 := fun A ab => by simp [upd]
    have hupd_ji : ∀ A ab, upd A ab j i = ab.2 := fun A ab => by
      simp [upd, hij.symm]
    have hupd_rest : ∀ A ab, ∀ e ∈ rest, upd A ab e.1 e.2 = A e.1 e.2 ∧ upd A ab e.2 e.1 = A e.2 e.1 := by
      intro A ab e he
      have ne1 : (e.1 == i && e.2 == j) = false := by
        by_contra h
        have h' : e.1 = i ∧ e.2 = j := by simpa using h
        have heq : e = (i, j) := Prod.ext h'.1 h'.2
        exact h1 (heq ▸ he)
      have ne2 : (e.1 == j && e.2 == i) = false := by
        by_contra h
        have h' : e.1 = j ∧ e.2 = i := by simpa using h
        have heq : e = (j, i) := Prod.ext h'.1 h'.2
        exact h2 (heq ▸ he)
      have ne3 : (e.2 == i && e.1 == j) = false := by
        by_contra h
        have h' : e.2 = i ∧ e.1 = j := by simpa using h
        have heq : e = (j, i) := Prod.ext h'.2 h'.1
        exact h2 (heq ▸ he)
      have ne4 : (e.2 == j && e.1 == i) = false := by
        by_contra h
        have h' : e.2 = j ∧ e.1 = i := by simpa using h
        have heq : e = (i, j) := Prod.ext h'.2 h'.1
        exact h1 (heq ▸ he)
      exact ⟨by simp only [upd, ne1, ne2, Bool.false_eq_true, ↓reduceIte],
             by simp only [upd, ne3, ne4, Bool.false_eq_true, ↓reduceIte]⟩
    -- Rewrite LHS as sum over ab : Bool × Bool of sum over rest
    have hlhs :
        ((allEdgeAssignments ((i, j) :: rest)).map φ).sum =
        ∑ ab : Bool × Bool, ((allEdgeAssignments rest).map fun A => φ (upd A ab)).sum := by
      simp only [allEdgeAssignments, List.map_flatMap, list_sum_flatMap, List.map_map]
      have h4 : ∀ A,
          (([(false, false), (false, true), (true, false), (true, true)].map fun ab =>
            φ (upd A ab))).sum =
          ∑ ab : Bool × Bool, φ (upd A ab) := by
        intro A
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        ring
      have hswap :
          ((allEdgeAssignments rest).map fun A =>
            (([(false, false), (false, true), (true, false), (true, true)].map fun ab =>
              φ (upd A ab))).sum).sum =
          ∑ ab : Bool × Bool, ((allEdgeAssignments rest).map fun A => φ (upd A ab)).sum := by
        trans ((allEdgeAssignments rest).map fun A => ∑ ab : Bool × Bool, φ (upd A ab)).sum
        · congr 1
          apply List.map_congr_left
          intro A _
          exact h4 A
        · have hcomm : ∀ (l : List (Nat → Nat → Bool)) (F : (Nat → Nat → Bool) → Bool × Bool → Int),
              (l.map fun A => ∑ ab : Bool × Bool, F A ab).sum =
              ∑ ab : Bool × Bool, (l.map fun A => F A ab).sum := by
            intro l F
            induction l with
            | nil => simp
            | cons a as ihl => simp [ihl, Finset.sum_add_distrib]
          exact hcomm _ _
      exact hswap
    rw [hlhs]
    -- Apply IH for each ab
    have hih : ∀ ab : Bool × Bool,
        ((allEdgeAssignments rest).map fun A => φ (upd A ab)).sum =
        ∑ g : { e // e ∈ rest } → Bool × Bool, φ (upd (toAssign rest g) ab) := by
      intro ab
      apply sum_allEdgeAssignments_eq_fintype rest hrest (fun A => φ (upd A ab))
      intro A B hAB
      apply hdep
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp [hupd_ij, hupd_ji]
      · rw [(hupd_rest A ab e he').1, (hupd_rest A ab e he').2,
            (hupd_rest B ab e he').1, (hupd_rest B ab e he').2]
        exact hAB e he'
    simp_rw [hih]
    -- Equivalence between (Bool × Bool) × ({e // e ∈ rest} → Bool × Bool) and ({e // e ∈ (i,j)::rest} → Bool × Bool)
    let splitEquiv :
        (Bool × Bool) × ({ e // e ∈ rest } → Bool × Bool) ≃
        ({ e // e ∈ (i, j) :: rest } → Bool × Bool) :=
      { toFun := fun ⟨ab, g⟩ ⟨e, he⟩ =>
          if h : e = (i, j) then ab
          else g ⟨e, (List.mem_cons.mp he).resolve_left h⟩
        invFun := fun G => (G e0, fun ⟨e, he⟩ => G ⟨e, List.mem_cons_of_mem _ he⟩)
        left_inv := fun ⟨ab, g⟩ => by
          ext
          · simp [e0]
          · simp [e0]
          · rename_i e
            have hne : e.1 ≠ (i, j) := fun h => h1 (h ▸ e.2)
            simp [hne]
          · rename_i e
            have hne : e.1 ≠ (i, j) := fun h => h1 (h ▸ e.2)
            simp [hne]
        right_inv := fun G => by
          funext ⟨e, he⟩
          by_cases h : e = (i, j)
          · subst h; simp [e0]
          · simp [h] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv splitEquiv _ _ ?_
    intro ⟨ab, g⟩
    apply hdep
    intro e he
    have hvcons : ValidEdges ((i, j) :: rest) := ⟨hij, h1, h2, hrest⟩
    have hta := toAssign_edge hvcons (splitEquiv (ab, g)) ⟨e, he⟩
    rw [hta.1, hta.2]
    rcases List.mem_cons.mp he with rfl | he'
    · simp [hupd_ij, hupd_ji, splitEquiv]
    · have hne : e ≠ (i, j) := fun h => h1 (h ▸ he')
      have htar := toAssign_edge hrest g ⟨e, he'⟩
      rw [(hupd_rest _ ab e he').1, (hupd_rest _ ab e he').2, htar.1, htar.2]
      simp [splitEquiv, hne]

/-! ### Part C: Neighbors and dependence lemmas -/

private lemma mem_neighbors_iff {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) {v u : Nat} :
    u ∈ neighbors edges v ↔ (v, u) ∈ edges ∨ (u, v) ∈ edges := by
  unfold neighbors
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, hres⟩
    by_cases h1 : a == v
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hres
      have ha : a = v := beq_iff_eq.mp h1
      subst ha hres
      exact Or.inl he
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases h2 : b == v
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hres
        have hb : b = v := beq_iff_eq.mp h2
        subst hb hres
        exact Or.inr he
      · simp [h2] at hres
  · rintro (he | he)
    · refine ⟨(v, u), he, ?_⟩
      simp
    · refine ⟨(u, v), he, ?_⟩
      have hne : u ≠ v := (hv.2.1 (u, v) he).2.2
      have h1 : (u == v) = false := beq_false_of_ne hne
      simp [h1]

private lemma nodup_neighbors {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (v : Nat) : (neighbors edges v).Nodup := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  unfold neighbors
  induction edges with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rw [List.nodup_cons] at hnodup
    have ih' : (List.filterMap (fun e : Nat × Nat =>
        if (e.1 == v) = true then some e.2 else if (e.2 == v) = true then some e.1 else none) rest).Nodup := by
      apply ih hnodup.2
      · intro e' he'; exact hbounds e' (List.mem_cons_of_mem _ he')
      · intro e' he' hopp; exact hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)
    simp only [List.filterMap_cons]
    cases h1 : (a == v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (b == v)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'
      · simp only [↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hmem
        have hb : b = v := beq_iff_eq.mp h2
        subst b
        have hrest_v : isValidGraph n rest :=
          ⟨hnodup.2, fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'),
           fun e' he' hopp => hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)⟩
        have := (mem_neighbors_iff hrest_v).mp hmem
        rcases this with h | h
        · exact hnoopp (a, v) (by simp) (List.mem_cons_of_mem _ h)
        · exact hnodup.1 h
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      have ha : a = v := beq_iff_eq.mp h1
      subst a
      have hrest_v : isValidGraph n rest :=
        ⟨hnodup.2, fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'),
         fun e' he' hopp => hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)⟩
      have := (mem_neighbors_iff hrest_v).mp hmem
      rcases this with h | h
      · exact hnodup.1 h
      · exact hnoopp (v, b) (by simp) (List.mem_cons_of_mem _ h)

private lemma spinorTerm_congr {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (x y : Nat → Int) (A B : Nat → Nat → Bool)
    (hAB : ∀ e ∈ edges, A e.1 e.2 = B e.1 e.2 ∧ A e.2 e.1 = B e.2 e.1) :
    omegaProd edges A * fullTensorHom n edges x y A =
    omegaProd edges B * fullTensorHom n edges x y B := by
  congr 1
  · unfold omegaProd
    congr 1
    apply List.map_congr_left
    intro e he
    rw [(hAB e he).1, (hAB e he).2]
  · unfold fullTensorHom
    congr 1
    apply List.map_congr_left
    intro v _
    rw [vertexTensorHom_eq_symCount, vertexTensorHom_eq_symCount]
    congr 2
    apply List.map_congr_left
    intro u hu
    rcases (mem_neighbors_iff hv).mp hu with h | h
    · exact (hAB (v, u) h).1
    · exact (hAB (u, v) h).2

private lemma spinorIGHom_eq_fintype {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (x y : Nat → Int) :
    spinorIGHom n edges x y =
      ∑ g : { e // e ∈ edges } → Bool × Bool,
        omegaProd edges (toAssign edges g) * fullTensorHom n edges x y (toAssign edges g) :=
  sum_allEdgeAssignments_eq_fintype edges (validEdges_of_isValidGraph hv) _
    (spinorTerm_congr hv x y)

/-! ### Part D: Graph automorphism covariance (`H3` Part 1) -/

private lemma omegaForm_swap (a b : Bool) : omegaForm b a = -omegaForm a b := by
  cases a <;> cases b <;> rfl

private lemma omegaProd_eq_fintype {edges : List (Nat × Nat)} (hnodup : edges.Nodup)
    (A : Nat → Nat → Bool) :
    omegaProd edges A =
      ∏ e : { e // e ∈ edges }, omegaForm (A e.1.1 e.1.2) (A e.1.2 e.1.1) := by
  unfold omegaProd
  have h1 : (edges.map fun e => omegaForm (A e.1 e.2) (A e.2 e.1)).prod =
      ∏ e ∈ edges.toFinset, omegaForm (A e.1 e.2) (A e.2 e.1) := by
    rw [List.prod_toFinset _ hnodup]
  rw [h1, ← Finset.prod_coe_sort (edges.toFinset)]
  let eqv : { e : Nat × Nat // e ∈ edges.toFinset } ≃ { e : Nat × Nat // e ∈ edges } :=
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)

theorem spinorIGHom_auto (n : Nat) (edges : List (Nat × Nat)) (σ σInv : Nat → Nat)
    (hv : isValidGraph n edges) (hauto : isGraphAuto n edges σ σInv) (x y : Nat → Int) :
    spinorIGHom n edges (fun v => x (σ v)) (fun v => y (σ v)) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIGHom n edges x y := by
  rw [spinorIGHom_eq_fintype hv, spinorIGHom_eq_fintype hv, Finset.mul_sum]
  have hve := validEdges_of_isValidGraph hv
  -- Induced edge bijection on {e // e ∈ edges}
  have hedge_img : ∀ e : { e // e ∈ edges },
      (σ e.1.1, σ e.1.2) ∈ edges ∨ (σ e.1.2, σ e.1.1) ∈ edges := by
    intro ⟨⟨i, j⟩, he⟩
    have hb := hv.2.1 (i, j) he
    exact (hauto.2 i j hb.1 hb.2.1).mp (Or.inl he)
  have hedge_pre : ∀ e : { e // e ∈ edges },
      (σInv e.1.1, σInv e.1.2) ∈ edges ∨ (σInv e.1.2, σInv e.1.1) ∈ edges := by
    intro ⟨⟨i, j⟩, he⟩
    have hb := hv.2.1 (i, j) he
    have hi := hauto.1 i hb.1
    have hj := hauto.1 j hb.2.1
    have := (hauto.2 (σInv i) (σInv j) hi.2.1 hj.2.1).mpr
    rw [hi.2.2.2, hj.2.2.2] at this
    exact this (Or.inl he)
  let edgeMap : { e // e ∈ edges } → { e // e ∈ edges } := fun e =>
    if h1 : (σ e.1.1, σ e.1.2) ∈ edges then ⟨(σ e.1.1, σ e.1.2), h1⟩
    else ⟨(σ e.1.2, σ e.1.1), (hedge_img e).resolve_left h1⟩
  let edgeInv : { e // e ∈ edges } → { e // e ∈ edges } := fun e =>
    if h1 : (σInv e.1.1, σInv e.1.2) ∈ edges then ⟨(σInv e.1.1, σInv e.1.2), h1⟩
    else ⟨(σInv e.1.2, σInv e.1.1), (hedge_pre e).resolve_left h1⟩
  let edgeEquiv : { e // e ∈ edges } ≃ { e // e ∈ edges } :=
    { toFun := edgeMap
      invFun := edgeInv
      left_inv := fun ⟨⟨i, j⟩, he⟩ => by
        have hb := hv.2.1 (i, j) he
        have hi := hauto.1 i hb.1
        have hj := hauto.1 j hb.2.1
        apply Subtype.ext
        dsimp only [edgeMap, edgeInv]
        split_ifs with h1 h2 h3
        · simp [hi.2.2.1, hj.2.2.1]
        · exfalso; apply h2; simpa [hi.2.2.1, hj.2.2.1] using he
        · exfalso
          have : (j, i) ∈ edges := by simpa [hi.2.2.1, hj.2.2.1] using h3
          exact hv.2.2 (i, j) he this
        · simp [hi.2.2.1, hj.2.2.1]
      right_inv := fun ⟨⟨i, j⟩, he⟩ => by
        have hb := hv.2.1 (i, j) he
        have hi := hauto.1 i hb.1
        have hj := hauto.1 j hb.2.1
        apply Subtype.ext
        dsimp only [edgeMap, edgeInv]
        split_ifs with h1 h2 h3
        · simp [hi.2.2.2, hj.2.2.2]
        · exfalso; apply h2; simpa [hi.2.2.2, hj.2.2.2] using he
        · exfalso
          have : (j, i) ∈ edges := by simpa [hi.2.2.2, hj.2.2.2] using h3
          exact hv.2.2 (i, j) he this
        · simp [hi.2.2.2, hj.2.2.2] }
  let isRev (e : { e // e ∈ edges }) : Bool := edges.contains (σ e.1.2, σ e.1.1)
  have hisRev_iff : ∀ e : { e // e ∈ edges }, isRev e = true ↔ (σ e.1.1, σ e.1.2) ∉ edges := by
    intro e
    simp only [isRev, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hrev hfwd
      exact hv.2.2 (σ e.1.1, σ e.1.2) hfwd hrev
    · intro hnotfwd
      exact (hedge_img e).resolve_left hnotfwd
  -- Induced bijection on assignments g ↦ g'
  let flipIf (b : Bool) (ab : Bool × Bool) : Bool × Bool := if b then ab.swap else ab
  have hflip_inv : ∀ b ab, flipIf b (flipIf b ab) = ab := by
    intro b ⟨a, c⟩; cases b <;> rfl
  let assignEquiv : ({ e // e ∈ edges } → Bool × Bool) ≃ ({ e // e ∈ edges } → Bool × Bool) :=
    { toFun := fun g e' => flipIf (isRev (edgeEquiv.symm e')) (g (edgeEquiv.symm e'))
      invFun := fun g' e => flipIf (isRev e) (g' (edgeEquiv e))
      left_inv := fun g => by
        funext e
        simp [hflip_inv]
      right_inv := fun g' => by
        funext e'
        simp [hflip_inv] }
  refine Fintype.sum_equiv assignEquiv _ _ ?_
  intro g
  set g' := assignEquiv g
  -- Key agreement: for every u, v with (u,v) ∈ edges ∨ (v,u) ∈ edges,
  -- toAssign edges g' (σ u) (σ v) = toAssign edges g u v
  have hA_eq : ∀ u v, (u, v) ∈ edges ∨ (v, u) ∈ edges →
      toAssign edges g' (σ u) (σ v) = toAssign edges g u v := by
    intro u v huv
    rcases huv with h | h
    · set e : { e // e ∈ edges } := ⟨(u, v), h⟩
      have hg := (toAssign_edge hve g e).1
      have hg' : g' (edgeEquiv e) = flipIf (isRev e) (g e) := by
        simp [g', assignEquiv]
      by_cases hfwd : (σ u, σ v) ∈ edges
      · have heq : edgeEquiv e = ⟨(σ u, σ v), hfwd⟩ := by
          apply Subtype.ext; simp [edgeEquiv, edgeMap, e, hfwd]
        have hrev : isRev e = false := by
          cases hr : isRev e
          · rfl
          · exfalso; exact (hisRev_iff e).mp hr hfwd
        have h1 := (toAssign_edge hve g' (edgeEquiv e)).1
        rw [heq] at h1
        rw [h1, ← heq, hg', hrev, hg]
        rfl
      · have hrev_mem : (σ v, σ u) ∈ edges := (hedge_img e).resolve_left hfwd
        have heq : edgeEquiv e = ⟨(σ v, σ u), hrev_mem⟩ := by
          apply Subtype.ext; simp [edgeEquiv, edgeMap, e, hfwd]
        have hrev : isRev e = true := (hisRev_iff e).mpr hfwd
        have h2 := (toAssign_edge hve g' (edgeEquiv e)).2
        rw [heq] at h2
        rw [h2, ← heq, hg', hrev, hg]
        rfl
    · set e : { e // e ∈ edges } := ⟨(v, u), h⟩
      have hg := (toAssign_edge hve g e).2
      have hg' : g' (edgeEquiv e) = flipIf (isRev e) (g e) := by
        simp [g', assignEquiv]
      by_cases hfwd : (σ v, σ u) ∈ edges
      · have heq : edgeEquiv e = ⟨(σ v, σ u), hfwd⟩ := by
          apply Subtype.ext; simp [edgeEquiv, edgeMap, e, hfwd]
        have hrev : isRev e = false := by
          cases hr : isRev e
          · rfl
          · exfalso; exact (hisRev_iff e).mp hr hfwd
        have h2 := (toAssign_edge hve g' (edgeEquiv e)).2
        rw [heq] at h2
        rw [h2, ← heq, hg', hrev, hg]
        rfl
      · have hrev_mem : (σ u, σ v) ∈ edges := (hedge_img e).resolve_left hfwd
        have heq : edgeEquiv e = ⟨(σ u, σ v), hrev_mem⟩ := by
          apply Subtype.ext; simp [edgeEquiv, edgeMap, e, hfwd]
        have hrev : isRev e = true := (hisRev_iff e).mpr hfwd
        have h1 := (toAssign_edge hve g' (edgeEquiv e)).1
        rw [heq] at h1
        rw [h1, ← heq, hg', hrev, hg]
        rfl
  -- Step 1: fullTensorHom equality
  have hfull : fullTensorHom n edges (fun v => x (σ v)) (fun v => y (σ v)) (toAssign edges g) =
      fullTensorHom n edges x y (toAssign edges g') := by
    unfold fullTensorHom
    have hrange_perm : ((List.range n).map σ).Perm (List.range n) := by
      rw [List.perm_ext_iff_of_nodup]
      · intro w
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨v, hv', rfl⟩; exact (hauto.1 v hv').1
        · intro hw; exact ⟨σInv w, (hauto.1 w hw).2.1, (hauto.1 w hw).2.2.2⟩
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro u hu v hv' heq
        have hu' := List.mem_range.mp hu
        have hv'' := List.mem_range.mp hv'
        have := congrArg σInv heq
        rwa [(hauto.1 u hu').2.2.1, (hauto.1 v hv'').2.2.1] at this
      · exact List.nodup_range
    have hvtx : ∀ v ∈ List.range n,
        vertexTensorHom edges (fun v => x (σ v)) (fun v => y (σ v)) (toAssign edges g) v =
        vertexTensorHom edges x y (toAssign edges g') (σ v) := by
      intro v hv_mem
      have hv_lt : v < n := List.mem_range.mp hv_mem
      rw [vertexTensorHom_eq_symCount, vertexTensorHom_eq_symCount]
      have hnbr_perm : ((neighbors edges v).map σ).Perm (neighbors edges (σ v)) := by
        rw [List.perm_ext_iff_of_nodup]
        · intro w
          simp only [List.mem_map]
          rw [mem_neighbors_iff hv]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hu_e := (mem_neighbors_iff hv).mp hu
            have hu_lt : u < n := by
              rcases hu_e with h | h
              · exact (hv.2.1 (v, u) h).2.1
              · exact (hv.2.1 (u, v) h).1
            exact (hauto.2 v u hv_lt hu_lt).mp hu_e
          · intro hw_e
            have hw_lt : w < n := by
              rcases hw_e with h | h
              · exact (hv.2.1 (σ v, w) h).2.1
              · exact (hv.2.1 (w, σ v) h).1
            refine ⟨σInv w, ?_, (hauto.1 w hw_lt).2.2.2⟩
            rw [mem_neighbors_iff hv]
            have h' := (hauto.2 v (σInv w) hv_lt (hauto.1 w hw_lt).2.1).mpr
            rw [(hauto.1 w hw_lt).2.2.2] at h'
            exact h' hw_e
        · rw [List.nodup_map_iff_inj_on (nodup_neighbors hv v)]
          intro u1 hu1 u2 hu2 heq
          have hu1_lt : u1 < n := by
            rcases (mem_neighbors_iff hv).mp hu1 with h | h
            · exact (hv.2.1 (v, u1) h).2.1
            · exact (hv.2.1 (u1, v) h).1
          have hu2_lt : u2 < n := by
            rcases (mem_neighbors_iff hv).mp hu2 with h | h
            · exact (hv.2.1 (v, u2) h).2.1
            · exact (hv.2.1 (u2, v) h).1
          have := congrArg σInv heq
          rwa [(hauto.1 u1 hu1_lt).2.2.1, (hauto.1 u2 hu2_lt).2.2.1] at this
        · exact nodup_neighbors hv (σ v)
      have hcnt :
          ((neighbors edges v).map (toAssign edges g v)).count true =
          ((neighbors edges (σ v)).map (toAssign edges g' (σ v))).count true := by
        rw [← (hnbr_perm.map (toAssign edges g' (σ v))).count_eq]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro u hu
        exact (hA_eq v u ((mem_neighbors_iff hv).mp hu)).symm
      rw [hcnt, ← symCount_map x y σ (neighbors edges v)]
      exact symCount_perm x y hnbr_perm _
    have hmap_eq :
        (List.range n).map (vertexTensorHom edges (fun v => x (σ v)) (fun v => y (σ v)) (toAssign edges g)) =
        ((List.range n).map σ).map (vertexTensorHom edges x y (toAssign edges g')) := by
      rw [List.map_map]
      exact List.map_congr_left hvtx
    rw [hmap_eq]
    exact (hrange_perm.map _).prod_eq
  -- Step 2: omegaProd sign equality
  have homega : omegaProd edges (toAssign edges g) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * omegaProd edges (toAssign edges g') := by
    rw [omegaProd_eq_fintype hv.1, omegaProd_eq_fintype hv.1]
    have hprod_eq :
        ∏ e : { e // e ∈ edges }, omegaForm (toAssign edges g e.1.1 e.1.2) (toAssign edges g e.1.2 e.1.1) =
        ∏ e : { e // e ∈ edges },
          (if isRev e then (-1 : Int) else 1) *
            omegaForm (toAssign edges g' (edgeEquiv e).1.1 (edgeEquiv e).1.2)
                      (toAssign edges g' (edgeEquiv e).1.2 (edgeEquiv e).1.1) := by
      apply Finset.prod_congr rfl
      intro e _
      have h1 := (toAssign_edge hve g e).1
      have h2 := (toAssign_edge hve g e).2
      have h1' := (toAssign_edge hve g' (edgeEquiv e)).1
      have h2' := (toAssign_edge hve g' (edgeEquiv e)).2
      have hg' : g' (edgeEquiv e) = flipIf (isRev e) (g e) := by simp [g', assignEquiv]
      rw [h1, h2, h1', h2', hg']
      cases isRev e
      · simp [flipIf]
      · simp only [flipIf, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
        rw [omegaForm_swap]
        ring
    rw [hprod_eq, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      -- card of {e | isRev e = true} = reversedEdgesCount edges σ
      unfold reversedEdgesCount
      have hcard :
          (Finset.univ.filter fun e : { e // e ∈ edges } => isRev e = true).card =
          (edges.filter fun e => edges.contains (σ e.2, σ e.1)).length := by
        rw [← List.toFinset_card_of_nodup (hv.1.filter _)]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp only [List.mem_toFinset, List.mem_filter]
          exact ⟨e.2, he⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro e he
          simp only [List.mem_toFinset, List.mem_filter] at he
          exact ⟨⟨e, he.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRev]; exact he.2, rfl⟩
      exact hcard
    · exact Fintype.prod_equiv edgeEquiv _ _ (fun _ => rfl)
  rw [hfull, homega]
  ring

/-! ### Part E: Complete graph `K_n` validity, transposition reversal count, alternating & vanishing (`H4`) -/

private lemma mem_completeEdges_iff (n : Nat) (e : Nat × Nat) :
    e ∈ completeEdges n ↔ e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := by
  unfold completeEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, ⟨j, ⟨hj, hij⟩, rfl⟩⟩
    exact ⟨hi, hj, hij⟩
  · rintro ⟨h1, h2, h12⟩
    exact ⟨e.1, h1, ⟨e.2, ⟨h2, h12⟩, by cases e; rfl⟩⟩

theorem completeEdges_valid (n : Nat) : isValidGraph n (completeEdges n) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold completeEdges
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      apply (List.nodup_range.filter _).map
      intro a b h
      exact (Prod.mk.inj h).2
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i _ j _ hij e he1 he2
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he1 he2
      rcases he1 with ⟨a, _, rfl⟩
      rcases he2 with ⟨b, _, hb⟩
      exact hij (Prod.mk.inj hb).1.symm
  · intro e he
    have h := (mem_completeEdges_iff n e).mp he
    exact ⟨h.1, h.2.1, Nat.ne_of_lt h.2.2⟩
  · intro e he hopp
    have h1 := (mem_completeEdges_iff n e).mp he
    have h2 := (mem_completeEdges_iff n (e.2, e.1)).mp hopp
    omega

private lemma swapVert_lt (n u v k : Nat) (hu : u < n) (hv : v < n) (hk : k < n) :
    swapVert u v k < n := by
  unfold swapVert
  split_ifs <;> assumption

private lemma swapVert_invol (u v k : Nat) : swapVert u v (swapVert u v k) = k := by
  unfold swapVert
  by_cases h1 : k = u
  · subst h1
    by_cases huv : k = v
    · subst huv; simp
    · simp [beq_false_of_ne (Ne.symm huv)]
  · by_cases h2 : k = v
    · subst h2
      simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

private lemma swapVert_ne (u v i j : Nat) (hij : i ≠ j) :
    swapVert u v i ≠ swapVert u v j := by
  intro h
  have := congrArg (swapVert u v) h
  rw [swapVert_invol, swapVert_invol] at this
  exact hij this

private lemma swapVert_auto (n u v : Nat) (huv : u < v) (hvn : v < n) :
    isGraphAuto n (completeEdges n) (swapVert u v) (swapVert u v) := by
  have hun : u < n := by omega
  refine ⟨?_, ?_⟩
  · intro k hk
    exact ⟨swapVert_lt n u v k hun hvn hk, swapVert_lt n u v k hun hvn hk,
      swapVert_invol u v k, swapVert_invol u v k⟩
  · intro i j hi hj
    rw [mem_completeEdges_iff, mem_completeEdges_iff, mem_completeEdges_iff, mem_completeEdges_iff]
    have hsi := swapVert_lt n u v i hun hvn hi
    have hsj := swapVert_lt n u v j hun hvn hj
    constructor
    · rintro (⟨_, _, hlt⟩ | ⟨_, _, hlt⟩)
      · have hne := swapVert_ne u v i j (Nat.ne_of_lt hlt)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hsi, hsj, h⟩
        · exact Or.inr ⟨hsj, hsi, h⟩
      · have hne := swapVert_ne u v j i (Nat.ne_of_lt hlt)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hsj, hsi, h⟩
        · exact Or.inl ⟨hsi, hsj, h⟩
    · rintro (⟨_, _, hlt⟩ | ⟨_, _, hlt⟩)
      · have hne : i ≠ j := fun h => Nat.ne_of_lt hlt (congrArg (swapVert u v) h)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hi, hj, h⟩
        · exact Or.inr ⟨hj, hi, h⟩
      · have hne : i ≠ j := fun h => Nat.ne_of_lt hlt (congrArg (swapVert u v) h).symm
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hi, hj, h⟩
        · exact Or.inr ⟨hj, hi, h⟩

theorem reversedEdgesCount_swapVert (n u v : Nat) (huv : u < v) (hvn : v < n) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 := by
  have hun : u < n := by omega
  have hv := completeEdges_valid n
  unfold reversedEdgesCount
  rw [← List.toFinset_card_of_nodup (hv.1.filter _)]
  -- Explicit Finset of reversed edges: {(u, v)} ∪ {(u, w) | u < w < v} ∪ {(w, v) | u < w < v}
  let mid : Finset Nat := Finset.Ioo u v
  let S1 : Finset (Nat × Nat) := {(u, v)}
  let S2 : Finset (Nat × Nat) := mid.image (fun w => (u, w))
  let S3 : Finset (Nat × Nat) := mid.image (fun w => (w, v))
  have hS_eq :
      ((completeEdges n).filter fun e => (completeEdges n).contains (swapVert u v e.2, swapVert u v e.1)).toFinset =
      S1 ∪ (S2 ∪ S3) := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq,
      mem_completeEdges_iff, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Ioo, S1, S2, S3, mid, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, ⟨_, _, hrev⟩⟩
      unfold swapVert at hrev
      simp only [beq_iff_eq] at hrev
      split_ifs at hrev <;> try omega
      all_goals
        first
        | exact Or.inl ⟨by omega, by omega⟩
        | exact Or.inr (Or.inl ⟨b, ⟨by omega, by omega⟩, by omega, rfl⟩)
        | exact Or.inr (Or.inr ⟨a, ⟨by omega, by omega⟩, rfl, by omega⟩)
    · rintro (⟨ha', hb'⟩ | ⟨w, ⟨huw, hwv⟩, ha', hb'⟩ | ⟨w, ⟨huw, hwv⟩, ha', hb'⟩)
      · subst a b
        refine ⟨⟨hun, hvn, huv⟩, ⟨swapVert_lt n u v v hun hvn hvn, swapVert_lt n u v u hun hvn hun, ?_⟩⟩
        unfold swapVert; simp only [beq_iff_eq]; split_ifs <;> omega
      · subst a b
        refine ⟨⟨hun, by omega, huw⟩, ⟨swapVert_lt n u v w hun hvn (by omega), swapVert_lt n u v u hun hvn hun, ?_⟩⟩
        unfold swapVert; simp only [beq_iff_eq]; split_ifs <;> omega
      · subst a b
        refine ⟨⟨by omega, hvn, hwv⟩, ⟨swapVert_lt n u v v hun hvn hvn, swapVert_lt n u v w hun hvn (by omega), ?_⟩⟩
        unfold swapVert; simp only [beq_iff_eq]; split_ifs <;> omega
  rw [hS_eq]
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    rintro (h | h) <;>
      simp only [S2, S3, mid, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq] at h <;>
      rcases h with ⟨w, ⟨_, _⟩, _, _⟩ <;> omega
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro e h2 h3
    simp only [S2, S3, mid, Finset.mem_image, Finset.mem_Ioo] at h2 h3
    rcases h2 with ⟨w1, ⟨_, _⟩, rfl⟩
    rcases h3 with ⟨w2, ⟨_, _⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    omega
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hc1 : S1.card = 1 := Finset.card_singleton _
  have hc2 : S2.card = mid.card := Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  have hc3 : S3.card = mid.card := Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  have hcmid : mid.card = v - u - 1 := by simp [mid, Nat.card_Ioo]
  omega

theorem complete_alternating (n u v : Nat) (huv : u < v) (hvn : v < n) (x : Nat → Int) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 ∧
    spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      -spinorIG n (completeEdges n) x ∧
    (x u = x v → spinorIG n (completeEdges n) x = 0) := by
  have hrev := reversedEdgesCount_swapVert n u v huv hvn
  have hneg : spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      -spinorIG n (completeEdges n) x := by
    unfold spinorIG
    have hauto := spinorIGHom_auto n (completeEdges n) (swapVert u v) (swapVert u v)
      (completeEdges_valid n) (swapVert_auto n u v huv hvn) (fun _ => 1) x
    rw [hrev] at hauto
    have hpow : (-1 : Int) ^ (2 * (v - u - 1) + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow] at hauto
    simpa using hauto
  refine ⟨hrev, hneg, ?_⟩
  intro hxy
  have hfun : (fun k => x (swapVert u v k)) = x := by
    funext k
    unfold swapVert
    by_cases h1 : k = u
    · subst h1; simp [hxy]
    · by_cases h2 : k = v
      · subst h2; simp [beq_false_of_ne h1, hxy]
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
  rw [hfun] at hneg
  omega

end OMA.Proof_mo_382335_R1_H4

theorem OMA.solution : OMA.R_mo_382335_R1.H4 :=
  ⟨OMA.Proof_mo_382335_R1_H4.completeEdges_valid,
   OMA.Proof_mo_382335_R1_H4.complete_alternating⟩
