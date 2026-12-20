import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1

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
omit [Fintype X] [DecidableEq X] [Fintype V] in
private lemma concatenate
    (c : V → Fin 5) (rows : Fin 5 → X → V)
    (color : ∀ i x, c (rows i x) = i) (inj : ∀ i, Function.Injective (rows i))
    (cover : ∀ v, ∃ x, rows (c v) x = v)
    (inside : ∀ x, ∀ i : ℕ, ∀ h : i+1<5, G.Adj (rows ⟨i,by omega⟩ x) (rows ⟨i+1,h⟩ x))
    (P : List X) (np : P.Nodup) (all : ∀ x, x ∈ P) (ne : P ≠ [])
    (cross : P.IsChain fun x y => G.Adj (rows 4 x) (rows 0 y)) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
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
  exact ⟨_,_,p,path.isHamiltonian_of_mem (fun x => hp.symm ▸ full x)⟩

/- Enumerate each fiber so that four consecutive pairs of enumerations
are matched. For the closing pair remove diagonal edges, which costs at
most one incoming and one outgoing edge per index. -/
set_option maxHeartbeats 1200000 in
theorem dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Fin 5) (m : ℕ) (pos : 0 < m)
    (sizes : ∀ i : Fin 5, (univ.filter fun x => color x = i).card = m)
    (deg : ∀ a, m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card ∧
      m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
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
  obtain ⟨P,⟨ne,nd,ch,_⟩,all⟩ := directed (E := E) (fun x h => h.1 rfl) out inc
  exact concatenate color rows (fun i => col i (f i)) inj cover inside P nd all ne
    (ch.imp fun _ _ h => h.2)
end Gluing
end DensePentagon

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro V _ _ G _ color m pos sizes deg
  exact DensePentagon.dense G color m pos sizes deg
