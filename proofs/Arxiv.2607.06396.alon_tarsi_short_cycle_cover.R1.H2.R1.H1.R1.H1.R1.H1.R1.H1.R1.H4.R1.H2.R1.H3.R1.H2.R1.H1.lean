import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of `Arxiv.2607.06396.alon_tarsi_short_cycle_cover` step `[4, 5, 5]`. -/

-- Credit: @queelius

namespace OMA.Proof_AlonTarsi_455

open Finset SimpleGraph

/- ### Part 1: Standard `C_4 ⊔ C_5 ⊔ C_5` graph on `Fin 14` and automorphisms -/

private lemma fin3_ne_zero : ∀ b : Fin 3, b ≠ 0 → b = 1 ∨ b = 2 := by decide
private lemma fin3_ne_01 : ∀ b : Fin 3, b ≠ 0 → b ≠ 1 → b = 2 := by decide
private lemma fin3_exhaust : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ d : Fin 3, d = a ∨ d = b ∨ d = c := by decide

private def block14 (x : Fin 14) : Fin 3 :=
  if x.1 < 4 then 0 else if x.1 < 9 then 1 else 2

private def next14 (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 4 then ⟨(x.1 + 1) % 4, by omega⟩
  else if h2 : x.1 < 9 then ⟨4 + (x.1 - 4 + 1) % 5, by omega⟩
  else ⟨9 + (x.1 - 9 + 1) % 5, by omega⟩

private def prev14 (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 4 then ⟨(x.1 + 3) % 4, by omega⟩
  else if h2 : x.1 < 9 then ⟨4 + (x.1 - 4 + 4) % 5, by omega⟩
  else ⟨9 + (x.1 - 9 + 4) % 5, by omega⟩

private def stdF14 (x y : Fin 14) : Bool :=
  (y == next14 x) || (y == prev14 x)

private lemma next14_ne_prev14 : ∀ x : Fin 14, next14 x ≠ prev14 x := by decide
private lemma prev14_next14 : ∀ x : Fin 14, prev14 (next14 x) = x := by decide
private lemma next14_prev14 : ∀ x : Fin 14, next14 (prev14 x) = x := by decide
private lemma next14_next14_ne : ∀ x : Fin 14, next14 (next14 x) ≠ x := by decide
private lemma next14_ne_self : ∀ x : Fin 14, next14 x ≠ x := by decide
private lemma prev14_ne_self : ∀ x : Fin 14, prev14 x ≠ x := by decide
private lemma stdF14_symm : ∀ x y : Fin 14, stdF14 x y = stdF14 y x := by decide

private lemma same_block_dist12 :
    ∀ x y : Fin 14, block14 x = block14 y → x ≠ y →
      stdF14 x y = true ∨ ∃ z : Fin 14, stdF14 x z = true ∧ stdF14 z y = true := by
  decide

private def swap55Fun (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 4 then x
  else if h2 : x.1 < 9 then ⟨x.1 + 5, by omega⟩
  else ⟨x.1 - 5, by omega⟩

private def swap55 : Equiv.Perm (Fin 14) where
  toFun := swap55Fun
  invFun := swap55Fun
  left_inv := by decide
  right_inv := by decide

private lemma swap55_stdF14 : ∀ x y : Fin 14, stdF14 (swap55 x) (swap55 y) = stdF14 x y := by
  decide

private def rotC51Fun (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 4 then x
  else if h2 : x.1 < 9 then ⟨4 + (x.1 - 4 + r.1) % 5, by omega⟩
  else x

private def rotC51InvFun (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 4 then x
  else if h2 : x.1 < 9 then ⟨4 + (x.1 - 4 + (5 - r.1)) % 5, by omega⟩
  else x

private def rotC51 (r : Fin 5) : Equiv.Perm (Fin 14) where
  toFun := rotC51Fun r
  invFun := rotC51InvFun r
  left_inv := by revert r; decide
  right_inv := by revert r; decide

private lemma rotC51_stdF14 :
    ∀ (r : Fin 5) (x y : Fin 14), stdF14 (rotC51 r x) (rotC51 r y) = stdF14 x y := by
  decide

private def rotC52Fun (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 9 then x
  else ⟨9 + (x.1 - 9 + r.1) % 5, by omega⟩

private def rotC52InvFun (r : Fin 5) (x : Fin 14) : Fin 14 :=
  if h1 : x.1 < 9 then x
  else ⟨9 + (x.1 - 9 + (5 - r.1)) % 5, by omega⟩

private def rotC52 (r : Fin 5) : Equiv.Perm (Fin 14) where
  toFun := rotC52Fun r
  invFun := rotC52InvFun r
  left_inv := by revert r; decide
  right_inv := by revert r; decide

private lemma rotC52_stdF14 :
    ∀ (r : Fin 5) (x y : Fin 14), stdF14 (rotC52 r x) (rotC52 r y) = stdF14 x y := by
  decide

/- ### Part 2: Parametrization of all 288 normalized matchings and 3-coloring certificates -/

private def perm3 (p : Fin 6) (i : Fin 3) : Fin 3 :=
  match p.1, i.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

private def rem4 (skip : Fin 4) (i : Fin 3) : Fin 4 :=
  if i.1 < skip.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

private def mkMate14 (a : Fin 3) (b c : Fin 4) (p : Fin 6) (x : Fin 14) : Fin 14 :=
  let v1 : Nat := a.1 + 1
  let w1 : Nat := b.1 + 5
  let u1 : Nat := if a.1 = 0 then 2 else 1
  let u2 : Nat := if a.1 = 2 then 2 else 3
  let w2 : Nat := c.1 + 10
  let r1_0 : Nat := 5 + (rem4 b 0).1
  let r1_1 : Nat := 5 + (rem4 b 1).1
  let r1_2 : Nat := 5 + (rem4 b 2).1
  let r2_0 : Nat := 10 + (rem4 c (perm3 p 0)).1
  let r2_1 : Nat := 10 + (rem4 c (perm3 p 1)).1
  let r2_2 : Nat := 10 + (rem4 c (perm3 p 2)).1
  if x.1 = 0 then ⟨4, by omega⟩
  else if x.1 = 4 then ⟨0, by omega⟩
  else if x.1 = v1 then ⟨w1, by omega⟩
  else if x.1 = w1 then ⟨v1, by omega⟩
  else if x.1 = u1 then ⟨9, by omega⟩
  else if x.1 = 9 then ⟨u1, by dsimp [u1]; split <;> omega⟩
  else if x.1 = u2 then ⟨w2, by omega⟩
  else if x.1 = w2 then ⟨u2, by dsimp [u2]; split <;> omega⟩
  else if x.1 = r1_0 then ⟨r2_0, by omega⟩
  else if x.1 = r2_0 then ⟨r1_0, by omega⟩
  else if x.1 = r1_1 then ⟨r2_1, by omega⟩
  else if x.1 = r2_1 then ⟨r1_1, by omega⟩
  else if x.1 = r1_2 then ⟨r2_2, by omega⟩
  else ⟨r1_2, by omega⟩

private def mkMate14Idx (k : Fin 288) : Fin 14 → Fin 14 :=
  let a : Fin 3 := ⟨k.1 / 96, by omega⟩
  let b : Fin 4 := ⟨(k.1 % 96) / 24, by omega⟩
  let c : Fin 4 := ⟨(k.1 % 24) / 6, by omega⟩
  let p : Fin 6 := ⟨k.1 % 6, by omega⟩
  mkMate14 a b c p

private def edgeColor14 (m : Fin 14 → Fin 14) (cert : Nat) (u v : Fin 14) : Nat :=
  if v == next14 u then (cert >>> (2 * u.1)) &&& 3
  else if u == next14 v then (cert >>> (2 * v.1)) &&& 3
  else if m u == v then (cert >>> (2 * (14 + min u.1 v.1))) &&& 3
  else 0

private lemma edgeColor14_symm {m : Fin 14 → Fin 14} (hm : Function.Involutive m)
    (cert : Nat) (u v : Fin 14) :
    edgeColor14 m cert u v = edgeColor14 m cert v u := by
  unfold edgeColor14
  by_cases h1 : v = next14 u
  · subst h1
    have h2 : u ≠ next14 (next14 u) := (next14_next14_ne u).symm
    simp [beq_iff_eq, h2]
  · by_cases h2 : u = next14 v
    · subst h2
      have h1' : v ≠ next14 (next14 v) := (next14_next14_ne v).symm
      simp [beq_iff_eq, h1']
    · have h1b : (v == next14 u) = false := beq_false_of_ne h1
      have h2b : (u == next14 v) = false := beq_false_of_ne h2
      have hmb : (m u == v) = (m v == u) := by
        cases h : (m u == v)
        · have hne : m u ≠ v := by simpa using h
          symm
          apply beq_false_of_ne
          intro heq
          apply hne
          rw [← heq, hm v]
        · have heq : m u = v := by simpa using h
          symm
          rw [beq_iff_eq, ← heq, hm u]
      simp [h1b, h2b, hmb, Nat.min_comm]

private def checkCert14 (m : Fin 14 → Fin 14) (cert : Nat) : Bool :=
  (List.finRange 14).all fun u =>
    let c0 := edgeColor14 m cert u (next14 u)
    let c1 := edgeColor14 m cert u (prev14 u)
    let c2 := edgeColor14 m cert u (m u)
    (c0 < 3) && (c1 < 3) && (c2 < 3) && (c0 != c1) && (c0 != c2) && (c1 != c2)

private def cert14 (a : Fin 3) (b c : Fin 4) (p : Fin 6) : Nat :=
  match a.1 with
  | 0 => match b.1 with
    | 0 => match c.1 with
      | 0 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 39628078130244 | 3 => 39628090713156 | 4 => 6642729321540 | _ => 6642780439620
      | 1 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 19794034463076 | 3 => 39628090713156 | 4 => 11023327577220 | _ => 39628154414148
      | 2 => match p.1 with | 0 => 39628071838788 | 1 => 11023378695300 | 2 => 39628126102596 | 3 => 19793999073636 | 4 => 6642777293892 | _ => 6642723030084
      | 3 => match p.1 with | 0 => 6642729321540 | 1 => 6642780439620 | 2 => 39628126102596 | 3 => 39628129248324 | 4 => 6642777293892 | _ => 6642723030084
      | _ => 0
    | 1 => match c.1 with
      | 0 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 4950640133220 | 3 => 9374108107908 | 4 => 4993461879876 | _ => 4993512997956
      | 1 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 17895285625476 | 3 => 9374053844100 | 4 => 9374060135556 | _ => 9374053844100
      | 2 => match p.1 with | 0 => 9374136419460 | 1 => 9374111253636 | 2 => 9374136419460 | 3 => 17895352472196 | 4 => 4993509852228 | _ => 4993455588420
      | 3 => match p.1 with | 0 => 4993461879876 | 1 => 4993512997956 | 2 => 9374072718468 | 3 => 4950589015140 | 4 => 4993509852228 | _ => 4993455588420
      | _ => 0
    | 2 => match c.1 with
      | 0 => match p.1 with | 0 => 35504909523012 | 1 => 17895352572036 | 2 => 35504960641092 | 3 => 35504985806916 | 4 => 35462075193444 | _ => 35504922105924
      | 1 => match p.1 with | 0 => 1402678167684 | 1 => 2776990368900 | 2 => 1402678167684 | 3 => 35504985806916 | 4 => 2776990368900 | _ => 35504922105924
      | 2 => match p.1 with | 0 => 35504957495364 | 1 => 2777041486980 | 2 => 35504903231556 | 3 => 1402611320964 | 4 => 2777041486980 | _ => 1402611320964
      | 3 => match p.1 with | 0 => 35504957495364 | 1 => 35462039804004 | 2 => 35504903231556 | 3 => 35504909523012 | 4 => 17895285725316 | _ => 35504960641092
      | _ => 0
    | 3 => match c.1 with
      | 0 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 9116681574468 | 3 => 9116706740292 | 4 => 4993512973380 | _ => 4993461855300
      | 1 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 1402678043268 | 3 => 9116706740292 | 4 => 4950563824740 | _ => 9116643039300
      | 2 => match p.1 with | 0 => 9116678428740 | 1 => 4950646400100 | 2 => 9116624164932 | 3 => 1402611196548 | 4 => 4993455563844 | _ => 4993509827652
      | 3 => match p.1 with | 0 => 4993512973380 | 1 => 4993461855300 | 2 => 9116624164932 | 3 => 9116630456388 | 4 => 4993455563844 | _ => 4993509827652
      | _ => 0
    | _ => 0
  | 1 => match b.1 with
    | 0 => match c.1 with
      | 0 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 39628078130244 | 3 => 39628090713156 | 4 => 6642729321540 | _ => 6642780439620
      | 1 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 45082737658212 | 3 => 39628090713156 | 4 => 11023327577220 | _ => 39628154414148
      | 2 => match p.1 with | 0 => 39628071838788 | 1 => 11023378695300 | 2 => 39628126102596 | 3 => 45082686540132 | 4 => 6642777293892 | _ => 6642723030084
      | 3 => match p.1 with | 0 => 6642729321540 | 1 => 6642780439620 | 2 => 39628126102596 | 3 => 39628129248324 | 4 => 6642777293892 | _ => 6642723030084
      | _ => 0
    | 1 => match c.1 with
      | 0 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 40134877979748 | 3 => 9374108107908 | 4 => 4993461879876 | _ => 4993512997956
      | 1 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 17895285625476 | 3 => 9374053844100 | 4 => 9374060135556 | _ => 9374053844100
      | 2 => match p.1 with | 0 => 9374136419460 | 1 => 9374111253636 | 2 => 9374136419460 | 3 => 17895352472196 | 4 => 4993509852228 | _ => 4993455588420
      | 3 => match p.1 with | 0 => 4993461879876 | 1 => 4993512997956 | 2 => 9374072718468 | 3 => 40134960555108 | 4 => 4993509852228 | _ => 4993455588420
      | _ => 0
    | 2 => match c.1 with
      | 0 => match p.1 with | 0 => 35504909523012 | 1 => 17895352572036 | 2 => 35504960641092 | 3 => 35504985806916 | 4 => 277602474084 | _ => 35504922105924
      | 1 => match p.1 with | 0 => 1402678167684 | 1 => 2776990368900 | 2 => 1402678167684 | 3 => 35504985806916 | 4 => 2776990368900 | _ => 35504922105924
      | 2 => match p.1 with | 0 => 35504957495364 | 1 => 2777041486980 | 2 => 35504903231556 | 3 => 1402611320964 | 4 => 2777041486980 | _ => 1402611320964
      | 3 => match p.1 with | 0 => 35504957495364 | 1 => 277669320804 | 2 => 35504903231556 | 3 => 35504909523012 | 4 => 17895285725316 | _ => 35504960641092
      | _ => 0
    | 3 => match c.1 with
      | 0 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 9116681574468 | 3 => 9116706740292 | 4 => 4993512973380 | _ => 4993461855300
      | 1 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 1402678043268 | 3 => 9116706740292 | 4 => 7149586580580 | _ => 9116643039300
      | 2 => match p.1 with | 0 => 9116678428740 | 1 => 7149535462500 | 2 => 9116624164932 | 3 => 1402611196548 | 4 => 4993455563844 | _ => 4993509827652
      | 3 => match p.1 with | 0 => 4993512973380 | 1 => 4993461855300 | 2 => 9116624164932 | 3 => 9116630456388 | 4 => 4993455563844 | _ => 4993509827652
      | _ => 0
    | _ => 0
  | 2 => match b.1 with
    | 0 => match c.1 with
      | 0 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 39628078130244 | 3 => 39628090713156 | 4 => 6642729321540 | _ => 6642780439620
      | 1 => match p.1 with | 0 => 6642805605444 | 1 => 6642741904452 | 2 => 9923892234372 | 3 => 39628090713156 | 4 => 9923828533380 | _ => 39628154414148
      | 2 => match p.1 with | 0 => 39628071838788 | 1 => 9923863922820 | 2 => 39628126102596 | 3 => 9923809659012 | 4 => 6642777293892 | _ => 6642723030084
      | 3 => match p.1 with | 0 => 6642729321540 | 1 => 6642780439620 | 2 => 39628126102596 | 3 => 39628129248324 | 4 => 6642777293892 | _ => 6642723030084
      | _ => 0
    | 1 => match c.1 with
      | 0 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 9099258513540 | 3 => 9099233347716 | 4 => 4993461879876 | _ => 4993512997956
      | 1 => match p.1 with | 0 => 4993538163780 | 1 => 4993474462788 | 2 => 9099258513540 | 3 => 35487537455748 | 4 => 9099194812548 | _ => 35487473754756
      | 2 => match p.1 with | 0 => 35487509144196 | 1 => 9099230201988 | 2 => 35487454880388 | 3 => 9099175938180 | 4 => 4993509852228 | _ => 4993455588420
      | 3 => match p.1 with | 0 => 4993461879876 | 1 => 4993512997956 | 2 => 9099182229636 | 3 => 9099175938180 | 4 => 4993509852228 | _ => 4993455588420
      | _ => 0
    | 2 => match c.1 with
      | 0 => match p.1 with | 0 => 35504909523012 | 1 => 18170229433476 | 2 => 35504960641092 | 3 => 35504985806916 | 4 => 18170204267652 | _ => 35504922105924
      | 1 => match p.1 with | 0 => 18170165732484 | 1 => 18170229433476 | 2 => 19819433068164 | 3 => 35504985806916 | 4 => 19819496769156 | _ => 35504922105924
      | 2 => match p.1 with | 0 => 35504957495364 | 1 => 19819414193796 | 2 => 35504903231556 | 3 => 19819468457604 | 4 => 18170146858116 | _ => 18170201121924
      | 3 => match p.1 with | 0 => 35504957495364 | 1 => 18170153149572 | 2 => 35504903231556 | 3 => 35504909523012 | 4 => 18170146858116 | _ => 35504960641092
      | _ => 0
    | 3 => match c.1 with
      | 0 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 9116681574468 | 3 => 9116706740292 | 4 => 4993512973380 | _ => 4993461855300
      | 1 => match p.1 with | 0 => 4993474438212 | 1 => 4993538139204 | 2 => 2502188634756 | 3 => 9116706740292 | 4 => 2502124933764 | _ => 9116643039300
      | 2 => match p.1 with | 0 => 9116678428740 | 1 => 2502160323204 | 2 => 9116624164932 | 3 => 2502106059396 | 4 => 4993455563844 | _ => 4993509827652
      | 3 => match p.1 with | 0 => 4993512973380 | 1 => 4993461855300 | 2 => 9116624164932 | 3 => 9116630456388 | 4 => 4993455563844 | _ => 4993509827652
      | _ => 0
    | _ => 0
  | _ => 0

private lemma rem4_blk1 : ∀ (bb : Fin 4) (ii : Fin 3), block14 ⟨5 + (rem4 bb ii).1, by omega⟩ = 1 := by decide
private lemma rem4_ne4 : ∀ (bb : Fin 4) (ii : Fin 3), (⟨5 + (rem4 bb ii).1, by omega⟩ : Fin 14) ≠ 4 := by decide
private lemma rem4_ne_self : ∀ (bb : Fin 4) (ii : Fin 3), (rem4 bb ii).1 ≠ bb.1 := by decide
private lemma rem4_inj : ∀ (bb : Fin 4) (i j : Fin 3), i ≠ j →
    (⟨5 + (rem4 bb i).1, by omega⟩ : Fin 14) ≠ ⟨5 + (rem4 bb j).1, by omega⟩ := by decide
private lemma blk0_cover14 : ∀ (aa : Fin 3) (y : Fin 14), block14 y = 0 →
    y = 0 ∨ y = ⟨aa.1 + 1, by omega⟩ ∨ y = (if aa.1 = 0 then 2 else 1) ∨ y = (if aa.1 = 2 then 2 else 3) := by decide
private lemma blk2_cover14 : ∀ (cc : Fin 4) (y : Fin 14),
    block14 y = 2 → y ≠ 9 → y.1 ≠ cc.1 + 10 →
    y = ⟨10 + (rem4 cc 0).1, by omega⟩ ∨
    y = ⟨10 + (rem4 cc 1).1, by omega⟩ ∨
    y = ⟨10 + (rem4 cc 2).1, by omega⟩ := by decide
private lemma fin14_cases : ∀ (aa : Fin 3) (bb cc : Fin 4) (pp : Fin 6) (x : Fin 14),
    x = 0 ∨ x = 4 ∨ x = ⟨aa.1 + 1, by omega⟩ ∨ x = ⟨bb.1 + 5, by omega⟩ ∨
    x = (if aa.1 = 0 then 2 else 1) ∨ x = 9 ∨
    x = (if aa.1 = 2 then 2 else 3) ∨ x = ⟨cc.1 + 10, by omega⟩ ∨
    x = ⟨5 + (rem4 bb 0).1, by omega⟩ ∨ x = ⟨10 + (rem4 cc (perm3 pp 0)).1, by omega⟩ ∨
    x = ⟨5 + (rem4 bb 1).1, by omega⟩ ∨ x = ⟨10 + (rem4 cc (perm3 pp 1)).1, by omega⟩ ∨
    x = ⟨5 + (rem4 bb 2).1, by omega⟩ ∨ x = ⟨10 + (rem4 cc (perm3 pp 2)).1, by omega⟩ := by decide
private lemma find_perm3 : ∀ y0 y1 y2 : Fin 3, y0 ≠ y1 → y0 ≠ y2 → y1 ≠ y2 →
    ∃ p : Fin 6, perm3 p 0 = y0 ∧ perm3 p 1 = y1 ∧ perm3 p 2 = y2 := by decide

private def cert14Idx (k : Fin 288) : Nat :=
  cert14 ⟨k.1 / 96, by omega⟩ ⟨(k.1 % 96) / 24, by omega⟩ ⟨(k.1 % 24) / 6, by omega⟩ ⟨k.1 % 6, by omega⟩

private lemma mkMate14_spec :
    ∀ (aa : Fin 3) (bb cc : Fin 4) (pp : Fin 6),
      let v1 : Fin 14 := ⟨aa.1 + 1, by omega⟩
      let w1 : Fin 14 := ⟨bb.1 + 5, by omega⟩
      let u1 : Fin 14 := if aa.1 = 0 then 2 else 1
      let u2 : Fin 14 := if aa.1 = 2 then 2 else 3
      let w2 : Fin 14 := ⟨cc.1 + 10, by omega⟩
      let r10 : Fin 14 := ⟨5 + (rem4 bb 0).1, by omega⟩
      let r11 : Fin 14 := ⟨5 + (rem4 bb 1).1, by omega⟩
      let r12 : Fin 14 := ⟨5 + (rem4 bb 2).1, by omega⟩
      let r20 : Fin 14 := ⟨10 + (rem4 cc (perm3 pp 0)).1, by omega⟩
      let r21 : Fin 14 := ⟨10 + (rem4 cc (perm3 pp 1)).1, by omega⟩
      let r22 : Fin 14 := ⟨10 + (rem4 cc (perm3 pp 2)).1, by omega⟩
      mkMate14 aa bb cc pp 0 = 4 ∧ mkMate14 aa bb cc pp 4 = 0 ∧
      mkMate14 aa bb cc pp v1 = w1 ∧ mkMate14 aa bb cc pp w1 = v1 ∧
      mkMate14 aa bb cc pp u1 = 9 ∧ mkMate14 aa bb cc pp 9 = u1 ∧
      mkMate14 aa bb cc pp u2 = w2 ∧ mkMate14 aa bb cc pp w2 = u2 ∧
      mkMate14 aa bb cc pp r10 = r20 ∧ mkMate14 aa bb cc pp r20 = r10 ∧
      mkMate14 aa bb cc pp r11 = r21 ∧ mkMate14 aa bb cc pp r21 = r11 ∧
      mkMate14 aa bb cc pp r12 = r22 ∧ mkMate14 aa bb cc pp r22 = r12 := by
  decide

private lemma all288_certs_ok_aux :
    ∀ (a : Fin 3) (b c : Fin 4) (p : Fin 6),
      checkCert14 (mkMate14 a b c p) (cert14 a b c p) = true := by
  decide

private lemma all288_certs_ok (k : Fin 288) :
    checkCert14 (mkMate14Idx k) (cert14Idx k) = true :=
  all288_certs_ok_aux ⟨k.1 / 96, by omega⟩ ⟨(k.1 % 96) / 24, by omega⟩ ⟨(k.1 % 24) / 6, by omega⟩ ⟨k.1 % 6, by omega⟩

/- ### Part 3: Soundness of `checkCert14` -> two even subgraphs `S, T` covering `G` -/

private lemma exists_even_cover_of_checkCert14
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 14 ≃ V) (m : Fin 14 → Fin 14) (cert : Nat)
    (hm_inv : Function.Involutive m)
    (hm_ne : ∀ u, m u ≠ u)
    (hm_notF : ∀ u, stdF14 u (m u) = false)
    (hG : ∀ u v : Fin 14, G.Adj (e u) (e v) ↔ stdF14 u v = true ∨ m u = v)
    (hchk : checkCert14 m cert = true) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let colFin : Sym2 (Fin 14) → Nat :=
    Sym2.lift ⟨fun u v => edgeColor14 m cert u v, fun u v => edgeColor14_symm hm_inv cert u v⟩
  let colV : Sym2 V → Nat := fun s => colFin (Sym2.map e.symm s)
  let S : Finset (Sym2 V) := G.edgeFinset.filter (fun s => colV s ≠ 2)
  let T : Finset (Sym2 V) := G.edgeFinset.filter (fun s => colV s ≠ 0)
  have hcolV_pair : ∀ u v : Fin 14, colV s(e u, e v) = edgeColor14 m cert u v := by
    intro u v
    simp [colV, colFin]
  have hchk_u : ∀ u : Fin 14,
      let c0 := edgeColor14 m cert u (next14 u)
      let c1 := edgeColor14 m cert u (prev14 u)
      let c2 := edgeColor14 m cert u (m u)
      c0 < 3 ∧ c1 < 3 ∧ c2 < 3 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
    intro u
    have hmem : u ∈ List.finRange 14 := List.mem_finRange u
    have h := List.all_eq_true.mp hchk u hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hnbrs : ∀ u : Fin 14, ∀ w : Fin 14,
      G.Adj (e u) (e w) ↔ w = next14 u ∨ w = prev14 u ∨ w = m u := by
    intro u w
    rw [hG u w]
    simp only [stdF14, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h.symm
  have hcard_filter : ∀ (P : Nat → Prop) [DecidablePred P]
      (hP : ∀ c0 c1 c2 : Nat, c0 < 3 → c1 < 3 → c2 < 3 →
        c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
        ((if P c0 then 1 else 0) + (if P c1 then 1 else 0) + (if P c2 then 1 else 0)) = 2),
      ∀ v : V, ((G.edgeFinset.filter (fun s => P (colV s))).filter (v ∈ ·)).card = 2 := by
    intro P _ hP v
    obtain ⟨u, rfl⟩ := e.surjective v
    have hbij :
        ((G.edgeFinset.filter (fun s => P (colV s))).filter (e u ∈ ·)).card =
        (Finset.univ.filter fun w : Fin 14 => G.Adj (e u) (e w) ∧ P (edgeColor14 m cert u w)).card := by
      refine Finset.card_bij (fun s hs =>
        e.symm (Sym2.Mem.other (Finset.mem_filter.mp hs).2)) ?_ ?_ ?_
      · intro s hs
        have hmem_v : e u ∈ s := (Finset.mem_filter.mp hs).2
        have hmem_s := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
        have hs_eq : s(e u, Sym2.Mem.other hmem_v) = s := Sym2.other_spec hmem_v
        have hadj : G.Adj (e u) (Sym2.Mem.other hmem_v) :=
          SimpleGraph.mem_edgeFinset.mp (hs_eq.symm ▸ hmem_s.1)
        have hP' : P (colV s(e u, Sym2.Mem.other hmem_v)) := by
          rw [hs_eq]; exact hmem_s.2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · simpa using hadj
        · rw [← hcolV_pair]
          simpa using hP'
      · intro s1 hs1 s2 hs2 heq
        have hv1 : e u ∈ s1 := (Finset.mem_filter.mp hs1).2
        have hv2 : e u ∈ s2 := (Finset.mem_filter.mp hs2).2
        have hoth : Sym2.Mem.other hv1 = Sym2.Mem.other hv2 := e.symm.injective heq
        rw [← Sym2.other_spec hv1, ← Sym2.other_spec hv2, hoth]
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨s(e u, e w), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨SimpleGraph.mem_edgeFinset.mpr hw'.1, ?_⟩, Sym2.mem_mk_left _ _⟩
          rw [hcolV_pair]
          exact hw'.2
        · rw [e.symm_apply_eq]
          have hsp := Sym2.other_spec (Sym2.mem_mk_left (e u) (e w))
          rcases Sym2.eq_iff.mp hsp with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1
    rw [hbij]
    have hset :
        (Finset.univ.filter fun w : Fin 14 => G.Adj (e u) (e w) ∧ P (edgeColor14 m cert u w)) =
        ({next14 u, prev14 u, m u} : Finset (Fin 14)).filter (fun w => P (edgeColor14 m cert u w)) := by
      ext w
      simp [hnbrs u w]
    rw [hset]
    have hne01 : next14 u ≠ prev14 u := next14_ne_prev14 u
    have hne02 : next14 u ≠ m u := by
      intro h
      have := hm_notF u
      rw [← h] at this
      simp [stdF14] at this
    have hne12 : prev14 u ≠ m u := by
      intro h
      have := hm_notF u
      rw [← h] at this
      simp [stdF14] at this
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hc := hchk_u u
    have hsum := hP _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
    by_cases hp0 : P (edgeColor14 m cert u (next14 u)) <;>
    by_cases hp1 : P (edgeColor14 m cert u (prev14 u)) <;>
    by_cases hp2 : P (edgeColor14 m cert u (m u)) <;>
    simp [hp0, hp1, hp2, hne01, hne02, hne12] at hsum ⊢
  refine ⟨S, T, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · ext s
    simp only [S, T, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h2 : colV s = 2
      · exact Or.inr ⟨h, by omega⟩
      · exact Or.inl ⟨h, h2⟩
  · intro v
    have hc := hcard_filter (fun c => c ≠ 2) (by intro c0 c1 c2 _ _ _ _ _ _; split_ifs <;> omega) v
    rw [hc]
    exact ⟨1, rfl⟩
  · intro v
    have hc := hcard_filter (fun c => c ≠ 0) (by intro c0 c1 c2 _ _ _ _ _ _; split_ifs <;> omega) v
    rw [hc]
    exact ⟨1, rfl⟩

/- ### Part 4: Normalization of any valid `[4, 5, 5]` matching to `mkMate14Idx k` -/

set_option maxHeartbeats 600000 in
private lemma exists_norm_index
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 14 ≃ V) (m : Fin 14 → Fin 14)
    (hm_inv : Function.Involutive m)
    (hm_ne : ∀ x, m x ≠ x)
    (hm_notF : ∀ x, stdF14 x (m x) = false)
    (hm_blk : ∀ x, block14 x ≠ block14 (m x))
    (hG : ∀ u v : Fin 14, G.Adj (e u) (e v) ↔ stdF14 u v = true ∨ m u = v) :
    ∃ (σ : Equiv.Perm (Fin 14)) (k : Fin 288),
      (∀ u v : Fin 14, stdF14 (σ u) (σ v) = stdF14 u v) ∧
      (∀ u : Fin 14, σ.symm (m (σ u)) = mkMate14Idx k u) := by
  -- Step 1: ensure block14 (m1 0) = 1
  have hblk0 : block14 (m 0) = 1 ∨ block14 (m 0) = 2 := by
    have h0 := hm_blk 0
    have hb0 : block14 0 = 0 := by decide
    rw [hb0] at h0
    exact fin3_ne_zero _ h0.symm
  let σ1 : Equiv.Perm (Fin 14) := if block14 (m 0) = 1 then Equiv.refl _ else swap55
  have hσ1_F : ∀ u v, stdF14 (σ1 u) (σ1 v) = stdF14 u v := by
    intro u v
    by_cases h : block14 (m 0) = 1
    · simp [σ1, h]
    · simp [σ1, h, swap55_stdF14]
  let m1 : Fin 14 → Fin 14 := fun u => σ1.symm (m (σ1 u))
  have hm1_inv : Function.Involutive m1 := fun u => by
    dsimp [m1]; rw [σ1.apply_symm_apply, hm_inv, σ1.symm_apply_apply]
  have hm1_blk : ∀ u, block14 u ≠ block14 (m1 u) := by
    intro u
    by_cases h : block14 (m 0) = 1
    · simpa [m1, σ1, h] using hm_blk u
    · have hsw : ∀ x y : Fin 14, block14 x ≠ block14 y →
          block14 (swap55.symm x) ≠ block14 (swap55.symm y) := by decide
      have h1 := hsw (swap55 u) (m (swap55 u)) (hm_blk (swap55 u))
      rw [swap55.symm_apply_apply] at h1
      simpa [m1, σ1, h] using h1
  have hm1_0_blk : block14 (m1 0) = 1 := by
    by_cases h : block14 (m 0) = 1
    · simp [m1, σ1, h]
    · have h2 : block14 (m 0) = 2 := hblk0.resolve_left h
      have hsw0 : swap55 0 = 0 := by decide
      have hsw2 : ∀ x : Fin 14, block14 x = 2 → block14 (swap55.symm x) = 1 := by decide
      simpa [m1, σ1, h, hsw0] using hsw2 (m 0) h2
  -- Step 2: rotate C_5^1 so m2 0 = 4
  have hm1_0_range : 4 ≤ (m1 0).1 ∧ (m1 0).1 < 9 := by
    have haux : ∀ x : Fin 14, block14 x = 1 → 4 ≤ x.1 ∧ x.1 < 9 := by decide
    exact haux (m1 0) hm1_0_blk
  let r1 : Fin 5 := ⟨(m1 0).1 - 4, by omega⟩
  let σ2 : Equiv.Perm (Fin 14) := rotC51 r1
  let m2 : Fin 14 → Fin 14 := fun u => σ2.symm (m1 (σ2 u))
  have hm2_inv : Function.Involutive m2 := fun u => by
    dsimp [m2]; rw [σ2.apply_symm_apply, hm1_inv, σ2.symm_apply_apply]
  have hm2_blk : ∀ u, block14 u ≠ block14 (m2 u) := by
    intro u
    have hrot_blk : ∀ (r : Fin 5) (x : Fin 14), block14 (rotC51 r x) = block14 x := by decide
    have hrot_inv_blk : ∀ (r : Fin 5) (x : Fin 14), block14 ((rotC51 r).symm x) = block14 x := by decide
    simpa [m2, σ2, hrot_blk, hrot_inv_blk] using hm1_blk (σ2 u)
  have hm2_0 : m2 0 = 4 := by
    have h0 : σ2 0 = 0 := by
      have : ∀ r : Fin 5, rotC51 r 0 = 0 := by decide
      exact this r1
    have h4 : σ2 4 = m1 0 := by
      have hval : ∀ r : Fin 5, (rotC51 r 4).1 = 4 + r.1 := by decide
      exact Fin.ext (by rw [hval r1]; dsimp [r1]; omega)
    calc m2 0 = σ2.symm (m1 (σ2 0)) := rfl
      _ = σ2.symm (m1 0) := by rw [h0]
      _ = σ2.symm (σ2 4) := by rw [h4]
      _ = 4 := σ2.symm_apply_apply 4
  -- Step 3: Double-counting between blocks shows exactly 2 edges C4-C5^1 and 2 edges C4-C5^2
  let c01 := (Finset.univ.filter fun x : Fin 14 => block14 x = 0 ∧ block14 (m2 x) = 1).card
  let c02 := (Finset.univ.filter fun x : Fin 14 => block14 x = 0 ∧ block14 (m2 x) = 2).card
  let c10 := (Finset.univ.filter fun x : Fin 14 => block14 x = 1 ∧ block14 (m2 x) = 0).card
  let c12 := (Finset.univ.filter fun x : Fin 14 => block14 x = 1 ∧ block14 (m2 x) = 2).card
  let c20 := (Finset.univ.filter fun x : Fin 14 => block14 x = 2 ∧ block14 (m2 x) = 0).card
  let c21 := (Finset.univ.filter fun x : Fin 14 => block14 x = 2 ∧ block14 (m2 x) = 1).card
  have hsym : ∀ a b : Fin 3,
      (Finset.univ.filter fun x : Fin 14 => block14 x = a ∧ block14 (m2 x) = b).card =
      (Finset.univ.filter fun x : Fin 14 => block14 x = b ∧ block14 (m2 x) = a).card := by
    intro a b
    refine Finset.card_bij (fun x _ => m2 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm2_inv x]; exact hx.1⟩
    · intro x _ y _ h; exact hm2_inv.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨m2 y, by simp [hm2_inv y, hy.1, hy.2], hm2_inv y⟩
  have hsum_blk : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (Finset.univ.filter fun x : Fin 14 => block14 x = a ∧ block14 (m2 x) = b).card +
      (Finset.univ.filter fun x : Fin 14 => block14 x = a ∧ block14 (m2 x) = c).card =
      (Finset.univ.filter fun x : Fin 14 => block14 x = a).card := by
    intro a b c hab hac hbc
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne := hm2_blk x
        rw [h] at hne
        rcases fin3_exhaust a b c hab hac hbc (block14 (m2 x)) with h1 | h2 | h3
        · exact absurd h1.symm hne
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h3⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hbc (hx1.2.symm.trans hx2.2)
  have hcard0 : (Finset.univ.filter fun x : Fin 14 => block14 x = 0).card = 4 := by decide
  have hcard1 : (Finset.univ.filter fun x : Fin 14 => block14 x = 1).card = 5 := by decide
  have hcard2 : (Finset.univ.filter fun x : Fin 14 => block14 x = 2).card = 5 := by decide
  have hs0 : c01 + c02 = 4 := (hsum_blk 0 1 2 (by decide) (by decide) (by decide)).trans hcard0
  have hs1 : c10 + c12 = 5 := (hsum_blk 1 0 2 (by decide) (by decide) (by decide)).trans hcard1
  have hs2 : c20 + c21 = 5 := (hsum_blk 2 0 1 (by decide) (by decide) (by decide)).trans hcard2
  have heq01 : c01 = c10 := hsym 0 1
  have heq02 : c02 = c20 := hsym 0 2
  have heq12 : c12 = c21 := hsym 1 2
  have hc01 : c01 = 2 := by omega
  -- Hence among {1, 2, 3}, exactly ONE vertex maps to block 1 and TWO map to block 2!
  have h123 : (block14 (m2 1) = 1 ∨ block14 (m2 1) = 2) ∧
              (block14 (m2 2) = 1 ∨ block14 (m2 2) = 2) ∧
              (block14 (m2 3) = 1 ∨ block14 (m2 3) = 2) := by
    have haux : ∀ x : Fin 14, block14 x = 0 → block14 (m2 x) = 1 ∨ block14 (m2 x) = 2 := by
      intro x hx
      have hne := hm2_blk x
      rw [hx] at hne
      exact fin3_ne_zero _ hne.symm
    exact ⟨haux 1 (by decide), haux 2 (by decide), haux 3 (by decide)⟩
  have h01_set : (Finset.univ.filter fun x : Fin 14 => block14 x = 0 ∧ block14 (m2 x) = 1) =
      ({0, 1, 2, 3} : Finset (Fin 14)).filter (fun x => block14 (m2 x) = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have h0set : ∀ y : Fin 14, block14 y = 0 ↔ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
    rw [h0set x]
  have h0_in : block14 (m2 0) = 1 := by rw [hm2_0]; decide
  have hcount123 :
      (if block14 (m2 1) = 1 then 1 else 0) +
      (if block14 (m2 2) = 1 then 1 else 0) +
      (if block14 (m2 3) = 1 then 1 else 0) = 1 := by
    have hlen : (({0, 1, 2, 3} : Finset (Fin 14)).filter (fun x => block14 (m2 x) = 1)).card = 2 := by
      rw [← h01_set]; exact hc01
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton] at hlen
    simp only [h0_in, ↓reduceIte] at hlen
    by_cases h1 : block14 (m2 1) = 1 <;>
    by_cases h2 : block14 (m2 2) = 1 <;>
    by_cases h3 : block14 (m2 3) = 1 <;>
    simp [h1, h2, h3] at hlen ⊢
  -- Identify a : Fin 3 (which of 1, 2, 3 goes to block 1), and u1 < u2 going to block 2
  let a : Fin 3 := if block14 (m2 1) = 1 then 0 else if block14 (m2 2) = 1 then 1 else 2
  let v1 : Fin 14 := ⟨a.1 + 1, by omega⟩
  let u1 : Fin 14 := if a.1 = 0 then 2 else 1
  let u2 : Fin 14 := if a.1 = 2 then 2 else 3
  have hv1_blk : block14 (m2 v1) = 1 := by
    by_cases h1 : block14 (m2 1) = 1
    · have hv : v1 = 1 := by dsimp [v1, a]; simp [h1]
      rw [hv]; exact h1
    · by_cases h2 : block14 (m2 2) = 1
      · have hv : v1 = 2 := by dsimp [v1, a]; simp [h1, h2]
        rw [hv]; exact h2
      · have h3 : block14 (m2 3) = 1 := by by_contra h3; simp [h1, h2, h3] at hcount123
        have hv : v1 = 3 := by dsimp [v1, a]; simp [h1, h2]
        rw [hv]; exact h3
  have hu1_blk : block14 (m2 u1) = 2 := by
    by_cases h1 : block14 (m2 1) = 1
    · have h2 : block14 (m2 2) ≠ 1 := by intro h2; split_ifs at hcount123 <;> omega
      have hu : u1 = 2 := by dsimp [u1, a]; simp [h1]
      rw [hu]; exact h123.2.1.resolve_left h2
    · have hu : u1 = 1 := by
        dsimp [u1, a]
        by_cases h2 : block14 (m2 2) = 1 <;> simp [h1, h2]
      rw [hu]; exact h123.1.resolve_left h1
  have hu2_blk : block14 (m2 u2) = 2 := by
    by_cases h1 : block14 (m2 1) = 1
    · have h3 : block14 (m2 3) ≠ 1 := by intro h3; split_ifs at hcount123 <;> omega
      have hu : u2 = 3 := by dsimp [u2, a]; simp [h1]
      rw [hu]; exact h123.2.2.resolve_left h3
    · by_cases h2 : block14 (m2 2) = 1
      · have h3 : block14 (m2 3) ≠ 1 := by intro h3; simp [h1, h2, h3] at hcount123
        have hu : u2 = 3 := by dsimp [u2, a]; simp [h1, h2]
        rw [hu]; exact h123.2.2.resolve_left h3
      · have hu : u2 = 2 := by dsimp [u2, a]; simp [h1, h2]
        rw [hu]; exact h123.2.1.resolve_left h2
  -- Step 4: rotate C_5^2 so m3 u1 = 9
  have hm2_u1_range : 9 ≤ (m2 u1).1 ∧ (m2 u1).1 < 14 := by
    have haux : ∀ x : Fin 14, block14 x = 2 → 9 ≤ x.1 ∧ x.1 < 14 := by decide
    exact haux (m2 u1) hu1_blk
  let r2 : Fin 5 := ⟨(m2 u1).1 - 9, by omega⟩
  let σ3 : Equiv.Perm (Fin 14) := rotC52 r2
  let σ : Equiv.Perm (Fin 14) := σ3.trans (σ2.trans σ1)
  let m3 : Fin 14 → Fin 14 := fun u => σ3.symm (m2 (σ3 u))
  have hm3_eq : ∀ u, σ.symm (m (σ u)) = m3 u := fun u => by simp [σ, m3, m2, m1]
  have hσ_F : ∀ u v, stdF14 (σ u) (σ v) = stdF14 u v := fun u v => by
    simp [σ, σ2, σ3, hσ1_F, rotC51_stdF14, rotC52_stdF14]
  have hm3_inv : Function.Involutive m3 := fun u => by
    dsimp [m3]; rw [σ3.apply_symm_apply, hm2_inv, σ3.symm_apply_apply]
  have hrot2_lt9 : ∀ (r : Fin 5) (x : Fin 14), x.1 < 9 → rotC52 r x = x := by decide
  have hrot2_inv_lt9 : ∀ (r : Fin 5) (x : Fin 14), x.1 < 9 → (rotC52 r).symm x = x := by decide
  have hrot2_blk : ∀ (r : Fin 5) (x : Fin 14), block14 (rotC52 r x) = block14 x := by decide
  have hrot2_inv_blk : ∀ (r : Fin 5) (x : Fin 14), block14 ((rotC52 r).symm x) = block14 x := by decide
  have hm3_blk : ∀ u, block14 u ≠ block14 (m3 u) := fun u => by
    simpa [m3, σ3, hrot2_blk, hrot2_inv_blk] using hm2_blk (σ3 u)
  have hm3_0 : m3 0 = 4 := by
    simp [m3, σ3, hrot2_lt9, hrot2_inv_lt9, hm2_0]
  have hm3_v1 : m3 v1 = m2 v1 := by
    have hv1_lt9 : v1.1 < 9 := by dsimp [v1]; omega
    have hmv1_lt9 : (m2 v1).1 < 9 := by
      have haux : ∀ x : Fin 14, block14 x = 1 → x.1 < 9 := by decide
      exact haux _ hv1_blk
    simp [m3, σ3, hrot2_lt9 r2 v1 hv1_lt9, hrot2_inv_lt9 r2 (m2 v1) hmv1_lt9]
  have hm3_v1_blk : block14 (m3 v1) = 1 := by rw [hm3_v1]; exact hv1_blk
  have hm3_v1_ne4 : m3 v1 ≠ 4 := by
    intro h
    have hv1_0 : v1 = 0 := hm3_inv.injective (h.trans hm3_0.symm)
    have : v1.1 = 0 := congrArg Fin.val hv1_0
    dsimp [v1] at this; omega
  have hm3_v1_range : 5 ≤ (m3 v1).1 ∧ (m3 v1).1 < 9 := by
    have haux : ∀ x : Fin 14, block14 x = 1 → x ≠ 4 → 5 ≤ x.1 ∧ x.1 < 9 := by decide
    exact haux _ hm3_v1_blk hm3_v1_ne4
  have hu1_lt9 : u1.1 < 9 := by
    dsimp [u1]; split <;> decide
  have hu2_lt9 : u2.1 < 9 := by
    dsimp [u2]; split <;> decide
  have hm3_u1 : m3 u1 = 9 := by
    have h9 : σ3 9 = m2 u1 := by
      have hval : ∀ r : Fin 5, (rotC52 r 9).1 = 9 + r.1 := by decide
      exact Fin.ext (by rw [hval r2]; dsimp [r2]; omega)
    calc m3 u1 = σ3.symm (m2 (σ3 u1)) := rfl
      _ = σ3.symm (m2 u1) := by rw [hrot2_lt9 r2 u1 hu1_lt9]
      _ = σ3.symm (σ3 9) := by rw [h9]
      _ = 9 := σ3.symm_apply_apply 9
  have hm3_u2_blk : block14 (m3 u2) = 2 := by
    simp [m3, σ3, hrot2_lt9 r2 u2 hu2_lt9, hrot2_inv_blk, hu2_blk]
  have hu1_ne_u2 : u1 ≠ u2 := by
    have : ∀ aa : Fin 3, (if aa.1 = 0 then (2 : Fin 14) else 1) ≠ (if aa.1 = 2 then 2 else 3) := by decide
    exact this a
  have hm3_u2_ne9 : m3 u2 ≠ 9 := by
    intro h
    exact hu1_ne_u2 (hm3_inv.injective (hm3_u1.trans h.symm))
  have hm3_u2_range : 10 ≤ (m3 u2).1 ∧ (m3 u2).1 < 14 := by
    have haux : ∀ x : Fin 14, block14 x = 2 → x ≠ 9 → 10 ≤ x.1 ∧ x.1 < 14 := by decide
    exact haux _ hm3_u2_blk hm3_u2_ne9
  -- Step 5: Extract b, c, p and prove m3 = mkMate14 a b c p
  let b : Fin 4 := ⟨(m3 v1).1 - 5, by omega⟩
  let c : Fin 4 := ⟨(m3 u2).1 - 10, by omega⟩
  have hmv1_val : (m3 v1).1 = b.1 + 5 := by dsimp [b]; omega
  have hmu2_val : (m3 u2).1 = c.1 + 10 := by dsimp [c]; omega
  let r1 (i : Fin 3) : Fin 14 := ⟨5 + (rem4 b i).1, by omega⟩
  let r2v (i : Fin 3) : Fin 14 := ⟨10 + (rem4 c i).1, by omega⟩
  have hr1_in_r2 : ∀ i : Fin 3, ∃ j : Fin 3, m3 (r1 i) = r2v j := by
    intro i
    have hblk_r1 : block14 (r1 i) = 1 := rem4_blk1 b i
    have hne4 : r1 i ≠ 4 := rem4_ne4 b i
    have hnev1 : r1 i ≠ m3 v1 := by
      intro heq
      have hval : 5 + (rem4 b i).1 = b.1 + 5 := (congrArg Fin.val heq).trans hmv1_val
      exact rem4_ne_self b i (by omega)
    have hnot0 : block14 (m3 (r1 i)) ≠ 0 := by
      intro h0
      rcases blk0_cover14 a (m3 (r1 i)) h0 with h | h | h | h
      · exact hne4 (by rw [← hm3_inv (r1 i), h, hm3_0])
      · exact hnev1 (by rw [← hm3_inv (r1 i), h])
      · have h9 : r1 i = 9 := by rw [← hm3_inv (r1 i), h, hm3_u1]
        rw [h9] at hblk_r1; exact absurd hblk_r1 (by decide)
      · have hu2' : r1 i = m3 u2 := by rw [← hm3_inv (r1 i), h]
        rw [hu2'] at hblk_r1; rw [hm3_u2_blk] at hblk_r1; exact absurd hblk_r1 (by decide)
    have hblk2 : block14 (m3 (r1 i)) = 2 := by
      have hne1 : block14 (m3 (r1 i)) ≠ 1 := by
        rw [← hblk_r1]; exact (hm3_blk (r1 i)).symm
      exact fin3_ne_01 _ hnot0 hne1
    have hne9 : m3 (r1 i) ≠ 9 := by
      intro h
      have hu1' : r1 i = u1 := hm3_inv.injective (h.trans hm3_u1.symm)
      have hu1_0 : block14 u1 = 0 := by
        have : ∀ aa : Fin 3, block14 (if aa.1 = 0 then (2 : Fin 14) else 1) = 0 := by decide
        exact this a
      rw [hu1', hu1_0] at hblk_r1; exact absurd hblk_r1 (by decide)
    have hneu2 : m3 (r1 i) ≠ m3 u2 := by
      intro h
      have hu2' : r1 i = u2 := hm3_inv.injective h
      have hu2_0 : block14 u2 = 0 := by
        have : ∀ aa : Fin 3, block14 (if aa.1 = 2 then (2 : Fin 14) else 3) = 0 := by decide
        exact this a
      rw [hu2', hu2_0] at hblk_r1; exact absurd hblk_r1 (by decide)
    rcases blk2_cover14 c (m3 (r1 i)) hblk2 hne9 (fun h => hneu2 (Fin.ext (h.trans hmu2_val.symm))) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hr1_ne : ∀ i j : Fin 3, i ≠ j → r1 i ≠ r1 j := rem4_inj b
  obtain ⟨j0, hj0⟩ := hr1_in_r2 0
  obtain ⟨j1, hj1⟩ := hr1_in_r2 1
  obtain ⟨j2, hj2⟩ := hr1_in_r2 2
  have hj01 : j0 ≠ j1 := fun h => hr1_ne 0 1 (by decide) (hm3_inv.injective (hj0.trans (h ▸ hj1.symm)))
  have hj02 : j0 ≠ j2 := fun h => hr1_ne 0 2 (by decide) (hm3_inv.injective (hj0.trans (h ▸ hj2.symm)))
  have hj12 : j1 ≠ j2 := fun h => hr1_ne 1 2 (by decide) (hm3_inv.injective (hj1.trans (h ▸ hj2.symm)))
  obtain ⟨p, hp0', hp1', hp2'⟩ := find_perm3 j0 j1 j2 hj01 hj02 hj12
  have hp0 : m3 (r1 0) = r2v (perm3 p 0) := hj0.trans (by rw [hp0'])
  have hp1 : m3 (r1 1) = r2v (perm3 p 1) := hj1.trans (by rw [hp1'])
  have hp2 : m3 (r1 2) = r2v (perm3 p 2) := hj2.trans (by rw [hp2'])
  let k : Fin 288 := ⟨(((a.1 * 4 + b.1) * 4 + c.1) * 6 + p.1), by omega⟩
  refine ⟨σ, k, hσ_F, ?_⟩
  intro u
  rw [hm3_eq u]
  have hk_eq : mkMate14Idx k = mkMate14 a b c p := by
    have ha' : k.1 / 96 = a.1 := by dsimp [k]; omega
    have hb' : (k.1 % 96) / 24 = b.1 := by dsimp [k]; omega
    have hc' : (k.1 % 24) / 6 = c.1 := by dsimp [k]; omega
    have hp' : k.1 % 6 = p.1 := by dsimp [k]; omega
    funext x
    unfold mkMate14Idx
    simp only [ha', hb', hc', hp', Fin.eta]
  rw [hk_eq]
  rcases mkMate14_spec a b c p with
    ⟨hmk0, hmk4, hmkv1, hmkw1, hmku1, hmk9, hmku2, hmkw2, hmkr10, hmkr20, hmkr11, hmkr21, hmkr12, hmkr22⟩
  have hw1_eq : (⟨b.1 + 5, by omega⟩ : Fin 14) = m3 v1 := Fin.ext hmv1_val.symm
  have hw2_eq : (⟨c.1 + 10, by omega⟩ : Fin 14) = m3 u2 := Fin.ext hmu2_val.symm
  dsimp only [v1, u1, u2] at hw1_eq hw2_eq hm3_u1
  dsimp only [r1, r2v] at hp0 hp1 hp2
  rcases fin14_cases a b c p u with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm3_0.trans hmk0.symm
  · exact (by rw [← hm3_0, hm3_inv] : m3 4 = 0).trans hmk4.symm
  · exact hw1_eq.symm.trans hmkv1.symm
  · exact (by rw [hw1_eq, hm3_inv] : m3 ⟨b.1 + 5, by omega⟩ = ⟨a.1 + 1, by omega⟩).trans hmkw1.symm
  · exact hm3_u1.trans hmku1.symm
  · exact (by rw [← hm3_u1, hm3_inv] : m3 9 = if a.1 = 0 then 2 else 1).trans hmk9.symm
  · exact hw2_eq.symm.trans hmku2.symm
  · exact (by rw [hw2_eq, hm3_inv] : m3 ⟨c.1 + 10, by omega⟩ = if a.1 = 2 then 2 else 3).trans hmkw2.symm
  · exact hp0.trans hmkr10.symm
  · exact (by rw [← hp0, hm3_inv] : m3 ⟨10 + (rem4 c (perm3 p 0)).1, by omega⟩ = ⟨5 + (rem4 b 0).1, by omega⟩).trans hmkr20.symm
  · exact hp1.trans hmkr11.symm
  · exact (by rw [← hp1, hm3_inv] : m3 ⟨10 + (rem4 c (perm3 p 1)).1, by omega⟩ = ⟨5 + (rem4 b 1).1, by omega⟩).trans hmkr21.symm
  · exact hp2.trans hmkr12.symm
  · exact (by rw [← hp2, hm3_inv] : m3 ⟨10 + (rem4 c (perm3 p 2)).1, by omega⟩ = ⟨5 + (rem4 b 2).1, by omega⟩).trans hmkr22.symm

/- ### Part 5: Extracting the canonical `Fin 14 ≃ V` from the `[4, 5, 5]` 2-factor -/

private lemma cycle_getVert_inj {V : Type} {F : SimpleGraph V} {a : V} {p : F.Walk a a}
    (hp : p.IsCycle) {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hsupp_len : p.support.length = p.length + 1 := p.length_support
  have htail_len : p.support.tail.length = p.length := by simp [hsupp_len]
  have hget_tail : ∀ t (ht : 0 < t) (hlt : t ≤ p.length),
      p.support.tail[t - 1]'(by omega) = p.getVert t := by
    intro t ht hlt
    have hidx : t - 1 + 1 = t := by omega
    simp only [List.getElem_tail, hidx]
    exact (SimpleGraph.Walk.getVert_eq_support_getElem p hlt).symm
  have hget0 : p.getVert 0 = p.getVert p.length := by
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · exact hj0.symm
    · exfalso
      have h1 : p.support.tail[p.length - 1]'(by omega) = p.support.tail[j - 1]'(by omega) := by
        rw [hget_tail p.length (by have := hp.three_le_length; omega) le_rfl,
            hget_tail j (by omega) (by omega), ← hget0, heq]
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
      omega
  · by_cases hj0 : j = 0
    · subst hj0
      exfalso
      have h1 : p.support.tail[i - 1]'(by omega) = p.support.tail[p.length - 1]'(by omega) := by
        rw [hget_tail i (by omega) (by omega),
            hget_tail p.length (by have := hp.three_le_length; omega) le_rfl,
            ← hget0, heq]
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
      omega
    · have h1 : p.support.tail[i - 1]'(by omega) = p.support.tail[j - 1]'(by omega) := by
        rw [hget_tail i (by omega) (by omega), hget_tail j (by omega) (by omega), heq]
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
      omega

private lemma cycle_getVert_mem {V : Type} {F : SimpleGraph V} {a : V} {p : F.Walk a a}
    (i : Nat) : p.getVert i ∈ p.toSubgraph.verts := by
  rw [SimpleGraph.Walk.mem_verts_toSubgraph]
  exact SimpleGraph.Walk.getVert_mem_support p i

private lemma mem_cycle_exists_getVert {V : Type} {F : SimpleGraph V} {a : V} {p : F.Walk a a}
    (hp : p.IsCycle) {v : V} (hv : v ∈ p.toSubgraph.verts) :
    ∃ i < p.length, p.getVert i = v := by
  rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hjle : j ≤ p.length := by omega
  rw [← SimpleGraph.Walk.getVert_eq_support_getElem p hjle]
  by_cases hlt : j < p.length
  · exact ⟨j, hlt, rfl⟩
  · have hjeq : j = p.length := by omega
    subst hjeq
    have hpos : 0 < p.length := by have := hp.three_le_length; omega
    refine ⟨0, hpos, ?_⟩
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]

private lemma cycle_adj_next {V : Type} {F : SimpleGraph V} {a : V} {p : F.Walk a a}
    {k : Nat} (hk : p.length = k) (i : Nat) (hi : i < k) :
    F.Adj (p.getVert i) (p.getVert ((i + 1) % k)) := by
  have hstep : F.Adj (p.getVert i) (p.getVert (i + 1)) :=
    p.adj_getVert_succ (by omega)
  by_cases hlt : i + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]
    exact hstep
  · have heq : i + 1 = k := by omega
    rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    rw [heq, ← hk, SimpleGraph.Walk.getVert_length p] at hstep
    exact hstep

theorem main_455 :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro V _ _ G F _ mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp hl
  rcases rs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hl
  rcases hl with ⟨hL0, hL1, hL2⟩
  have hCy0 : p0.2.IsCycle := hCy p0 (by simp)
  have hCy1 : p1.2.IsCycle := hCy p1 (by simp)
  have hCy2 : p2.2.IsCycle := hCy p2 (by simp)
  rw [List.pairwise_cons] at hd
  rcases hd with ⟨hd0, hd12⟩
  rw [List.pairwise_cons] at hd12
  rcases hd12 with ⟨hd1, _⟩
  have hdisj01 : Disjoint p0.2.toSubgraph.verts p1.2.toSubgraph.verts := hd0 p1 (by simp)
  have hdisj02 : Disjoint p0.2.toSubgraph.verts p2.2.toSubgraph.verts := hd0 p2 (by simp)
  have hdisj12 : Disjoint p1.2.toSubgraph.verts p2.2.toSubgraph.verts := hd1 p2 (by simp)
  let eFun : Fin 14 → V := fun x =>
    if x.1 < 4 then p0.2.getVert x.1
    else if x.1 < 9 then p1.2.getVert (x.1 - 4)
    else p2.2.getVert (x.1 - 9)
  have he_inj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx0 : x.1 < 4 <;> by_cases hy0 : y.1 < 4
    · simp only [eFun, hx0, hy0, ↓reduceIte] at hxy
      exact Fin.ext (cycle_getVert_inj hCy0 (by omega) (by omega) hxy)
    · exfalso
      by_cases hy1 : y.1 < 9
      · simp only [eFun, hx0, hy0, hy1, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj01 (cycle_getVert_mem x.1) (hxy ▸ cycle_getVert_mem (y.1 - 4))
      · simp only [eFun, hx0, hy0, hy1, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj02 (cycle_getVert_mem x.1) (hxy ▸ cycle_getVert_mem (y.1 - 9))
    · exfalso
      by_cases hx1 : x.1 < 9
      · simp only [eFun, hx0, hx1, hy0, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj01 (cycle_getVert_mem y.1) (hxy.symm ▸ cycle_getVert_mem (x.1 - 4))
      · simp only [eFun, hx0, hx1, hy0, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj02 (cycle_getVert_mem y.1) (hxy.symm ▸ cycle_getVert_mem (x.1 - 9))
    · by_cases hx1 : x.1 < 9 <;> by_cases hy1 : y.1 < 9
      · simp only [eFun, hx0, hx1, hy0, hy1, ↓reduceIte] at hxy
        have := cycle_getVert_inj hCy1 (by omega) (by omega) hxy
        exact Fin.ext (by omega)
      · exfalso
        simp only [eFun, hx0, hx1, hy0, hy1, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj12 (cycle_getVert_mem (x.1 - 4)) (hxy ▸ cycle_getVert_mem (y.1 - 9))
      · exfalso
        simp only [eFun, hx0, hx1, hy0, hy1, ↓reduceIte] at hxy
        exact Set.disjoint_left.mp hdisj12 (cycle_getVert_mem (y.1 - 4)) (hxy.symm ▸ cycle_getVert_mem (x.1 - 9))
      · simp only [eFun, hx0, hx1, hy0, hy1, ↓reduceIte] at hxy
        have := cycle_getVert_inj hCy2 (by omega) (by omega) hxy
        exact Fin.ext (by omega)
  have he_surj : Function.Surjective eFun := by
    intro v
    rcases hu v with ⟨p, hp_mem, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := mem_cycle_exists_getVert hCy0 hv
      exact ⟨⟨i, by omega⟩, by simp [eFun, show i < 4 by omega]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_cycle_exists_getVert hCy1 hv
      exact ⟨⟨4 + i, by omega⟩, by simp [eFun, show ¬ (4 + i < 4) by omega, show 4 + i < 9 by omega]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_cycle_exists_getVert hCy2 hv
      exact ⟨⟨9 + i, by omega⟩, by simp [eFun, show ¬ (9 + i < 4) by omega, show ¬ (9 + i < 9) by omega]⟩
  let e : Fin 14 ≃ V := Equiv.ofBijective eFun ⟨he_inj, he_surj⟩
  have hF_next : ∀ x : Fin 14, F.Adj (e x) (e (next14 x)) := by
    intro x
    change F.Adj (eFun x) (eFun (next14 x))
    by_cases h1 : x.1 < 4
    · have hnx : next14 x = ⟨(x.1 + 1) % 4, by omega⟩ := by simp [next14, h1]
      rw [hnx]
      have hlt : (x.1 + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      simp only [eFun, h1, hlt, ↓reduceIte]
      exact cycle_adj_next hL0 x.1 h1
    · by_cases h2 : x.1 < 9
      · have hnx : next14 x = ⟨4 + (x.1 - 4 + 1) % 5, by omega⟩ := by simp [next14, h1, h2]
        rw [hnx]
        have hlt : (x.1 - 4 + 1) % 5 < 5 := Nat.mod_lt _ (by omega)
        simp only [eFun, h1, h2, show ¬ (4 + (x.1 - 4 + 1) % 5 < 4) by omega,
          show 4 + (x.1 - 4 + 1) % 5 < 9 by omega, Nat.add_sub_cancel_left, ↓reduceIte]
        exact cycle_adj_next hL1 (x.1 - 4) (by omega)
      · have hnx : next14 x = ⟨9 + (x.1 - 9 + 1) % 5, by omega⟩ := by simp [next14, h1, h2]
        rw [hnx]
        have hlt : (x.1 - 9 + 1) % 5 < 5 := Nat.mod_lt _ (by omega)
        simp only [eFun, h1, h2, show ¬ (9 + (x.1 - 9 + 1) % 5 < 4) by omega,
          show ¬ (9 + (x.1 - 9 + 1) % 5 < 9) by omega, Nat.add_sub_cancel_left, ↓reduceIte]
        exact cycle_adj_next hL2 (x.1 - 9) (by omega)
  have hF_prev : ∀ x : Fin 14, F.Adj (e x) (e (prev14 x)) := by
    intro x
    have h := hF_next (prev14 x)
    rw [next14_prev14] at h
    exact h.symm
  have hF_iff : ∀ x y : Fin 14, F.Adj (e x) (e y) ↔ stdF14 x y = true := by
    intro x y
    have hsub : ({e (next14 x), e (prev14 x)} : Set V) ⊆ F.neighborSet (e x) := by
      intro w hw
      rcases hw with rfl | rfl
      · exact hF_next x
      · exact hF_prev x
    have hcard_pair : ({e (next14 x), e (prev14 x)} : Set V).ncard = 2 :=
      Set.ncard_pair (e.injective.ne (next14_ne_prev14 x))
    have hEq : ({e (next14 x), e (prev14 x)} : Set V) = F.neighborSet (e x) :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_pair, hF (e x)]) (Set.toFinite _)
    constructor
    · intro hadj
      have hmem : e y ∈ ({e (next14 x), e (prev14 x)} : Set V) := hEq.symm ▸ hadj
      rcases hmem with h1 | h2
      · have hy : y = next14 x := e.injective h1
        simp [stdF14, hy]
      · have hy : y = prev14 x := e.injective h2
        simp [stdF14, hy]
    · intro hstd
      simp only [stdF14, Bool.or_eq_true, beq_iff_eq] at hstd
      rcases hstd with rfl | rfl
      · exact hF_next x
      · exact hF_prev x
  let m : Fin 14 → Fin 14 := fun x => e.symm (mate (e x))
  have hm_inv : Function.Involutive m := fun x => by
    dsimp [m]; rw [e.apply_symm_apply, hm, e.symm_apply_apply]
  have hm_ne : ∀ x, m x ≠ x := fun x h => hn (e x) (by simpa [m] using congrArg e h)
  have hm_notF : ∀ x, stdF14 x (m x) = false := by
    intro x
    by_contra h
    have ht : stdF14 x (m x) = true := by cases h' : stdF14 x (m x) <;> simp_all
    have hadj : F.Adj (e x) (mate (e x)) := by
      simpa [m] using (hF_iff x (m x)).mpr ht
    exact hsep (e x) hadj
  have hG : ∀ u v : Fin 14, G.Adj (e u) (e v) ↔ stdF14 u v = true ∨ m u = v := by
    intro u v
    rw [ha, hF_iff u v]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by simp [m, h])
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by simpa [m] using congrArg e h)
  have hm_noTri : ∀ x z : Fin 14, stdF14 x z = true → stdF14 z (m x) = false := by
    intro x z hxz
    by_contra h
    have hzm : stdF14 z (m x) = true := by cases h' : stdF14 z (m x) <;> simp_all
    have hG1 : G.Adj (e x) (e z) := (hG x z).mpr (Or.inl hxz)
    have hG2 : G.Adj (e z) (e (m x)) := (hG z (m x)).mpr (Or.inl hzm)
    have hG3 : G.Adj (e x) (e (m x)) := (hG x (m x)).mpr (Or.inr rfl)
    have hne1 : e x ≠ e z := G.ne_of_adj hG1
    have hne2 : e z ≠ e (m x) := G.ne_of_adj hG2
    have hne3 : e x ≠ e (m x) := G.ne_of_adj hG3
    have hclq : G.IsNClique 3 ({e x, e z, e (m x)} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hG1
        · exact hG3
        · exact hG1.symm
        · exact absurd rfl hab
        · exact hG2
        · exact hG3.symm
        · exact hG2.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
            Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
    exact htri _ hclq
  have hm_blk : ∀ x : Fin 14, block14 x ≠ block14 (m x) := by
    intro x hblk
    rcases same_block_dist12 x (m x) hblk (hm_ne x).symm with h1 | ⟨z, hz1, hz2⟩
    · rw [hm_notF x] at h1; exact absurd h1 (by decide)
    · rw [hm_noTri x z hz1] at hz2; exact absurd hz2 (by decide)
  obtain ⟨σ, k, hσ_F, hσ_m⟩ := exists_norm_index G e m hm_inv hm_ne hm_notF hm_blk hG
  let e' : Fin 14 ≃ V := σ.trans e
  let m' : Fin 14 → Fin 14 := mkMate14Idx k
  have hm'_eq : ∀ u, m' u = σ.symm (m (σ u)) := fun u => (hσ_m u).symm
  have hm'_inv : Function.Involutive m' := fun u => by
    rw [hm'_eq, hm'_eq, σ.apply_symm_apply, hm_inv, σ.symm_apply_apply]
  have hm'_ne : ∀ u, m' u ≠ u := fun u h => by
    rw [hm'_eq] at h
    exact hm_ne (σ u) (by simpa using congrArg σ h)
  have hm'_notF : ∀ u, stdF14 u (m' u) = false := fun u => by
    rw [hm'_eq, ← hσ_F u (σ.symm (m (σ u))), σ.apply_symm_apply]
    exact hm_notF (σ u)
  have hG' : ∀ u v : Fin 14, G.Adj (e' u) (e' v) ↔ stdF14 u v = true ∨ m' u = v := by
    intro u v
    change G.Adj (e (σ u)) (e (σ v)) ↔ _
    rw [hG (σ u) (σ v), hσ_F u v, hm'_eq u]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h, σ.symm_apply_apply])
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by simpa using congrArg σ h)
  exfalso
  exact hNp (exists_even_cover_of_checkCert14 G e' m' (cert14Idx k)
    hm'_inv hm'_ne hm'_notF hG' (all288_certs_ok k))

end OMA.Proof_AlonTarsi_455

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_AlonTarsi_455.main_455
