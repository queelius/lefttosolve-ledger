import Mathlib

/-!
# Long stretches of nonsquarefree remainders

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
Apache-2.0.

The Crittenden–Vanden Eynden theorem is used in a form for prime-square
hits. The proof below uses exponential polynomials. The counting argument
then exposes a new prime at the first uncovered exponent. It bounds a
finite fraction, with no conjectural assumption or independence heuristic.
-/

namespace PowerRemainders.Screen

open Finset

/-! ## Exponential polynomials -/

private abbrev Terms := List (ℂ × ℂ)

private def value : Terms → ℕ → ℂ
  | [], _ => 0
  | (a,b) :: rest, n => a * b ^ n + value rest n

private theorem value_append (l r : Terms) (n : ℕ) :
    value (l ++ r) n = value l n + value r n := by
  induction l with
  | nil => simp [value]
  | cons v l ih =>
    rcases v with ⟨a,b⟩
    simp [value,ih,add_assoc]

private def scaled (l : Terms) (a b : ℂ) : Terms :=
  l.map fun v => (a * v.1, b * v.2)

private theorem value_scaled (l : Terms) (a b : ℂ) (n : ℕ) :
    value (scaled l a b) n = a * b ^ n * value l n := by
  induction l with
  | nil => simp [value,scaled]
  | cons v l ih =>
    rcases v with ⟨c,d⟩
    change a*c * (b*d)^n + value (scaled l a b) n = _ * (c*d^n + value l n)
    rw [ih,mul_pow]
    ring

private def diffTerms (b : ℂ) (l : Terms) : Terms :=
  l.map fun v => (v.1*(v.2-b),v.2)

private theorem value_diff (l : Terms) (b : ℂ) (n : ℕ) :
    value (diffTerms b l) n = value l (n+1) - b * value l n := by
  induction l with
  | nil => simp [diffTerms,value]
  | cons v l ih =>
    rcases v with ⟨c,d⟩
    change c*(d-b) * d^n + value (diffTerms b l) n =
      (c*d^(n+1) + value l (n+1)) - b * (c*d^n + value l n)
    rw [ih,pow_succ]
    ring

private theorem recurrence (l : Terms) :
    (∀ n < l.length, value l n = 0) → ∀ n, value l n = 0 := by
  induction l using (measure (fun x : Terms => x.length)).wf.induction with
  | h l ih =>
    intro h
    cases l with
    | nil => intro n; rfl
    | cons v l =>
      rcases v with ⟨a,b⟩
      have step (n : ℕ) :
          value (diffTerms b l) n =
            value ((a,b)::l) (n+1) - b * value ((a,b)::l) n := by
        rw [value_diff, value, value, pow_succ]
        ring
      have short : (diffTerms b l).length < ((a,b)::l).length := by
        simp [diffTerms]
      have allZero : ∀ n, value (diffTerms b l) n = 0 := by
        apply ih _ short
        intro n hn
        simp only [diffTerms,List.length_map] at hn
        rw [step,h _ (by simp; omega),h n (by simp; omega)]
        ring
      intro n
      induction n with
      | zero => exact h 0 (by simp)
      | succ i hi =>
        have heq := allZero i
        rw [step,hi,mul_zero,sub_zero] at heq
        exact heq

private theorem root_iff {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) (i j : ℕ) :
    z^i = z^j ↔ i ≡ j [MOD m] := by
  have red (k : ℕ) : z^(k % m) = z^k := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf z k
  rw [← red i, ← red j]
  exact ⟨hz.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
    fun h => congrArg (fun t : ℕ => z^t) h⟩

/-! ## Congruence classes of exponents -/

/-- Each odd prime can exclude at most one class of exponents. -/
def Hit (x shift p j : ℕ) : Prop :=
  2 ^ (j + shift) ≡ x [MOD p ^ 2]

/-- The family excludes exponent j, starting at the given shift. -/
def Block (P : Finset ℕ) (x shift j : ℕ) : Prop :=
  ∃ p ∈ P, Hit x shift p j

/-- A finite set of odd primes, with no repetitions. -/
def Valid (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p ∧ 2 < p

-- The use of ZMod units here follows the exponent sieve in
-- LordMike's OMA reduction Erdos11.erdos_11.R1.H1.R1 (PR 36143, powers_same_class).
theorem hit_iff {p x shift a : ℕ} (hp : Nat.Prime p) (ho : 2 < p)
    (ha : Hit x shift p a) (j : ℕ) :
    Hit x shift p j ↔ j ≡ a [MOD orderOf (ZMod.unitOfCoprime 2
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')).pow_right 2))] := by
  let cop := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')).pow_right 2
  let u := ZMod.unitOfCoprime 2 cop
  have hu : (u : ZMod (p^2)) = 2 := by simp [u,ZMod.coe_unitOfCoprime]
  unfold Hit at *
  calc
    _ ↔ (2:ℕ)^(j+shift) ≡ 2^(a+shift) [MOD p^2] :=
      ⟨fun h => h.trans ha.symm, fun h => h.trans ha⟩
    _ ↔ u^(j+shift) = u^(a+shift) := by
      rw [← ZMod.natCast_eq_natCast_iff, ← Units.val_inj]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Units.val_pow_eq_pow_val, hu]
    _ ↔ u^j = u^a := by simp [pow_add]
    _ ↔ _ := pow_eq_pow_iff_modEq

private theorem single (x shift p : ℕ) (hp : Nat.Prime p) (ho : 2 < p) :
    ∃ b c : ℂ, ∀ j : ℕ, b^j + c = 0 ↔ Hit x shift p j := by
  by_cases h : ∃ a, Hit x shift p a
  · obtain ⟨a,ha⟩ := h
    let : NeZero (p^2) := ⟨by have := hp.pos; positivity⟩
    let u := ZMod.unitOfCoprime 2
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')).pow_right 2)
    have hm := orderOf_pos u
    let z := Complex.exp (2 * Real.pi * Complex.I / (orderOf u : ℂ))
    have hz : IsPrimitiveRoot z (orderOf u) := Complex.isPrimitiveRoot_exp _ hm.ne'
    refine ⟨z,-(z^a),fun j => ?_⟩
    rw [← sub_eq_add_neg,sub_eq_zero,root_iff hm hz, hit_iff hp ho ha]
  · exact ⟨1,0, fun j => by simp [show ¬ Hit x shift p j from fun hh => h ⟨j,hh⟩]⟩

private theorem separating (P : Finset ℕ) (x shift : ℕ) (good : Valid P) :
    ∃ l : Terms, l.length = 2^P.card ∧ ∀ j, value l j = 0 ↔ Block P x shift j := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[(1,1)],by simp,fun j => by simp [Block,value]⟩
  | @insert p P hp ih =>
    obtain ⟨l,hl,h⟩ := ih (fun q hq => good q (mem_insert_of_mem hq))
    obtain ⟨prime,odd⟩ := good p (mem_insert_self p _)
    obtain ⟨b,c,g⟩ := single x shift p prime odd
    refine ⟨scaled l 1 b ++ scaled l c 1, ?_, fun j => ?_⟩
    · simp [scaled,hl,card_insert_of_notMem hp,pow_succ,mul_two]
    · rw [value_append,value_scaled,value_scaled,one_mul,one_pow,mul_one,
        ← add_mul,mul_eq_zero,g,h]
      simp [Block]

/-- If the classes miss an exponent, they miss one before 2 to the
number of primes. The shift is arbitrary. -/
theorem first_gap (P : Finset ℕ) (x shift : ℕ) (good : Valid P)
    (miss : ∃ j, ¬ Block P x shift j) :
    ∃ j < 2^P.card, ¬ Block P x shift j := by
  obtain ⟨l,hl,h⟩ := separating P x shift good
  obtain ⟨a,ha⟩ := miss
  by_contra! full
  exact ha ((h a).mp (recurrence l (fun j hj => (h j).mpr (full j (hl ▸ hj))) a))

/-! ## The estimate in one complete system of residues -/

/-- A complete period for the input x, as opposed to the exponent. -/
def modulus (P : Finset ℕ) : ℕ := ∏ p ∈ P, p^2

theorem modulus_pos {P : Finset ℕ} (good : Valid P) : 0 < modulus P :=
  prod_pos fun p hp => pow_pos (good p hp).1.pos _

theorem split_modulus {P R : Finset ℕ} (sub : R ⊆ P) :
    modulus (P \ R) * modulus R = modulus P := prod_sdiff sub

private theorem fresh {P R : Finset ℕ} (good : Valid P) (sub : R ⊆ P)
    {p : ℕ} (hp : p ∈ P \ R) : (p^2).Coprime (modulus R) := by
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
  refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  have ne : p ≠ q := by intro e; exact hout (e.symm ▸ hq)
  exact ((Nat.coprime_primes (good p hin).1 (good q (sub hq)).1).mpr ne).pow 2 2

private theorem transfer {x a shift j : ℕ} {R : Finset ℕ}
    (h : x ≡ a [MOD modulus R]) (g : Block R x shift j) :
    Block R a shift j := by
  obtain ⟨p,hp,e⟩ := g
  exact ⟨p,hp,e.trans (h.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp))⟩

/-- Every exponent in the window is excluded, but the family fails
to exclude at least one exponent elsewhere. -/
def Temporary (P : Finset ℕ) (shift r x : ℕ) : Prop :=
  (∀ j < r, Block P x shift j) ∧ ∃ j, ¬ Block P x shift j

open scoped Classical

noncomputable def cells (P : Finset ℕ) (shift r : ℕ) : Finset ℕ :=
  (range (modulus P)).filter (Temporary P shift r)

/-- Sum over ordered choices of t distinct primes. Each unused prime
contributes the full number of its possible residues. -/
def weight : ℕ → Finset ℕ → ℕ
  | 0, S => modulus S
  | t+1, S => ∑ p ∈ S, weight t (S.erase p)

private def part (C R : Finset ℕ) (a : ℕ) : Finset ℕ :=
  C.filter fun x => x ≡ a [MOD modulus R]

private theorem part_le {P R : Finset ℕ} {shift r a : ℕ}
    (good : Valid P) (sub : R ⊆ P) :
    (part (cells P shift r) R a).card ≤ modulus (P \ R) := by
  have pos := modulus_pos (P := R) (fun p hp => good p (sub hp))
  have incl : part (cells P shift r) R a ⊆
      (range (modulus P)).filter (fun x => x ≡ a [MOD modulus R]) := by
    intro x hx
    obtain ⟨hc,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,h⟩
  apply (card_le_card incl).trans
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ pos a,
    ← split_modulus sub,Nat.mul_div_cancel _ pos,Nat.mul_mod_left]
  simp

private theorem gap_at_node {P R : Finset ℕ} {shift r a : ℕ} (good : Valid P)
    (sub : R ⊆ P) (hne : (part (cells P shift r) R a).Nonempty) :
    ∃ j < 2^R.card, ¬ Block R a shift j := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hc,h⟩ := mem_filter.mp hx
  obtain ⟨j,hj⟩ := (mem_filter.mp hc).2.2
  refine first_gap R a shift (fun p hp => good p (sub hp)) ⟨j,fun hh => hj ?_⟩
  obtain ⟨p,hp,e⟩ := transfer h.symm hh
  exact ⟨p,sub hp,e⟩

private theorem part_bound {P : Finset ℕ} (good : Valid P) (shift r t : ℕ)
    (R : Finset ℕ) (a : ℕ) (sub : R ⊆ P)
    (width : ∀ i < t, 2^(R.card + i) ≤ r) :
    (part (cells P shift r) R a).card ≤ weight t (P \ R) := by
  induction t generalizing R a with
  | zero => exact part_le good sub
  | succ t ih =>
    let C := cells P shift r
    by_cases hne : (part C R a).Nonempty
    case neg =>
      rw [show part (cells P shift r) R a = ∅ from not_nonempty_iff_eq_empty.mp hne]
      simp
    obtain ⟨j,hj,missing⟩ := gap_at_node good sub hne
    have jr : j < r := lt_of_lt_of_le hj (by simpa using width 0 (by omega))
    let b (p : ℕ) : ℕ := if hp : p ∈ P \ R then
      (Nat.chineseRemainder (fresh good sub hp) (2^(j+shift)) a).val else 0
    let branch (p : ℕ) := part C (insert p R) (b p)
    have cover : part C R a ⊆ (P \ R).biUnion branch := by
      intro x hx
      obtain ⟨hc,h⟩ := mem_filter.mp hx
      have temp : Temporary P shift r x := (mem_filter.mp hc).2
      obtain ⟨p,hp,he⟩ := temp.1 j jr
      have out : p ∉ R := fun hpr => missing (transfer h ⟨p,hpr,he⟩)
      have rem := mem_sdiff.mpr ⟨hp,out⟩
      refine mem_biUnion.mpr ⟨p,rem,mem_filter.mpr ⟨hc,?_⟩⟩
      have mul : modulus (insert p R) = p^2 * modulus R := prod_insert out
      rw [mul,← Nat.modEq_and_modEq_iff_modEq_mul (fresh good sub rem)]
      have pcrt : b p ≡ 2^(j+shift) [MOD p^2] ∧ b p ≡ a [MOD modulus R] := by
        dsimp only [b]
        rw [dif_pos rem]
        exact (Nat.chineseRemainder (fresh good sub rem) (2^(j+shift)) a).property
      exact ⟨he.symm.trans pcrt.1.symm,h.trans pcrt.2.symm⟩
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    rw [weight]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
    have next : P \ insert p R = (P \ R).erase p := by ext; simp; tauto
    rw [← next]
    apply ih (insert p R) (b p) (insert_subset hin sub)
    intro i hi
    rw [card_insert_of_notMem hout,show R.card + 1 + i = R.card + (i+1) by omega]
    exact width (i+1) (by omega)

/-- For a window of length at least 2^m there must be m+1 fresh primes,
whose required residues are each determined by the preceding choices. -/
theorem temporary_bound (P : Finset ℕ) (good : Valid P) (shift r m : ℕ)
    (hr : 2^m ≤ r) : (cells P shift r).card ≤ weight (m+1) P := by
  have h := part_bound good shift r (m+1) ∅ 0 (empty_subset P)
    (fun i hi => by
      simp only [card_empty,zero_add]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ m)) hr)
  simpa [part,modulus,Nat.ModEq,Nat.mod_one] using h

/-! ## Removing the order of exposure -/

private theorem point_one (P : Finset ℕ) (t : ℕ) :
    (∑ p ∈ P, ∑ T ∈ (P.erase p).powersetCard t, modulus (P.erase p \ T)) =
      (t+1) * ∑ S ∈ P.powersetCard (t+1), modulus (P \ S) := by
  calc
    _ = ∑ S ∈ P.powersetCard (t+1), ∑ _p ∈ S, modulus (P \ S) := by
      rw [sum_sigma',sum_sigma']
      refine sum_bij' (fun z _ => ⟨insert z.1 z.2,z.1⟩)
        (fun z _ => ⟨z.2,z.1.erase z.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨p,T⟩ hz
        obtain ⟨hp,ht⟩ := mem_sigma.mp hz
        obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
        have hout : p ∉ T := fun h => notMem_erase p P (sub h)
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp
          (sub.trans (erase_subset _ _)),by rw [card_insert_of_notMem hout,size]⟩,
          mem_insert_self _ _⟩
      · rintro ⟨S,p⟩ hz
        obtain ⟨hs,hp⟩ := mem_sigma.mp hz
        obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
        refine mem_sigma.mpr ⟨sub hp,mem_powersetCard.mpr ⟨?_,?_⟩⟩
        · intro q hq
          exact mem_erase.mpr ⟨(mem_erase.mp hq).1,sub (mem_erase.mp hq).2⟩
        · rw [card_erase_of_mem hp,size,Nat.add_sub_cancel]
      · rintro ⟨p,T⟩ hz
        obtain ⟨sub,_⟩ := mem_powersetCard.mp (mem_sigma.mp hz).2
        have hout : p ∉ T := fun h => notMem_erase p P (sub h)
        simp [hout]
      · rintro ⟨S,p⟩ hz
        have hp : p ∈ S := (mem_sigma.mp hz).2
        simp [insert_erase hp]
      · rintro ⟨p,T⟩ _
        change modulus (P.erase p \ T) = modulus (P \ insert p T)
        congr 1
        ext
        simp
        tauto
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2, Nat.cast_id]

theorem weight_eq (P : Finset ℕ) (t : ℕ) :
    weight t P = t.factorial * ∑ S ∈ P.powersetCard t, modulus (P \ S) := by
  induction t generalizing P with
  | zero => simp [weight]
  | succ t ih =>
    rw [weight]
    simp_rw [ih]
    rw [← mul_sum,point_one,Nat.factorial_succ]
    ring

/-- The fraction of inputs with a temporary run is bounded by
(m+1)! times the (m+1)-st elementary symmetric function of 1/p². -/
theorem temporary_fraction (P : Finset ℕ) (good : Valid P) (shift r m : ℕ)
    (hr : 2^m ≤ r) :
    ((cells P shift r).card : ℝ) / modulus P ≤
      ((m+1).factorial : ℝ) * ∑ S ∈ P.powersetCard (m+1), (1:ℝ) / modulus S := by
  have h := temporary_bound P good shift r m hr
  rw [weight_eq] at h
  have pos : (0:ℝ) < modulus P := by exact_mod_cast modulus_pos good
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) pos.le).trans
  rw [Nat.cast_mul,Nat.cast_sum,mul_div_assoc,sum_div]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have sub := (mem_powersetCard.mp hS).1
  have hs : (0:ℝ) < modulus S := by
    exact_mod_cast modulus_pos (P := S) (fun p hp => good p (sub hp))
  rw [div_eq_div_iff pos.ne' hs.ne',one_mul]
  exact_mod_cast split_modulus sub

end PowerRemainders.Screen

#print axioms PowerRemainders.Screen.hit_iff
#print axioms PowerRemainders.Screen.first_gap
#print axioms PowerRemainders.Screen.temporary_bound
#print axioms PowerRemainders.Screen.weight_eq
#print axioms PowerRemainders.Screen.temporary_fraction

namespace PowerRemainders.Screen
open Finset

/-! ## An elementary bound uniform in the finite set of primes

Majorize the prime product by a telescoping ratio of binomial coefficients.
This avoids asymptotics and estimates for the number of primes.
-/

private noncomputable def rise (m i : ℕ) : ℝ := (i + 1 + (m:ℝ)) / (i + 1)

private lemma rise_prod (m n : ℕ) :
    ∏ i ∈ range n, rise m i = ((n+m).choose m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (0:ℝ) < n + 1 := by positivity
    rw [prod_range_succ,ih,rise,← mul_div_assoc,div_eq_iff hp.ne']
    have h := Nat.choose_mul_succ_eq (n+m) m
    rw [show n+m+1-m = n+1 by omega,show n+m+1 = n+1+m by omega] at h
    exact_mod_cast h

private lemma rise_estimate (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    1 + y^2 / (2*x)^2 ≤ ((x+y)/x)^4 / ((x+2*y)/x)^2 := by
  have h : 0 < x + 2*y := by positivity
  field_simp
  nlinarith only [show 0 ≤ 7*x^2*y^2 + 12*x*y^3 by positivity]

private lemma choose_ratio (m n : ℕ) :
    ((n+m).choose m : ℝ)^4 / ((n+2*m).choose (2*m) : ℝ)^2 ≤ (16:ℝ)^m := by
  have pos : (0 : ℝ) < (n+2*m).choose (2*m) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*m ≤ n+2*m)
  have id := Nat.choose_mul (n:=n+2*m) (k:=2*m) (s:=m) (by omega)
  rw [show n+2*m-m = n+m by omega, show 2*m-m = m by omega] at id
  have bound : (n+m).choose m ^ 2 ≤ (n+2*m).choose (2*m) * 2^(2*m) := by
    calc
      _ = (n+m).choose m * (n+m).choose m := sq _
      _ ≤ (n+2*m).choose m * (n+m).choose m :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
      _ = _ := id.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have bound' : ((n+m).choose m : ℝ)^2 ≤ ((n+2*m).choose (2*m) : ℝ) * 2^(2*m) := by
    exact_mod_cast bound
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ = (((n+m).choose m : ℝ)^2)^2 := by ring
    _ ≤ (((n+2*m).choose (2*m) : ℝ) * 2^(2*m))^2 :=
      pow_le_pow_left₀ (by positivity) bound' 2
    _ = _ := by
      rw [mul_pow,← pow_mul,show 2*m*2 = 4*m by omega,pow_mul]
      ring

private noncomputable def term (m i : ℕ) : ℝ := 1 + (m:ℝ)^2 / (2*((i:ℝ)+1))^2

private theorem term_product (m n : ℕ) :
    ∏ i ∈ range n, term m i ≤ (16:ℝ)^m := by
  calc
    _ ≤ ∏ i ∈ range n, rise m i ^ 4 / rise (2*m) i ^ 2 := by
      apply prod_le_prod (fun i _ => by unfold term; positivity)
      intro i _
      unfold term rise
      push_cast
      exact rise_estimate _ _ (by positivity) (by positivity)
    _ = ((n+m).choose m : ℝ)^4 / ((n+2*m).choose (2*m) : ℝ)^2 := by
      rw [prod_div_distrib, prod_pow,prod_pow,rise_prod,rise_prod]
    _ ≤ _ := choose_ratio m n

private theorem prime_product (P : Finset ℕ) (good : Valid P) (m : ℕ) :
    ∏ p ∈ P, (1 + (m:ℝ)^2 / (p:ℝ)^2) ≤ (16:ℝ)^m := by
  let f := fun p : ℕ => p/2-1
  let n := P.sup id
  have odd (p : ℕ) (hp : p ∈ P) : p%2 = 1 :=
    Nat.odd_iff.mp ((good p hp).1.odd_of_ne_two (good p hp).2.ne')
  have inj : Set.InjOn f ↑P := by
    intro p hp q hq h
    have a := odd p hp
    have b := odd q hq
    have ap := (good p hp).2
    have bq := (good q hq).2
    dsimp [f] at h
    omega
  have sub : P.image f ⊆ range n := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have ple : p ≤ n := le_sup (f:=id) hp
    have := (good p hp).2
    simp only [mem_range,f]
    omega
  calc
    _ ≤ ∏ i ∈ P.image f, term m i := by
      rw [prod_image inj]
      apply prod_le_prod (fun p _ => by positivity)
      intro p hp
      have hp2 := (good p hp).2
      have lo : (0:ℝ) < 2*((f p:ℝ)+1) := by positivity
      have up : 2*((f p:ℝ)+1) ≤ p := by exact_mod_cast (show 2*(f p+1) ≤ p by unfold f; omega)
      unfold term
      gcongr
    _ ≤ ∏ i ∈ range n, term m i := by
      refine prod_le_prod_of_subset_of_one_le sub (fun i _ => by unfold term; positivity) ?_
      intros
      unfold term
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := term_product m n

private theorem symmetric_bound (P : Finset ℕ) (good : Valid P) (t : ℕ) :
    ((t:ℝ)^2)^t * (∑ S ∈ P.powersetCard t, (1:ℝ) / modulus S) ≤ (16:ℝ)^t := by
  apply le_trans _ (prime_product P good t)
  rw [prod_one_add,mul_sum]
  calc
    _ = ∑ S ∈ P.powersetCard t, ∏ p ∈ S, (t:ℝ)^2 / (p:ℝ)^2 := by
      refine sum_congr rfl fun S hS => ?_
      rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hS).2]
      simp [modulus, Nat.cast_prod, div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun S hS => mem_powerset.mpr (mem_powersetCard.mp hS).1
      · intro S _ _
        exact prod_nonneg fun i _ => by positivity

/-- An explicit bound independent of the set of odd primes. -/
theorem temporary_decay (P : Finset ℕ) (good : Valid P) (shift r m : ℕ)
    (hr : 2^m ≤ r) :
    ((cells P shift r).card : ℝ) / modulus P ≤ (16 / ((m:ℝ)+1))^(m+1) := by
  apply (temporary_fraction P good shift r m hr).trans
  let t := m+1
  have pos : 0 < (t:ℝ) := by unfold t; positivity
  have fac : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
  rw [show (m:ℝ) + 1 = (t:ℝ) by simp [t], div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((t:ℝ)^t * ∑ S ∈ P.powersetCard t, (1:ℝ) / modulus S) * (t:ℝ)^t := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right fac
      exact sum_nonneg fun _ _ => by positivity
    _ = ((t:ℝ)^2)^t * (∑ S ∈ P.powersetCard t, (1:ℝ) / modulus S) := by
      rw [← pow_mul,mul_comm 2,pow_mul]
      ring
    _ ≤ _ := symmetric_bound P good t

end PowerRemainders.Screen

#print axioms PowerRemainders.Screen.temporary_decay
