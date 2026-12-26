import OMAStatements.S_mo_421025
import Mathlib

open OMA.S_mo_421025 Polynomial

private lemma finset_sum_pow_char {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction_on with
  | empty =>
    simp [(Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

private lemma pow_prime_pow_sum {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ r) = ∑ i ∈ s, (f i) ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, finset_sum_pow_char p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]

private lemma sum_X_pow_eq {R : Type*} [CommSemiring R] {d : ℕ} (a : Fin d → ℕ) (n : ℕ) :
    (∑ j : Fin d, (X : R[X]) ^ a j) ^ n =
      ∑ f : Fin n → Fin d, (X : R[X]) ^ (∑ i : Fin n, a (f i)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)) _ _ ?_
    intro ⟨j, f⟩
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]

theorem OMA.solution : type_of% @OMA.S_mo_421025.main := by
  intro p hp r d a t
  have : Fact p.Prime := ⟨hp⟩
  let P : (ZMod p)[X] := ∑ j : Fin d, (X : (ZMod p)[X]) ^ a j
  have h1 : (P ^ (p ^ r)).coeff t = (outcomes a (p ^ r) t : ZMod p) := by
    have hexp : P ^ (p ^ r) =
        ∑ f : Fin (p ^ r) → Fin d, (X : (ZMod p)[X]) ^ (∑ i, a (f i)) :=
      sum_X_pow_eq (R := ZMod p) a (p ^ r)
    rw [hexp, finset_sum_coeff]
    simp only [coeff_X_pow, outcomes, Nat.cast_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : t = ∑ i, a (f i)
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : (P ^ (p ^ r)).coeff t = (constantOutcomes a (p ^ r) t : ZMod p) := by
    have hfr : P ^ (p ^ r) = ∑ j : Fin d, (X : (ZMod p)[X]) ^ (p ^ r * a j) := by
      dsimp only [P]
      rw [pow_prime_pow_sum p Finset.univ (fun j => (X : (ZMod p)[X]) ^ a j) r]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hfr, finset_sum_coeff]
    simp only [coeff_X_pow, constantOutcomes, Nat.cast_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : t = p ^ r * a j
    · simp [h]
    · simp [h, Ne.symm h]
  have heq : (outcomes a (p ^ r) t : ZMod p) = (constantOutcomes a (p ^ r) t : ZMod p) :=
    h1.symm.trans h2
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp heq
