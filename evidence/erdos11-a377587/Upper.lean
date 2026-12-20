import Mathlib

/-!
Explicit lower limits on the exponent required for the squarefree + power
of two problem. All numerical checks below are ordinary kernel reductions.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
-/

namespace PowerRemainders

/-- Failure of the positive exponents 1 through k, with n > 1 odd. -/
def Miss (k n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ Squarefree (n - 2^i)

/-- A certificate for a finite upper bound on the corresponding A377587 entry. -/
theorem bound {k n : ℕ} (h : Miss k n) :
    ∃ m ≤ n, Miss k m ∧ ∀ a, Miss k a → m ≤ a := by
  classical
  have ex : ∃ m, Miss k m := ⟨n,h⟩
  exact ⟨Nat.find ex,Nat.find_min' ex h,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩

theorem miss_of_zero {k n : ℕ} (u : 1 < n) (o : n % 2 = 1)
    (h : ∀ i ≤ k, ¬ Squarefree (n - 2^i)) : Miss k n :=
  ⟨u,Nat.odd_iff.mpr o,fun i _ => h i⟩

theorem no_sum {k n : ℕ} (h : ∀ i ≤ k, ¬ Squarefree (n - 2^i))
    {s i : ℕ} (hs : Squarefree s) (e : n = s + 2^i) : k < i := by
  by_contra! b
  exact h i b (by simpa [e] using hs)

private theorem fails {n d : ℕ} (lt : 1 < d) (h : d*d ∣ n) : ¬ Squarefree n := by
  intro hf
  have := Nat.isUnit_iff.mp (hf d h)
  omega

private theorem check_list (n k : ℕ) (d : Fin (k+1) → ℕ)
    (check : ∀ j, 1 < d j ∧ d j * d j ∣ n - 2^((j : Fin (k+1)).val+1)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ k+1 → ¬ Squarefree (n - 2^i) := by
  rintro (_|j) h b
  · omega
  obtain ⟨lt,dvd⟩ := check ⟨j,by omega⟩
  exact fails lt dvd

/-- Positive exponents, as in OEIS A377587. -/
def N : ℕ := 5570800711667488571843

theorem first_seventeen : Miss 17 N := by
  refine ⟨by decide, Nat.odd_iff.mpr (by decide), ?_⟩
  exact check_list N 16
    ![3,53,11,7,61,19,3,31,43,13,67,17,3,37,5,23,47] (by decide)

theorem upper_seventeen :
    ∃ m ≤ 5570800711667488571843, Miss 17 m ∧ ∀ a, Miss 17 a → m ≤ a :=
  bound first_seventeen

theorem upper_sixteen :
    ∃ m ≤ 5570800711667488571843, Miss 16 m ∧ ∀ a, Miss 16 a → m ≤ a :=
  bound ⟨first_seventeen.1,first_seventeen.2.1,
    fun i hi bi => first_seventeen.2.2 i hi (by omega)⟩

/-- Allowing exponent zero, as in the Formal Conjectures statement. -/
def Z : ℕ := 69745347826230911880161

theorem zero_to_sixteen : ∀ i ≤ 16, ¬ Squarefree (Z - 2^i) := by
  have pos := check_list Z 15
    ![3,43,17,47,7,13,3,31,11,37,19,29,3,23,53,5] (by decide)
  intro i bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 2) (by decide) (by decide)
  exact pos i (by omega) bi

theorem exponent_lower_bound :
    1 < Z ∧ Odd Z ∧ ∀ s i : ℕ, Squarefree s → Z = s + 2^i → 16 < i :=
  ⟨by decide,Nat.odd_iff.mpr (by decide),fun _ _ => no_sum zero_to_sixteen⟩

end PowerRemainders
#print axioms PowerRemainders.upper_seventeen
#print axioms PowerRemainders.upper_sixteen
#print axioms PowerRemainders.exponent_lower_bound
