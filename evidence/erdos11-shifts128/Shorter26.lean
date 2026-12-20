/- A smaller upper bound for A377587(26). This direct check only needs Lean.
   The list begins at exponent 0. The theorem includes positivity of all remainders.
   Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0. -/
import Init

namespace Shorter26

def N : Nat := 97525007016164598008703626625932955841

def divisor (k : Nat) : Nat :=
  [2, 7, 3, 23, 5, 19, 43, 139, 3, 107, 11, 71, 313, 17, 3, 41, 31, 59,
   29, 61, 3, 37, 7, 13, 5, 47, 3][k]?.getD 0

theorem size : N % 2 = 1 ∧ 2 ^ 126 ≤ N ∧ N < 2 ^ 127 := by decide +kernel

theorem all_shifts (k : Nat) (hk : k ≤ 26) :
    0 < N - 2 ^ k ∧ ∃ d : Nat, 1 < d ∧ d ^ 2 ∣ N - 2 ^ k := by
  have cert : ∀ i : Fin 27, 0 < N - 2 ^ i.val ∧
      1 < divisor i.val ∧ divisor i.val ^ 2 ∣ N - 2 ^ i.val := by decide +kernel
  have result := cert ⟨k, Nat.lt_succ_of_le hk⟩
  exact ⟨result.1, divisor k, result.2⟩

#print axioms size
#print axioms all_shifts

end Shorter26
