import Mathlib

/-!
# A squarefree 128-bit integer with first squarefree remainder at exponent 27

For each exponent i from 0 to 26, N - 2^i is positive and has a
nontrivial square divisor. N - 2^27 is positive and squarefree. We
bound the least odd witnesses for A377587 through 26. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Both26

/-- Failure of the positive exponents 1 through k, with n > 1 odd. -/
def Miss (k n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ Squarefree (n - 2^i)

/-- A certificate for a finite upper bound on the corresponding A377587 entry. -/
theorem bound {k n : ℕ} (h : Miss k n) :
    ∃ m ≤ n, Miss k m ∧ ∀ a, Miss k a → m ≤ a := by
  classical
  have ex : ∃ m, Miss k m := ⟨n,h⟩
  exact ⟨Nat.find ex,Nat.find_min' ex h,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩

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

def N : ℕ := 269346887612255633939581572511688328277

theorem size : 2^127 ≤ N ∧ N < 2^128 ∧ N < 2^128 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 26 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 25
    ![5, 3, 7, 37, 67, 293, 11, 3, 13, 73, 19, 41, 29, 3, 53, 79, 47, 43, 23, 3, 5, 17, 31, 7, 61, 3] (by decide +kernel)
  intro i _ bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 2) (by decide) (by decide +kernel)
  exact pos i (by omega) bi

theorem positive (i : ℕ) (hi : i ≤ 26) : 0 < N - 2^i := by
  have h : (2 : ℕ)^i ≤ 2^26 := Nat.pow_le_pow_right (by decide) hi
  have h' : 2^26 < N := by decide +kernel
  omega

theorem upper {r : ℕ} (hr : r ≤ 26) :
    ∃ m ≤ 269346887612255633939581572511688328277, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (n := N) ⟨by decide, Nat.odd_iff.mpr (by decide),
    fun i hi bi => bad i (by omega) (bi.trans hr)⟩

/-- Any representation in the specified exponent convention needs a large shift. -/
theorem needed {s i : ℕ} (hi : 0 ≤ i) (hs : Squarefree s) (e : N = s + 2^i) : 27 ≤ i := by
  by_contra! h
  exact bad i hi (by omega) (by simpa [e] using hs)

private def power (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | bits + 1, e =>
    let s := power a p bits (e/2)
    (s * s * (if e%2=1 then a else 1)) % p

private lemma power_cast (a p bits e : ℕ) (h : e < 2^bits) :
    (power a p bits e : ZMod p) = (a : ZMod p)^e := by
  induction bits generalizing e with
  | zero =>
    rw [pow_zero] at h
    have : e = 0 := by omega
    simp [this,power]
  | succ b ih =>
    rw [pow_succ] at h
    have t := ih (e/2) (by omega)
    simp only [power,ZMod.natCast_mod,Nat.cast_mul,t,← pow_add]
    split_ifs with r
    · rw [← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
    · rw [Nat.cast_one,mul_one, show e / 2 + e / 2 = e by omega]

private lemma power_ne (a p bits e : ℕ) (h : e < 2^bits)
    (bad : power a p bits e % p ≠ 1 % p) : (a : ZMod p)^e ≠ 1 := by
  intro h'
  rw [← power_cast a p bits e h,← Nat.cast_one (R := ZMod p)] at h'
  exact bad ((ZMod.natCast_eq_natCast_iff _ _ _).mp h')

private lemma member {q : ℕ} (pq : q.Prime) (ps : List ℕ)
    (prime : ∀ p ∈ ps, p.Prime) (h : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (pq.not_dvd_one (by simpa using h)).elim
  | cons p ps ih =>
    rw [List.prod_cons, pq.dvd_mul] at h
    rcases h with left|right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pq (prime p (by simp))).mp left))
    exact List.mem_cons.mpr (.inr (ih (fun u hu => prime u (by simp [hu])) right))

private lemma certificate (p a bits : ℕ) (ps : List ℕ)
    (prime : ∀ q ∈ ps, q.Prime)
    (prod : ps.prod = p-1)
    (lt : p-1 < 2^bits)
    (yes : power a p bits (p-1) = 1)
    (no : ∀ q ∈ ps, power a p bits ((p-1)/q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← power_cast a p bits (p-1) lt,yes,Nat.cast_one]
  intro q pq h
  apply power_ne a p bits _ (lt_of_le_of_lt (Nat.div_le_self _ _) lt)
  exact no q (member pq ps prime (prod.symm ▸ h))

private lemma square_free_of_prime {p : ℕ} (h : Nat.Prime p) : Squarefree p :=
  h.prime.squarefree

private lemma cons_prime {x : ℕ} {xs : List ℕ} (h : Nat.Prime x)
    (t : ∀ p ∈ xs, Nat.Prime p) : ∀ p ∈ x::xs, Nat.Prime p := by
  exact List.forall_mem_cons.mpr ⟨h,t⟩

private lemma no_primes : ∀ p ∈ ([] : List ℕ), Nat.Prime p := by simp

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p91141 : Nat.Prime 91141 := by
  apply certificate 91141 6 17 [2, 2, 3, 5, 7, 7, 31]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p7 (cons_prime p7 (cons_prime p31 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1640539 : Nat.Prime 1640539 := by
  apply certificate 1640539 2 21 [2, 3, 3, 91141]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p91141 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p418580244773 : Nat.Prime 418580244773 := by
  apply certificate 418580244773 2 39 [2, 2, 227, 281, 1640539]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p227 (cons_prime p281 (cons_prime p1640539 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p837160489547 : Nat.Prime 837160489547 := by
  apply certificate 837160489547 2 40 [2, 418580244773]
  · exact (cons_prime p2 (cons_prime p418580244773 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p2741 : Nat.Prime 2741 := by
  apply certificate 2741 2 12 [2, 2, 5, 137]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p137 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p30529 : Nat.Prime 30529 := by
  apply certificate 30529 13 15 [2, 2, 2, 2, 2, 2, 3, 3, 53]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p53 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p653686949 : Nat.Prime 653686949 := by
  apply certificate 653686949 2 30 [2, 2, 53, 101, 30529]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p53 (cons_prime p101 (cons_prime p30529 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p701 : Nat.Prime 701 := by norm_num

private theorem p12619 : Nat.Prime 12619 := by
  apply certificate 12619 2 14 [2, 3, 3, 701]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p701 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p27938467 : Nat.Prime 27938467 := by
  apply certificate 27938467 3 25 [2, 3, 3, 3, 41, 12619]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p41 (cons_prime p12619 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p279384671 : Nat.Prime 279384671 := by
  apply certificate 279384671 11 29 [2, 5, 27938467]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p27938467 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p13410464209 : Nat.Prime 13410464209 := by
  apply certificate 13410464209 22 34 [2, 2, 2, 2, 3, 279384671]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p279384671 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p321738652236207711382298591 : Nat.Prime 321738652236207711382298591 := by
  apply certificate 321738652236207711382298591 7 89 [2, 5, 13, 103, 2741, 653686949, 13410464209]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p13 (cons_prime p103 (cons_prime p2741 (cons_prime p653686949 (cons_prime p13410464209 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_squarefree : Squarefree N := by
  change Squarefree (269346887612255633939581572511688328277 : ℕ)
  rw [show (269346887612255633939581572511688328277 : ℕ) = 837160489547 * 321738652236207711382298591 from rfl]
  refine (Nat.squarefree_mul (m := 837160489547) (n := 321738652236207711382298591) (by decide +kernel)).2 ⟨square_free_of_prime p837160489547,?_⟩
  exact square_free_of_prime p321738652236207711382298591

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p1249 : Nat.Prime 1249 := by
  apply certificate 1249 7 11 [2, 2, 2, 2, 2, 3, 13]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p13 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4001 : Nat.Prime 4001 := by
  apply certificate 4001 3 12 [2, 2, 2, 2, 2, 5, 5, 5]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p5 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p172717 : Nat.Prime 172717 := by
  apply certificate 172717 2 18 [2, 2, 3, 37, 389]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p37 (cons_prime p389 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p690869 : Nat.Prime 690869 := by
  apply certificate 690869 2 20 [2, 2, 172717]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p172717 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1117 : Nat.Prime 1117 := by
  apply certificate 1117 2 11 [2, 2, 3, 3, 31]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p31 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p6703 : Nat.Prime 6703 := by
  apply certificate 6703 5 13 [2, 3, 1117]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p1117 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p7213 : Nat.Prime 7213 := by
  apply certificate 7213 5 13 [2, 2, 3, 601]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p601 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p984850751 : Nat.Prime 984850751 := by
  apply certificate 984850751 19 30 [2, 5, 5, 5, 13, 19, 41, 389]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p5 (cons_prime p13 (cons_prime p19 (cons_prime p41 (cons_prime p389 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p25606119527 : Nat.Prime 25606119527 := by
  apply certificate 25606119527 5 35 [2, 13, 984850751]
  · exact (cons_prime p2 (cons_prime p13 (cons_prime p984850751 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p36939388029650201 : Nat.Prime 36939388029650201 := by
  apply certificate 36939388029650201 11 56 [2, 2, 2, 5, 5, 7213, 25606119527]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p7213 (cons_prime p25606119527 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1013198505903553756563877 : Nat.Prime 1013198505903553756563877 := by
  apply certificate 1013198505903553756563877 2 80 [2, 2, 3, 11, 31, 6703, 36939388029650201]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p31 (cons_prime p6703 (cons_prime p36939388029650201 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^27) := by
  change Squarefree (269346887612255633939581572511554110549 : ℕ)
  rw [show (269346887612255633939581572511554110549 : ℕ) = 7 * 38478126801750804848511653215936301507 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 38478126801750804848511653215936301507) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  rw [show (38478126801750804848511653215936301507 : ℕ) = 11 * 3498011527431891349864695746903300137 from rfl]
  refine (Nat.squarefree_mul (m := 11) (n := 3498011527431891349864695746903300137) (by decide +kernel)).2 ⟨square_free_of_prime p11,?_⟩
  rw [show (3498011527431891349864695746903300137 : ℕ) = 1249 * 2800649741738904203254360085591113 from rfl]
  refine (Nat.squarefree_mul (m := 1249) (n := 2800649741738904203254360085591113) (by decide +kernel)).2 ⟨square_free_of_prime p1249,?_⟩
  rw [show (2800649741738904203254360085591113 : ℕ) = 4001 * 699987438575082280243529139113 from rfl]
  refine (Nat.squarefree_mul (m := 4001) (n := 699987438575082280243529139113) (by decide +kernel)).2 ⟨square_free_of_prime p4001,?_⟩
  rw [show (699987438575082280243529139113 : ℕ) = 690869 * 1013198505903553756563877 from rfl]
  refine (Nat.squarefree_mul (m := 690869) (n := 1013198505903553756563877) (by decide +kernel)).2 ⟨square_free_of_prime p690869,?_⟩
  exact square_free_of_prime p1013198505903553756563877

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^27) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 27 ≤ i := by
  have h : 2^27 < N := by decide +kernel
  refine ⟨⟨N - 2^27, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Both26

#print axioms Both26.size
#print axioms Both26.positive
#print axioms Both26.N_squarefree
#print axioms Both26.upper
#print axioms Both26.first_success
