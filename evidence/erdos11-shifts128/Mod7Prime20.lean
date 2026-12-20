import Mathlib

/-!
# A prime 126-bit integer with first squarefree remainder at exponent 21

For each exponent i from 0 to 20, N - 2^i is positive and has a
nontrivial square divisor. N - 2^21 is positive and squarefree. We
bound the least odd witnesses for A377587 through 20. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Mod7Prime20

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

def N : ℕ := 55835018175591805415395492582985737051

theorem size : 2^125 ≤ N ∧ N < 2^126 ∧ N < 2^128 ∧ N % 36 = 7 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 20 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 19
    ![7, 71, 61, 3, 19, 59, 41, 31, 37, 3, 11, 13, 23, 43, 47, 3, 17, 29, 53, 5] (by decide +kernel)
  intro i _ bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 5) (by decide) (by decide +kernel)
  exact pos i (by omega) bi

theorem positive (i : ℕ) (hi : i ≤ 20) : 0 < N - 2^i := by
  have h : (2 : ℕ)^i ≤ 2^20 := Nat.pow_le_pow_right (by decide) hi
  have h' : 2^20 < N := by decide +kernel
  omega

theorem upper {r : ℕ} (hr : r ≤ 20) :
    ∃ m ≤ 55835018175591805415395492582985737051, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (n := N) ⟨by decide, Nat.odd_iff.mpr (by decide),
    fun i hi bi => bad i (by omega) (bi.trans hr)⟩

/-- Any representation in the specified exponent convention needs a large shift. -/
theorem needed {s i : ℕ} (hi : 0 ≤ i) (hs : Squarefree s) (e : N = s + 2^i) : 21 ≤ i := by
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

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p7853 : Nat.Prime 7853 := by
  apply certificate 7853 2 13 [2, 2, 13, 151]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p13 (cons_prime p151 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p31147 : Nat.Prime 31147 := by
  apply certificate 31147 2 15 [2, 3, 29, 179]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p29 (cons_prime p179 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p747529 : Nat.Prime 747529 := by
  apply certificate 747529 14 20 [2, 2, 2, 3, 31147]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p31147 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p683 : Nat.Prime 683 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p2309 : Nat.Prime 2309 := by
  apply certificate 2309 2 12 [2, 2, 577]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p577 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by
  apply certificate 1327 3 11 [2, 3, 13, 17]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p13 (cons_prime p17 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p364871921 : Nat.Prime 364871921 := by
  apply certificate 364871921 3 29 [2, 2, 2, 2, 5, 7, 491, 1327]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p7 (cons_prime p491 (cons_prime p1327 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p32223529430248073 : Nat.Prime 32223529430248073 := by
  apply certificate 32223529430248073 3 55 [2, 2, 2, 7, 683, 2309, 364871921]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p683 (cons_prime p2309 (cons_prime p364871921 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p113433139406241545582309 : Nat.Prime 113433139406241545582309 := by
  apply certificate 113433139406241545582309 2 77 [2, 2, 23, 83, 461, 32223529430248073]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p23 (cons_prime p83 (cons_prime p461 (cons_prime p32223529430248073 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p55835018175591805415395492582985737051 : Nat.Prime 55835018175591805415395492582985737051 := by
  apply certificate 55835018175591805415395492582985737051 7 126 [2, 3, 5, 5, 13, 43, 7853, 747529, 113433139406241545582309]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p13 (cons_prime p43 (cons_prime p7853 (cons_prime p747529 (cons_prime p113433139406241545582309 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_prime : Nat.Prime N := p55835018175591805415395492582985737051

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p5237 : Nat.Prime 5237 := by
  apply certificate 5237 3 13 [2, 2, 7, 11, 17]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p11 (cons_prime p17 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p2699 : Nat.Prime 2699 := by
  apply certificate 2699 2 12 [2, 19, 71]
  · exact (cons_prime p2 (cons_prime p19 (cons_prime p71 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1138979 : Nat.Prime 1138979 := by
  apply certificate 1138979 2 21 [2, 211, 2699]
  · exact (cons_prime p2 (cons_prime p211 (cons_prime p2699 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p13667749 : Nat.Prime 13667749 := by
  apply certificate 13667749 2 24 [2, 2, 3, 1138979]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p1138979 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p143156003027 : Nat.Prime 143156003027 := by
  apply certificate 143156003027 2 38 [2, 5237, 13667749]
  · exact (cons_prime p2 (cons_prime p5237 (cons_prime p13667749 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p1613 : Nat.Prime 1613 := by
  apply certificate 1613 3 11 [2, 2, 13, 31]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p13 (cons_prime p31 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p1103 : Nat.Prime 1103 := by
  apply certificate 1103 5 11 [2, 19, 29]
  · exact (cons_prime p2 (cons_prime p19 (cons_prime p29 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3907439269 : Nat.Prime 3907439269 := by
  apply certificate 3907439269 7 32 [2, 2, 3, 31, 89, 107, 1103]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p31 (cons_prime p89 (cons_prime p107 (cons_prime p1103 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p1669 : Nat.Prime 1669 := by
  apply certificate 1669 2 11 [2, 2, 3, 139]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p139 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p56747 : Nat.Prime 56747 := by
  apply certificate 56747 2 16 [2, 17, 1669]
  · exact (cons_prime p2 (cons_prime p17 (cons_prime p1669 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p95675443 : Nat.Prime 95675443 := by
  apply certificate 95675443 3 27 [2, 3, 281, 56747]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p281 (cons_prime p56747 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p956754431 : Nat.Prime 956754431 := by
  apply certificate 956754431 17 30 [2, 5, 95675443]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p95675443 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p57405265861 : Nat.Prime 57405265861 := by
  apply certificate 57405265861 6 36 [2, 2, 3, 5, 956754431]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p956754431 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p35457197993145102886897067 : Nat.Prime 35457197993145102886897067 := by
  apply certificate 35457197993145102886897067 2 85 [2, 7, 7, 1613, 3907439269, 57405265861]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p7 (cons_prime p1613 (cons_prime p3907439269 (cons_prime p57405265861 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^21) := by
  change Squarefree (55835018175591805415395492582983639899 : ℕ)
  rw [show (55835018175591805415395492582983639899 : ℕ) = 11 * 5075910743235618674126862962089421809 from rfl]
  refine (Nat.squarefree_mul (m := 11) (n := 5075910743235618674126862962089421809) (by decide +kernel)).2 ⟨square_free_of_prime p11,?_⟩
  rw [show (5075910743235618674126862962089421809 : ℕ) = 143156003027 * 35457197993145102886897067 from rfl]
  refine (Nat.squarefree_mul (m := 143156003027) (n := 35457197993145102886897067) (by decide +kernel)).2 ⟨square_free_of_prime p143156003027,?_⟩
  exact square_free_of_prime p35457197993145102886897067

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^21) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 21 ≤ i := by
  have h : 2^21 < N := by decide +kernel
  refine ⟨⟨N - 2^21, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Mod7Prime20

#print axioms Mod7Prime20.size
#print axioms Mod7Prime20.positive
#print axioms Mod7Prime20.N_prime
#print axioms Mod7Prime20.upper
#print axioms Mod7Prime20.first_success
