import Mathlib

/-!
# A squarefree 127-bit integer with first squarefree remainder at exponent 26

For each exponent i from 0 to 25, N - 2^i is positive and has a
nontrivial square divisor. N - 2^26 is positive and squarefree. We
bound the least odd witnesses for A377587 through 25. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Shifts25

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

def N : ℕ := 118243799041057426178634083173305874841

theorem size : 2^126 ≤ N ∧ N < 2^127 ∧ N < 2^128 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 25 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 24
    ![3, 7, 89, 5, 31, 59, 3, 53, 29, 11, 43, 41, 3, 47, 61, 13, 23, 37, 3, 17, 19, 67, 7, 5, 3] (by decide +kernel)
  intro i _ bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 2) (by decide) (by decide +kernel)
  exact pos i (by omega) bi

theorem positive (i : ℕ) (hi : i ≤ 25) : 0 < N - 2^i := by
  have h : (2 : ℕ)^i ≤ 2^25 := Nat.pow_le_pow_right (by decide) hi
  have h' : 2^25 < N := by decide +kernel
  omega

theorem upper {r : ℕ} (hr : r ≤ 25) :
    ∃ m ≤ 118243799041057426178634083173305874841, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (n := N) ⟨by decide, Nat.odd_iff.mpr (by decide),
    fun i hi bi => bad i (by omega) (bi.trans hr)⟩

/-- Any representation in the specified exponent convention needs a large shift. -/
theorem needed {s i : ℕ} (hi : 0 ≤ i) (hs : Squarefree s) (e : N = s + 2^i) : 26 ≤ i := by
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

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p479 : Nat.Prime 479 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p983 : Nat.Prime 983 := by norm_num

private theorem p149417 : Nat.Prime 149417 := by
  apply certificate 149417 3 18 [2, 2, 2, 19, 983]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p19 (cons_prime p983 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p6574349 : Nat.Prime 6574349 := by
  apply certificate 6574349 2 23 [2, 2, 11, 149417]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p149417 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p13148699 : Nat.Prime 13148699 := by
  apply certificate 13148699 2 24 [2, 6574349]
  · exact (cons_prime p2 (cons_prime p6574349 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p184081787 : Nat.Prime 184081787 := by
  apply certificate 184081787 2 28 [2, 7, 13148699]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p13148699 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p3527 : Nat.Prime 3527 := by
  apply certificate 3527 5 12 [2, 41, 43]
  · exact (cons_prime p2 (cons_prime p41 (cons_prime p43 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p45233 : Nat.Prime 45233 := by
  apply certificate 45233 3 16 [2, 2, 2, 2, 11, 257]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p257 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4786103731 : Nat.Prime 4786103731 := by
  apply certificate 4786103731 2 33 [2, 3, 5, 3527, 45233]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p3527 (cons_prime p45233 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p641 : Nat.Prime 641 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p57041 : Nat.Prime 57041 := by
  apply certificate 57041 11 16 [2, 2, 2, 2, 5, 23, 31]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p23 (cons_prime p31 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p114083 : Nat.Prime 114083 := by
  apply certificate 114083 2 17 [2, 57041]
  · exact (cons_prime p2 (cons_prime p57041 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p18428055157 : Nat.Prime 18428055157 := by
  apply certificate 18428055157 2 35 [2, 2, 3, 3, 7, 641, 114083]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p641 (cons_prime p114083 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p184280551571 : Nat.Prime 184280551571 := by
  apply certificate 184280551571 2 38 [2, 5, 18428055157]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p18428055157 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p18370000980225672665460029 : Nat.Prime 18370000980225672665460029 := by
  apply certificate 18370000980225672665460029 3 84 [2, 2, 41, 127, 4786103731, 184280551571]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p41 (cons_prime p127 (cons_prime p4786103731 (cons_prime p184280551571 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_squarefree : Squarefree N := by
  change Squarefree (118243799041057426178634083173305874841 : ℕ)
  rw [show (118243799041057426178634083173305874841 : ℕ) = 73 * 1619778069055581180529234016072683217 from rfl]
  refine (Nat.squarefree_mul (m := 73) (n := 1619778069055581180529234016072683217) (by decide +kernel)).2 ⟨square_free_of_prime p73,?_⟩
  rw [show (1619778069055581180529234016072683217 : ℕ) = 479 * 3381582607631693487534935315391823 from rfl]
  refine (Nat.squarefree_mul (m := 479) (n := 3381582607631693487534935315391823) (by decide +kernel)).2 ⟨square_free_of_prime p479,?_⟩
  rw [show (3381582607631693487534935315391823 : ℕ) = 184081787 * 18370000980225672665460029 from rfl]
  refine (Nat.squarefree_mul (m := 184081787) (n := 18370000980225672665460029) (by decide +kernel)).2 ⟨square_free_of_prime p184081787,?_⟩
  exact square_free_of_prime p18370000980225672665460029

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p19751 : Nat.Prime 19751 := by
  apply certificate 19751 7 15 [2, 5, 5, 5, 79]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p5 (cons_prime p79 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p30727 : Nat.Prime 30727 := by
  apply certificate 30727 3 15 [2, 3, 3, 3, 569]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p569 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2888339 : Nat.Prime 2888339 := by
  apply certificate 2888339 2 22 [2, 47, 30727]
  · exact (cons_prime p2 (cons_prime p47 (cons_prime p30727 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p138640273 : Nat.Prime 138640273 := by
  apply certificate 138640273 5 28 [2, 2, 2, 2, 3, 2888339]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p2888339 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p5137021 : Nat.Prime 5137021 := by
  apply certificate 5137021 10 23 [2, 2, 3, 3, 3, 3, 3, 5, 7, 151]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p7 (cons_prime p151 no_primes))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2161 : Nat.Prime 2161 := by
  apply certificate 2161 23 12 [2, 2, 2, 2, 3, 3, 3, 5]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5413 : Nat.Prime 5413 := by
  apply certificate 5413 5 13 [2, 2, 3, 11, 41]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p41 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p102593 : Nat.Prime 102593 := by
  apply certificate 102593 3 17 [2, 2, 2, 2, 2, 2, 7, 229]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p229 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p205187 : Nat.Prime 205187 := by
  apply certificate 205187 2 18 [2, 102593]
  · exact (cons_prime p2 (cons_prime p102593 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p48003469923821 : Nat.Prime 48003469923821 := by
  apply certificate 48003469923821 2 46 [2, 2, 5, 2161, 5413, 205187]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p2161 (cons_prime p5413 (cons_prime p205187 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p6168816344117566521060857 : Nat.Prime 6168816344117566521060857 := by
  apply certificate 6168816344117566521060857 3 83 [2, 2, 2, 53, 59, 5137021, 48003469923821]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p53 (cons_prime p59 (cons_prime p5137021 (cons_prime p48003469923821 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^26) := by
  change Squarefree (118243799041057426178634083173238765977 : ℕ)
  rw [show (118243799041057426178634083173238765977 : ℕ) = 7 * 16891971291579632311233440453319823711 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 16891971291579632311233440453319823711) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  rw [show (16891971291579632311233440453319823711 : ℕ) = 19751 * 855246382035321366575537464093961 from rfl]
  refine (Nat.squarefree_mul (m := 19751) (n := 855246382035321366575537464093961) (by decide +kernel)).2 ⟨square_free_of_prime p19751,?_⟩
  rw [show (855246382035321366575537464093961 : ℕ) = 138640273 * 6168816344117566521060857 from rfl]
  refine (Nat.squarefree_mul (m := 138640273) (n := 6168816344117566521060857) (by decide +kernel)).2 ⟨square_free_of_prime p138640273,?_⟩
  exact square_free_of_prime p6168816344117566521060857

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^26) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 26 ≤ i := by
  have h : 2^26 < N := by decide +kernel
  refine ⟨⟨N - 2^26, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Shifts25

#print axioms Shifts25.size
#print axioms Shifts25.positive
#print axioms Shifts25.N_squarefree
#print axioms Shifts25.upper
#print axioms Shifts25.first_success
