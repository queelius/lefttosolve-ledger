import Mathlib

/-!
# A prime 128-bit integer with first squarefree remainder at exponent 24

For each exponent i from 0 to 23, N - 2^i is positive and has a
nontrivial square divisor. N - 2^24 is positive and squarefree. We
bound the least odd witnesses for A377587 through 23. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Mod7Prime23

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

def N : ℕ := 186029201389631469777907725060177639451

theorem size : 2^127 ≤ N ∧ N < 2^128 ∧ N < 2^128 ∧ N % 36 = 7 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 23 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 22
    ![43, 7, 113, 3, 23, 83, 37, 31, 11, 3, 61, 53, 17, 29, 19, 3, 47, 59, 41, 5, 13, 3, 7] (by decide +kernel)
  intro i _ bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 5) (by decide) (by decide +kernel)
  exact pos i (by omega) bi

theorem positive (i : ℕ) (hi : i ≤ 23) : 0 < N - 2^i := by
  have h : (2 : ℕ)^i ≤ 2^23 := Nat.pow_le_pow_right (by decide) hi
  have h' : 2^23 < N := by decide +kernel
  omega

theorem upper {r : ℕ} (hr : r ≤ 23) :
    ∃ m ≤ 186029201389631469777907725060177639451, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (n := N) ⟨by decide, Nat.odd_iff.mpr (by decide),
    fun i hi bi => bad i (by omega) (bi.trans hr)⟩

/-- Any representation in the specified exponent convention needs a large shift. -/
theorem needed {s i : ℕ} (hi : 0 ≤ i) (hs : Squarefree s) (e : N = s + 2^i) : 24 ≤ i := by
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

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p11393 : Nat.Prime 11393 := by
  apply certificate 11393 3 14 [2, 2, 2, 2, 2, 2, 2, 89]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p89 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p10601 : Nat.Prime 10601 := by
  apply certificate 10601 3 14 [2, 2, 2, 5, 5, 53]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p53 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p84809 : Nat.Prime 84809 := by
  apply certificate 84809 3 17 [2, 2, 2, 10601]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p10601 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p59709606833 : Nat.Prime 59709606833 := by
  apply certificate 59709606833 3 36 [2, 2, 2, 2, 79, 557, 84809]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p79 (cons_prime p557 (cons_prime p84809 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p632501 : Nat.Prime 632501 := by
  apply certificate 632501 10 20 [2, 2, 5, 5, 5, 5, 11, 23]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p5 (cons_prime p5 (cons_prime p11 (cons_prime p23 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p31397 : Nat.Prime 31397 := by
  apply certificate 31397 2 15 [2, 2, 47, 167]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p47 (cons_prime p167 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p7032929 : Nat.Prime 7032929 := by
  apply certificate 7032929 3 23 [2, 2, 2, 2, 2, 7, 31397]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p31397 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p364763439285178001 : Nat.Prime 364763439285178001 := by
  apply certificate 364763439285178001 3 59 [2, 2, 2, 2, 5, 5, 5, 41, 632501, 7032929]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p5 (cons_prime p41 (cons_prime p632501 (cons_prime p7032929 no_primes))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1240194675930876465186051500401184263 : Nat.Prime 1240194675930876465186051500401184263 := by
  apply certificate 1240194675930876465186051500401184263 3 120 [2, 3, 7, 7, 17, 11393, 59709606833, 364763439285178001]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p7 (cons_prime p17 (cons_prime p11393 (cons_prime p59709606833 (cons_prime p364763439285178001 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p186029201389631469777907725060177639451 : Nat.Prime 186029201389631469777907725060177639451 := by
  apply certificate 186029201389631469777907725060177639451 2 128 [2, 3, 5, 5, 1240194675930876465186051500401184263]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p1240194675930876465186051500401184263 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_prime : Nat.Prime N := p186029201389631469777907725060177639451

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p3907 : Nat.Prime 3907 := by
  apply certificate 3907 2 12 [2, 3, 3, 7, 31]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p31 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p2399 : Nat.Prime 2399 := by
  apply certificate 2399 11 12 [2, 11, 109]
  · exact (cons_prime p2 (cons_prime p11 (cons_prime p109 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4799 : Nat.Prime 4799 := by
  apply certificate 4799 7 13 [2, 2399]
  · exact (cons_prime p2 (cons_prime p2399 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p815831 : Nat.Prime 815831 := by
  apply certificate 815831 14 20 [2, 5, 17, 4799]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p17 (cons_prime p4799 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p12043 : Nat.Prime 12043 := by
  apply certificate 12043 2 14 [2, 3, 3, 3, 223]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p223 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p289033 : Nat.Prime 289033 := by
  apply certificate 289033 5 19 [2, 2, 2, 3, 12043]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p12043 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p651480383 : Nat.Prime 651480383 := by
  apply certificate 651480383 7 30 [2, 7, 7, 23, 289033]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p7 (cons_prime p23 (cons_prime p289033 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p321831309203 : Nat.Prime 321831309203 := by
  apply certificate 321831309203 2 39 [2, 13, 19, 651480383]
  · exact (cons_prime p2 (cons_prime p13 (cons_prime p19 (cons_prime p651480383 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p52529 : Nat.Prime 52529 := by
  apply certificate 52529 3 16 [2, 2, 2, 2, 7, 7, 67]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p7 (cons_prime p67 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p8054271571 : Nat.Prime 8054271571 := by
  apply certificate 8054271571 10 33 [2, 3, 5, 19, 269, 52529]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p19 (cons_prime p269 (cons_prime p52529 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p12089767690390699 : Nat.Prime 12089767690390699 := by
  apply certificate 12089767690390699 11 54 [2, 3, 3, 3, 7, 11, 19, 19, 8054271571]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p11 (cons_prime p19 (cons_prime p19 (cons_prime p8054271571 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^24) := by
  change Squarefree (186029201389631469777907725060160862235 : ℕ)
  rw [show (186029201389631469777907725060160862235 : ℕ) = 3 * 62009733796543823259302575020053620745 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 62009733796543823259302575020053620745) (by decide +kernel)).2 ⟨square_free_of_prime p3,?_⟩
  rw [show (62009733796543823259302575020053620745 : ℕ) = 5 * 12401946759308764651860515004010724149 from rfl]
  refine (Nat.squarefree_mul (m := 5) (n := 12401946759308764651860515004010724149) (by decide +kernel)).2 ⟨square_free_of_prime p5,?_⟩
  rw [show (12401946759308764651860515004010724149 : ℕ) = 3907 * 3174288906912916470913876376762407 from rfl]
  refine (Nat.squarefree_mul (m := 3907) (n := 3174288906912916470913876376762407) (by decide +kernel)).2 ⟨square_free_of_prime p3907,?_⟩
  rw [show (3174288906912916470913876376762407 : ℕ) = 815831 * 3890865763758568221744302897 from rfl]
  refine (Nat.squarefree_mul (m := 815831) (n := 3890865763758568221744302897) (by decide +kernel)).2 ⟨square_free_of_prime p815831,?_⟩
  rw [show (3890865763758568221744302897 : ℕ) = 321831309203 * 12089767690390699 from rfl]
  refine (Nat.squarefree_mul (m := 321831309203) (n := 12089767690390699) (by decide +kernel)).2 ⟨square_free_of_prime p321831309203,?_⟩
  exact square_free_of_prime p12089767690390699

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^24) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 24 ≤ i := by
  have h : 2^24 < N := by decide +kernel
  refine ⟨⟨N - 2^24, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Mod7Prime23

#print axioms Mod7Prime23.size
#print axioms Mod7Prime23.positive
#print axioms Mod7Prime23.N_prime
#print axioms Mod7Prime23.upper
#print axioms Mod7Prime23.first_success
