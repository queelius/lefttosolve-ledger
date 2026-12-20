import Mathlib

/-!
# A prime 127-bit integer with first squarefree remainder at exponent 26

For each exponent i from 0 to 25, N - 2^i is positive and has a
nontrivial square divisor. N - 2^26 is positive and squarefree. We
bound the least odd witnesses for A377587 through 25. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Prime25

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

def N : ℕ := 89796655434089388190762012458034636229

theorem size : 2^126 ≤ N ∧ N < 2^127 ∧ N < 2^128 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 25 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 24
    ![3, 5, 7, 73, 23, 101, 3, 19, 43, 17, 11, 29, 3, 31, 13, 59, 47, 37, 3, 53, 67, 5, 41, 7, 3] (by decide +kernel)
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
    ∃ m ≤ 89796655434089388190762012458034636229, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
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

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p509 : Nat.Prime 509 := by norm_num

private theorem p4073 : Nat.Prime 4073 := by
  apply certificate 4073 3 12 [2, 2, 2, 509]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p509 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p105899 : Nat.Prime 105899 := by
  apply certificate 105899 2 17 [2, 13, 4073]
  · exact (cons_prime p2 (cons_prime p13 (cons_prime p4073 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p268983461 : Nat.Prime 268983461 := by
  apply certificate 268983461 3 29 [2, 2, 5, 127, 105899]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p127 (cons_prime p105899 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p17981 : Nat.Prime 17981 := by
  apply certificate 17981 2 15 [2, 2, 5, 29, 31]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p29 (cons_prime p31 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p24971 : Nat.Prime 24971 := by
  apply certificate 24971 2 15 [2, 5, 11, 227]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p11 (cons_prime p227 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p10039 : Nat.Prime 10039 := by
  apply certificate 10039 3 14 [2, 3, 7, 239]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p239 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1124369 : Nat.Prime 1124369 := by
  apply certificate 1124369 6 21 [2, 2, 2, 2, 7, 10039]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p10039 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p505379129383 : Nat.Prime 505379129383 := by
  apply certificate 505379129383 3 39 [2, 3, 3, 24971, 1124369]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p24971 (cons_prime p1124369 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p720670638500159 : Nat.Prime 720670638500159 := by
  apply certificate 720670638500159 7 50 [2, 23, 31, 505379129383]
  · exact (cons_prime p2 (cons_prime p23 (cons_prime p31 (cons_prime p505379129383 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p38460494049343695192389959 : Nat.Prime 38460494049343695192389959 := by
  apply certificate 38460494049343695192389959 3 85 [2, 3, 3, 3, 3, 3, 31, 197, 17981, 720670638500159]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p31 (cons_prime p197 (cons_prime p17981 (cons_prime p720670638500159 no_primes))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p11922753155296545509640887291 : Nat.Prime 11922753155296545509640887291 := by
  apply certificate 11922753155296545509640887291 6 94 [2, 5, 31, 38460494049343695192389959]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p31 (cons_prime p38460494049343695192389959 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p89796655434089388190762012458034636229 : Nat.Prime 89796655434089388190762012458034636229 := by
  apply certificate 89796655434089388190762012458034636229 2 127 [2, 2, 7, 268983461, 11922753155296545509640887291]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p268983461 (cons_prime p11922753155296545509640887291 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_prime : Nat.Prime N := p89796655434089388190762012458034636229

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p1063 : Nat.Prime 1063 := by
  apply certificate 1063 3 11 [2, 3, 3, 59]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p59 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p1559 : Nat.Prime 1559 := by
  apply certificate 1559 19 11 [2, 19, 41]
  · exact (cons_prime p2 (cons_prime p19 (cons_prime p41 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p171491 : Nat.Prime 171491 := by
  apply certificate 171491 2 18 [2, 5, 11, 1559]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p11 (cons_prime p1559 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p2351 : Nat.Prime 2351 := by
  apply certificate 2351 13 12 [2, 5, 5, 47]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p47 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1979543 : Nat.Prime 1979543 := by
  apply certificate 1979543 5 21 [2, 421, 2351]
  · exact (cons_prime p2 (cons_prime p421 (cons_prime p2351 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p27713603 : Nat.Prime 27713603 := by
  apply certificate 27713603 2 25 [2, 7, 1979543]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p1979543 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3990758833 : Nat.Prime 3990758833 := by
  apply certificate 3990758833 7 32 [2, 2, 2, 2, 3, 3, 27713603]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p27713603 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p63852141329 : Nat.Prime 63852141329 := by
  apply certificate 63852141329 3 36 [2, 2, 2, 2, 3990758833]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3990758833 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p1361 : Nat.Prime 1361 := by
  apply certificate 1361 3 11 [2, 2, 2, 2, 5, 17]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p17 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p10889 : Nat.Prime 10889 := by
  apply certificate 10889 3 14 [2, 2, 2, 1361]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p1361 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p5503 : Nat.Prime 5503 := by
  apply certificate 5503 3 13 [2, 3, 7, 131]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p131 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p22013 : Nat.Prime 22013 := by
  apply certificate 22013 2 15 [2, 2, 5503]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5503 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p11538177875753 : Nat.Prime 11538177875753 := by
  apply certificate 11538177875753 3 44 [2, 2, 2, 11, 547, 10889, 22013]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p547 (cons_prime p10889 (cons_prime p22013 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4776805640561743 : Nat.Prime 4776805640561743 := by
  apply certificate 4776805640561743 5 53 [2, 3, 3, 23, 11538177875753]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p23 (cons_prime p11538177875753 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^26) := by
  change Squarefree (89796655434089388190762012457967527365 : ℕ)
  rw [show (89796655434089388190762012457967527365 : ℕ) = 5 * 17959331086817877638152402491593505473 from rfl]
  refine (Nat.squarefree_mul (m := 5) (n := 17959331086817877638152402491593505473) (by decide +kernel)).2 ⟨square_free_of_prime p5,?_⟩
  rw [show (17959331086817877638152402491593505473 : ℕ) = 17 * 1056431240401051625773670734799617969 from rfl]
  refine (Nat.squarefree_mul (m := 17) (n := 1056431240401051625773670734799617969) (by decide +kernel)).2 ⟨square_free_of_prime p17,?_⟩
  rw [show (1056431240401051625773670734799617969 : ℕ) = 19 * 55601644231634296093351091305243051 from rfl]
  refine (Nat.squarefree_mul (m := 19) (n := 55601644231634296093351091305243051) (by decide +kernel)).2 ⟨square_free_of_prime p19,?_⟩
  rw [show (55601644231634296093351091305243051 : ℕ) = 1063 * 52306344526466882496096981472477 from rfl]
  refine (Nat.squarefree_mul (m := 1063) (n := 52306344526466882496096981472477) (by decide +kernel)).2 ⟨square_free_of_prime p1063,?_⟩
  rw [show (52306344526466882496096981472477 : ℕ) = 171491 * 305009268862312788986576447 from rfl]
  refine (Nat.squarefree_mul (m := 171491) (n := 305009268862312788986576447) (by decide +kernel)).2 ⟨square_free_of_prime p171491,?_⟩
  rw [show (305009268862312788986576447 : ℕ) = 63852141329 * 4776805640561743 from rfl]
  refine (Nat.squarefree_mul (m := 63852141329) (n := 4776805640561743) (by decide +kernel)).2 ⟨square_free_of_prime p63852141329,?_⟩
  exact square_free_of_prime p4776805640561743

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^26) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 26 ≤ i := by
  have h : 2^26 < N := by decide +kernel
  refine ⟨⟨N - 2^26, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Prime25

#print axioms Prime25.size
#print axioms Prime25.positive
#print axioms Prime25.N_prime
#print axioms Prime25.upper
#print axioms Prime25.first_success
