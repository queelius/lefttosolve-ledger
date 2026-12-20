import Mathlib

/-!
# Resolving the final squarefree candidates

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
Apache-2.0.

For every reported pair (n,k), exponent k is the unique success in 1..16.
These certificates do not assume primality or factorization oracles.
Completeness of the search producing the list is a separate calculation.
-/

namespace PowerRemainders.Candidates

/-- Exactly one of the first 16 positive powers gives a squarefree remainder. -/
def Unique (n k : ℕ) : Prop :=
  n % 2 = 1 ∧ 2^16 < n ∧ n < 2^64 ∧
  1 ≤ k ∧ k ≤ 16 ∧ Squarefree (n - 2^k) ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ 16 → Squarefree (n - 2^i) → i = k

private lemma certify (n k : ℕ) (d : Fin 16 → ℕ)
    (hn : n % 2 = 1 ∧ 2^16 < n ∧ n < 2^64 ∧ 1 ≤ k ∧ k ≤ 16)
    (hs : Squarefree (n - 2^k))
    (other : ∀ j : Fin 16, j.val + 1 = k ∨ (1 < d j ∧ d j * d j ∣ n - 2^(j.val+1))) :
    Unique n k := by
  obtain ⟨a,b,c,e,f⟩ := hn
  refine ⟨a,b,c,e,f,hs,?_⟩
  rintro (_|j) lo hi sf
  · omega
  rcases other ⟨j,by omega⟩ with h|⟨hlt,hd⟩
  · exact h
  have heq := Nat.isUnit_iff.mp (sf _ hd)
  exact False.elim (hlt.ne heq.symm)

private lemma check_cases {xs : List (ℕ × ℕ)} {n k : ℕ}
    (h : Unique n k) (rest : ∀ t ∈ xs, Unique t.1 t.2) :
    ∀ t ∈ (n,k)::xs, Unique t.1 t.2 := by
  exact List.forall_mem_cons.mpr ⟨h,rest⟩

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

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p1609 : Nat.Prime 1609 := by
  apply certificate 1609 7 11 [2, 2, 2, 3, 67]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p67 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p26839 : Nat.Prime 26839 := by
  apply certificate 26839 3 15 [2, 3, 3, 3, 7, 71]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p71 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p1361 : Nat.Prime 1361 := by
  apply certificate 1361 3 11 [2, 2, 2, 2, 5, 17]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p17 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p16333 : Nat.Prime 16333 := by
  apply certificate 16333 2 14 [2, 2, 3, 1361]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p1361 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p751319 : Nat.Prime 751319 := by
  apply certificate 751319 14 20 [2, 23, 16333]
  · exact (cons_prime p2 (cons_prime p23 (cons_prime p16333 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case283730850597604673 : Unique 283730850597604673 15 := by
  refine certify _ _ ![3, 29, 73, 43, 11, 157, 3, 23, 47, 19, 5, 31, 3, 7, 0, 17] (by decide) ?_ (by decide +kernel)
  change Squarefree (283730850597571905 : ℕ)
  rw [show (283730850597571905 : ℕ) = 3 * 94576950199190635 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 94576950199190635) (by decide +kernel)).2
    ⟨square_free_of_prime p3,?_⟩
  rw [show (94576950199190635 : ℕ) = 5 * 18915390039838127 from rfl]
  refine (Nat.squarefree_mul (m := 5) (n := 18915390039838127) (by decide +kernel)).2
    ⟨square_free_of_prime p5,?_⟩
  rw [show (18915390039838127 : ℕ) = 11 * 1719580912712557 from rfl]
  refine (Nat.squarefree_mul (m := 11) (n := 1719580912712557) (by decide +kernel)).2
    ⟨square_free_of_prime p11,?_⟩
  rw [show (1719580912712557 : ℕ) = 53 * 32444922881369 from rfl]
  refine (Nat.squarefree_mul (m := 53) (n := 32444922881369) (by decide +kernel)).2
    ⟨square_free_of_prime p53,?_⟩
  rw [show (32444922881369 : ℕ) = 1609 * 20164650641 from rfl]
  refine (Nat.squarefree_mul (m := 1609) (n := 20164650641) (by decide +kernel)).2
    ⟨square_free_of_prime p1609,?_⟩
  rw [show (20164650641 : ℕ) = 26839 * 751319 from rfl]
  refine (Nat.squarefree_mul (m := 26839) (n := 751319) (by decide +kernel)).2
    ⟨square_free_of_prime p26839,?_⟩
  exact square_free_of_prime p751319

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p648119 : Nat.Prime 648119 := by
  apply certificate 648119 17 20 [2, 541, 599]
  · exact (cons_prime p2 (cons_prime p541 (cons_prime p599 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p3943 : Nat.Prime 3943 := by
  apply certificate 3943 3 12 [2, 3, 3, 3, 73]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p73 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p2897 : Nat.Prime 2897 := by
  apply certificate 2897 3 12 [2, 2, 2, 2, 181]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p181 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p35092019918536261 : Nat.Prime 35092019918536261 := by
  apply certificate 35092019918536261 2 55 [2, 2, 3, 5, 79, 2897, 3943, 648119]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p79 (cons_prime p2897 (cons_prime p3943 (cons_prime p648119 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case1228220697148769167 : Unique 1228220697148769167 5 := by
  refine certify _ _ ![53, 7, 113, 3, 0, 13, 31, 227, 59, 3, 23, 337, 5, 43, 17, 3] (by decide) ?_ (by decide +kernel)
  change Squarefree (1228220697148769135 : ℕ)
  rw [show (1228220697148769135 : ℕ) = 5 * 245644139429753827 from rfl]
  refine (Nat.squarefree_mul (m := 5) (n := 245644139429753827) (by decide +kernel)).2
    ⟨square_free_of_prime p5,?_⟩
  rw [show (245644139429753827 : ℕ) = 7 * 35092019918536261 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 35092019918536261) (by decide +kernel)).2
    ⟨square_free_of_prime p7,?_⟩
  exact square_free_of_prime p35092019918536261

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p1579 : Nat.Prime 1579 := by
  apply certificate 1579 3 11 [2, 3, 263]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p263 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p423173 : Nat.Prime 423173 := by
  apply certificate 423173 2 19 [2, 2, 67, 1579]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p67 (cons_prime p1579 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5078077 : Nat.Prime 5078077 := by
  apply certificate 5078077 2 23 [2, 2, 3, 423173]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p423173 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p6689 : Nat.Prime 6689 := by
  apply certificate 6689 3 13 [2, 2, 2, 2, 2, 11, 19]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p19 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p1165825811 : Nat.Prime 1165825811 := by
  apply certificate 1165825811 2 31 [2, 5, 29, 601, 6689]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p29 (cons_prime p601 (cons_prime p6689 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case2196376850869726373 : Unique 2196376850869726373 16 := by
  refine certify _ _ ![11, 13, 3, 7, 19, 47, 17, 887, 3, 37, 5, 29, 23, 31, 3, 0] (by decide) ?_ (by decide +kernel)
  change Squarefree (2196376850869660837 : ℕ)
  rw [show (2196376850869660837 : ℕ) = 7 * 313768121552808691 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 313768121552808691) (by decide +kernel)).2
    ⟨square_free_of_prime p7,?_⟩
  rw [show (313768121552808691 : ℕ) = 53 * 5920153236845447 from rfl]
  refine (Nat.squarefree_mul (m := 53) (n := 5920153236845447) (by decide +kernel)).2
    ⟨square_free_of_prime p53,?_⟩
  rw [show (5920153236845447 : ℕ) = 5078077 * 1165825811 from rfl]
  refine (Nat.squarefree_mul (m := 5078077) (n := 1165825811) (by decide +kernel)).2
    ⟨square_free_of_prime p5078077,?_⟩
  exact square_free_of_prime p1165825811

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p205327 : Nat.Prime 205327 := by
  apply certificate 205327 3 18 [2, 3, 3, 11, 17, 61]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p11 (cons_prime p17 (cons_prime p61 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2268042043 : Nat.Prime 2268042043 := by
  apply certificate 2268042043 2 32 [2, 3, 7, 263, 205327]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p263 (cons_prime p205327 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p859 : Nat.Prime 859 := by norm_num

private theorem p128584375585843 : Nat.Prime 128584375585843 := by
  apply certificate 128584375585843 2 47 [2, 3, 11, 859, 2268042043]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p859 (cons_prime p2268042043 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p48347725220276969 : Nat.Prime 48347725220276969 := by
  apply certificate 48347725220276969 3 56 [2, 2, 2, 47, 128584375585843]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p47 (cons_prime p128584375585843 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case6236856553415731049 : Unique 6236856553415731049 11 := by
  refine certify _ _ ![3, 11, 163, 97, 131, 17, 3, 19, 53, 5, 0, 13, 3, 23, 31, 7] (by decide) ?_ (by decide +kernel)
  change Squarefree (6236856553415729001 : ℕ)
  rw [show (6236856553415729001 : ℕ) = 3 * 2078952184471909667 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 2078952184471909667) (by decide +kernel)).2
    ⟨square_free_of_prime p3,?_⟩
  rw [show (2078952184471909667 : ℕ) = 43 * 48347725220276969 from rfl]
  refine (Nat.squarefree_mul (m := 43) (n := 48347725220276969) (by decide +kernel)).2
    ⟨square_free_of_prime p43,?_⟩
  exact square_free_of_prime p48347725220276969

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p439 : Nat.Prime 439 := by norm_num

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

private theorem p20912351 : Nat.Prime 20912351 := by
  apply certificate 20912351 11 25 [2, 5, 5, 19, 22013]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p19 (cons_prime p22013 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p683 : Nat.Prime 683 := by norm_num

private theorem p2766151 : Nat.Prime 2766151 := by
  apply certificate 2766151 3 22 [2, 3, 3, 3, 3, 5, 5, 683]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p683 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p462773765048009 : Nat.Prime 462773765048009 := by
  apply certificate 462773765048009 3 49 [2, 2, 2, 2766151, 20912351]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2766151 (cons_prime p20912351 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case6297888168538354483 : Unique 6297888168538354483 1 := by
  refine certify _ _ ![0, 13, 5, 3, 7, 31, 11, 211, 109, 3, 43, 17, 19, 103, 59, 3] (by decide) ?_ (by decide +kernel)
  change Squarefree (6297888168538354481 : ℕ)
  rw [show (6297888168538354481 : ℕ) = 31 * 203157682856075951 from rfl]
  refine (Nat.squarefree_mul (m := 31) (n := 203157682856075951) (by decide +kernel)).2
    ⟨square_free_of_prime p31,?_⟩
  rw [show (203157682856075951 : ℕ) = 439 * 462773765048009 from rfl]
  refine (Nat.squarefree_mul (m := 439) (n := 462773765048009) (by decide +kernel)).2
    ⟨square_free_of_prime p439,?_⟩
  exact square_free_of_prime p462773765048009

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p4423201 : Nat.Prime 4423201 := by
  apply certificate 4423201 7 23 [2, 2, 2, 2, 2, 3, 5, 5, 19, 97]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p19 (cons_prime p97 no_primes))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p170047 : Nat.Prime 170047 := by
  apply certificate 170047 5 18 [2, 3, 3, 3, 47, 67]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p47 (cons_prime p67 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p18003896173 : Nat.Prime 18003896173 := by
  apply certificate 18003896173 2 35 [2, 2, 3, 3, 17, 173, 170047]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p17 (cons_prime p173 (cons_prime p170047 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case6768962382286330769 : Unique 6768962382286330769 6 := by
  refine certify _ _ ![3, 11, 67, 29, 7, 0, 3, 19, 83, 13, 193, 23, 3, 17, 31, 41] (by decide) ?_ (by decide +kernel)
  change Squarefree (6768962382286330705 : ℕ)
  rw [show (6768962382286330705 : ℕ) = 5 * 1353792476457266141 from rfl]
  refine (Nat.squarefree_mul (m := 5) (n := 1353792476457266141) (by decide +kernel)).2
    ⟨square_free_of_prime p5,?_⟩
  rw [show (1353792476457266141 : ℕ) = 17 * 79634851556309773 from rfl]
  refine (Nat.squarefree_mul (m := 17) (n := 79634851556309773) (by decide +kernel)).2
    ⟨square_free_of_prime p17,?_⟩
  rw [show (79634851556309773 : ℕ) = 4423201 * 18003896173 from rfl]
  refine (Nat.squarefree_mul (m := 4423201) (n := 18003896173) (by decide +kernel)).2
    ⟨square_free_of_prime p4423201,?_⟩
  exact square_free_of_prime p18003896173

private theorem p523 : Nat.Prime 523 := by norm_num

private theorem p65899 : Nat.Prime 65899 := by
  apply certificate 65899 3 17 [2, 3, 3, 7, 523]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p523 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p613 : Nat.Prime 613 := by norm_num

private theorem p403960871 : Nat.Prime 403960871 := by
  apply certificate 403960871 13 29 [2, 5, 613, 65899]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p613 (cons_prime p65899 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p8167 : Nat.Prime 8167 := by
  apply certificate 8167 3 13 [2, 3, 1361]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p1361 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p686029 : Nat.Prime 686029 := by
  apply certificate 686029 10 20 [2, 2, 3, 7, 8167]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p8167 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2744117 : Nat.Prime 2744117 := by
  apply certificate 2744117 2 22 [2, 2, 686029]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p686029 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p98788213 : Nat.Prime 98788213 := by
  apply certificate 98788213 6 27 [2, 2, 3, 3, 2744117]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p2744117 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p21140677583 : Nat.Prime 21140677583 := by
  apply certificate 21140677583 5 35 [2, 107, 98788213]
  · exact (cons_prime p2 (cons_prime p107 (cons_prime p98788213 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case8540006529958854857 : Unique 8540006529958854857 6 := by
  refine certify _ _ ![163, 31, 3, 11, 5, 0, 17, 199, 3, 23, 191, 29, 37, 7, 3, 19] (by decide) ?_ (by decide +kernel)
  change Squarefree (8540006529958854793 : ℕ)
  rw [show (8540006529958854793 : ℕ) = 403960871 * 21140677583 from rfl]
  refine (Nat.squarefree_mul (m := 403960871) (n := 21140677583) (by decide +kernel)).2
    ⟨square_free_of_prime p403960871,?_⟩
  exact square_free_of_prime p21140677583

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p710623 : Nat.Prime 710623 := by
  apply certificate 710623 3 20 [2, 3, 3, 11, 37, 97]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p11 (cons_prime p37 (cons_prime p97 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p5179 : Nat.Prime 5179 := by
  apply certificate 5179 2 13 [2, 3, 863]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p863 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p147212660681 : Nat.Prime 147212660681 := by
  apply certificate 147212660681 3 38 [2, 2, 2, 5, 5179, 710623]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5179 (cons_prime p710623 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p5737 : Nat.Prime 5737 := by
  apply certificate 5737 5 13 [2, 2, 2, 3, 239]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p239 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1548991 : Nat.Prime 1548991 := by
  apply certificate 1548991 3 21 [2, 3, 3, 3, 5, 5737]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p5737 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p456062172961845743 : Nat.Prime 456062172961845743 := by
  apply certificate 456062172961845743 5 59 [2, 1548991, 147212660681]
  · exact (cons_prime p2 (cons_prime p1548991 (cons_prime p147212660681 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case9577305632198761627 : Unique 9577305632198761627 10 := by
  refine certify _ _ ![5, 3, 53, 11, 2087, 23, 29, 3, 17, 0, 19, 13, 43, 3, 59, 7] (by decide) ?_ (by decide +kernel)
  change Squarefree (9577305632198760603 : ℕ)
  rw [show (9577305632198760603 : ℕ) = 3 * 3192435210732920201 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 3192435210732920201) (by decide +kernel)).2
    ⟨square_free_of_prime p3,?_⟩
  rw [show (3192435210732920201 : ℕ) = 7 * 456062172961845743 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 456062172961845743) (by decide +kernel)).2
    ⟨square_free_of_prime p7,?_⟩
  exact square_free_of_prime p456062172961845743

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p58963 : Nat.Prime 58963 := by
  apply certificate 58963 3 16 [2, 3, 31, 317]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p31 (cons_prime p317 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1877 : Nat.Prime 1877 := by
  apply certificate 1877 2 11 [2, 2, 7, 67]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p67 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p56311 : Nat.Prime 56311 := by
  apply certificate 56311 6 16 [2, 3, 5, 1877]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p1877 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2089 : Nat.Prime 2089 := by
  apply certificate 2089 7 12 [2, 2, 2, 3, 3, 29]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p29 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p1399 : Nat.Prime 1399 := by
  apply certificate 1399 13 11 [2, 3, 233]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p233 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p57928469956193 : Nat.Prime 57928469956193 := by
  apply certificate 57928469956193 3 46 [2, 2, 2, 2, 2, 11, 1399, 2089, 56311]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p1399 (cons_prime p2089 (cons_prime p56311 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case10246909122081027673 : Unique 10246909122081027673 12 := by
  refine certify _ _ ![11, 197, 89, 3, 41, 71, 23, 7, 19, 3, 5, 0, 151, 107, 17, 3] (by decide) ?_ (by decide +kernel)
  change Squarefree (10246909122081023577 : ℕ)
  rw [show (10246909122081023577 : ℕ) = 3 * 3415636374027007859 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 3415636374027007859) (by decide +kernel)).2
    ⟨square_free_of_prime p3,?_⟩
  rw [show (3415636374027007859 : ℕ) = 58963 * 57928469956193 from rfl]
  refine (Nat.squarefree_mul (m := 58963) (n := 57928469956193) (by decide +kernel)).2
    ⟨square_free_of_prime p58963,?_⟩
  exact square_free_of_prime p57928469956193

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by
  apply certificate 1279 3 11 [2, 3, 3, 71]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p71 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2917 : Nat.Prime 2917 := by
  apply certificate 2917 5 12 [2, 2, 3, 3, 3, 3, 3, 3]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p17688689 : Nat.Prime 17688689 := by
  apply certificate 17688689 3 25 [2, 2, 2, 2, 379, 2917]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p379 (cons_prime p2917 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p96261845539 : Nat.Prime 96261845539 := by
  apply certificate 96261845539 2 37 [2, 3, 907, 17688689]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p907 (cons_prime p17688689 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem case15789629625290595643 : Unique 15789629625290595643 16 := by
  refine certify _ _ ![7, 3, 11, 53, 17, 19, 23, 3, 29, 13, 31, 827, 79, 3, 5, 0] (by decide) ?_ (by decide +kernel)
  change Squarefree (15789629625290530107 : ℕ)
  rw [show (15789629625290530107 : ℕ) = 3 * 5263209875096843369 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 5263209875096843369) (by decide +kernel)).2
    ⟨square_free_of_prime p3,?_⟩
  rw [show (5263209875096843369 : ℕ) = 7 * 751887125013834767 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 751887125013834767) (by decide +kernel)).2
    ⟨square_free_of_prime p7,?_⟩
  rw [show (751887125013834767 : ℕ) = 31 * 24254423387543057 from rfl]
  refine (Nat.squarefree_mul (m := 31) (n := 24254423387543057) (by decide +kernel)).2
    ⟨square_free_of_prime p31,?_⟩
  rw [show (24254423387543057 : ℕ) = 197 * 123118900444381 from rfl]
  refine (Nat.squarefree_mul (m := 197) (n := 123118900444381) (by decide +kernel)).2
    ⟨square_free_of_prime p197,?_⟩
  rw [show (123118900444381 : ℕ) = 1279 * 96261845539 from rfl]
  refine (Nat.squarefree_mul (m := 1279) (n := 96261845539) (by decide +kernel)).2
    ⟨square_free_of_prime p1279,?_⟩
  exact square_free_of_prime p96261845539

def survivors : List (ℕ × ℕ) :=
  [(283730850597604673,15),
   (1228220697148769167,5),
   (2196376850869726373,16),
   (6236856553415731049,11),
   (6297888168538354483,1),
   (6768962382286330769,6),
   (8540006529958854857,6),
   (9577305632198761627,10),
   (10246909122081027673,12),
   (15789629625290595643,16)]

theorem all_resolved : ∀ t ∈ survivors, Unique t.1 t.2 := by
  unfold survivors
  refine check_cases case283730850597604673 ?_
  refine check_cases case1228220697148769167 ?_
  refine check_cases case2196376850869726373 ?_
  refine check_cases case6236856553415731049 ?_
  refine check_cases case6297888168538354483 ?_
  refine check_cases case6768962382286330769 ?_
  refine check_cases case8540006529958854857 ?_
  refine check_cases case9577305632198761627 ?_
  refine check_cases case10246909122081027673 ?_
  refine check_cases case15789629625290595643 ?_
  simp

/-- The exponent 16 is necessary on some input even if 2^0 is allowed.
The witness was previously reported for A377587(15) by Leibrand. -/
theorem attains_sixteen :
    ∃ n : ℕ, n % 2 = 1 ∧ 2^16 < n ∧ n < 2^64 ∧ Squarefree (n - 2^16) ∧
      ∀ k : ℕ, k < 16 → ¬Squarefree (n - 2^k) := by
  obtain ⟨odd,lo,hi,_,_,sf,only⟩ := case2196376850869726373
  refine ⟨2196376850869726373,odd,lo,hi,sf,?_⟩
  intro k hk h
  by_cases hz : k = 0
  · subst k
    have one : IsUnit (2 : ℕ) := h 2 (by decide +kernel)
    exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp one)
  · have equal := only k (by omega) (by omega) h
    omega

end PowerRemainders.Candidates

#print axioms PowerRemainders.Candidates.all_resolved
#print axioms PowerRemainders.Candidates.attains_sixteen
