import Mathlib

/-!
# A squarefree 128-bit integer with first squarefree remainder at exponent 27 for positive exponents

Exponent zero succeeds for this input and is excluded from this bound.
For each exponent i from 1 to 26, N - 2^i is positive and has a
nontrivial square divisor. N - 2^27 is positive and squarefree. We
bound the least odd witnesses for A377587 through 26. Minimality of N
is unknown. This result does not settle Erdős problem 11.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
The list-checking and Lucas lemmas adapt PowerRemainders in the
LeftToSolve ledger at b39d7508801de8b15997f8918ecaa03ea83f48ba.
-/

namespace Positive26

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

def N : ℕ := 197993299529896845748505386045789761427

theorem size : 2^127 ≤ N ∧ N < 2^128 ∧ N < 2^128 := by decide +kernel

theorem bad : ∀ i : ℕ, 1 ≤ i → i ≤ 26 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 25
    ![5, 3, 7, 149, 53, 13, 29, 3, 19, 61, 47, 41, 43, 3, 449, 11, 109, 23, 67, 3, 5, 17, 31, 7, 37, 3] (by decide +kernel)
  exact pos

theorem positive (i : ℕ) (hi : i ≤ 26) : 0 < N - 2^i := by
  have h : (2 : ℕ)^i ≤ 2^26 := Nat.pow_le_pow_right (by decide) hi
  have h' : 2^26 < N := by decide +kernel
  omega

theorem upper {r : ℕ} (hr : r ≤ 26) :
    ∃ m ≤ 197993299529896845748505386045789761427, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (n := N) ⟨by decide, Nat.odd_iff.mpr (by decide),
    fun i hi bi => bad i (by omega) (bi.trans hr)⟩

/-- Any representation in the specified exponent convention needs a large shift. -/
theorem needed {s i : ℕ} (hi : 1 ≤ i) (hs : Squarefree s) (e : N = s + 2^i) : 27 ≤ i := by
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

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p4583 : Nat.Prime 4583 := by
  apply certificate 4583 5 13 [2, 29, 79]
  · exact (cons_prime p2 (cons_prime p29 (cons_prime p79 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p1747 : Nat.Prime 1747 := by
  apply certificate 1747 2 11 [2, 3, 3, 97]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p97 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p115303 : Nat.Prime 115303 := by
  apply certificate 115303 3 17 [2, 3, 11, 1747]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p1747 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p70565437 : Nat.Prime 70565437 := by
  apply certificate 70565437 5 27 [2, 2, 3, 3, 17, 115303]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p17 (cons_prime p115303 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p2887 : Nat.Prime 2887 := by
  apply certificate 2887 5 12 [2, 3, 13, 37]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p13 (cons_prime p37 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p11549 : Nat.Prime 11549 := by
  apply certificate 11549 2 14 [2, 2, 2887]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2887 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p348779801 : Nat.Prime 348779801 := by
  apply certificate 348779801 3 29 [2, 2, 2, 5, 5, 151, 11549]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p151 (cons_prime p11549 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1123 : Nat.Prime 1123 := by
  apply certificate 1123 2 11 [2, 3, 11, 17]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p17 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p16567 : Nat.Prime 16567 := by
  apply certificate 16567 3 15 [2, 3, 11, 251]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p251 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5804679193 : Nat.Prime 5804679193 := by
  apply certificate 5804679193 5 33 [2, 2, 2, 3, 13, 1123, 16567]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p13 (cons_prime p1123 (cons_prime p16567 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p76527691629712581210818867 : Nat.Prime 76527691629712581210818867 := by
  apply certificate 76527691629712581210818867 2 86 [2, 7, 11, 13, 79, 239, 348779801, 5804679193]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p11 (cons_prime p13 (cons_prime p79 (cons_prime p239 (cons_prime p348779801 (cons_prime p5804679193 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p612221533037700649686550937 : Nat.Prime 612221533037700649686550937 := by
  apply certificate 612221533037700649686550937 3 89 [2, 2, 2, 76527691629712581210818867]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p76527691629712581210818867 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_squarefree : Squarefree N := by
  change Squarefree (197993299529896845748505386045789761427 : ℕ)
  rw [show (197993299529896845748505386045789761427 : ℕ) = 4583 * 43201680019615283820315379892164469 from rfl]
  refine (Nat.squarefree_mul (m := 4583) (n := 43201680019615283820315379892164469) (by decide +kernel)).2 ⟨square_free_of_prime p4583,?_⟩
  rw [show (43201680019615283820315379892164469 : ℕ) = 70565437 * 612221533037700649686550937 from rfl]
  refine (Nat.squarefree_mul (m := 70565437) (n := 612221533037700649686550937) (by decide +kernel)).2 ⟨square_free_of_prime p70565437,?_⟩
  exact square_free_of_prime p612221533037700649686550937

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p2161 : Nat.Prime 2161 := by
  apply certificate 2161 23 12 [2, 2, 2, 2, 3, 3, 3, 5]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p2609 : Nat.Prime 2609 := by
  apply certificate 2609 3 12 [2, 2, 2, 2, 163]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p163 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p80932849 : Nat.Prime 80932849 := by
  apply certificate 80932849 11 27 [2, 2, 2, 2, 3, 61, 131, 211]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p61 (cons_prime p131 (cons_prime p211 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p967 : Nat.Prime 967 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p13121 : Nat.Prime 13121 := by
  apply certificate 13121 7 14 [2, 2, 2, 2, 2, 2, 5, 41]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p41 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p157058371 : Nat.Prime 157058371 := by
  apply certificate 157058371 7 28 [2, 3, 3, 5, 7, 19, 13121]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p7 (cons_prime p19 (cons_prime p13121 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1025277045889 : Nat.Prime 1025277045889 := by
  apply certificate 1025277045889 7 40 [2, 2, 2, 2, 2, 2, 2, 3, 17, 157058371]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p17 (cons_prime p157058371 no_primes))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p914110356911439287 : Nat.Prime 914110356911439287 := by
  apply certificate 914110356911439287 5 60 [2, 461, 967, 1025277045889]
  · exact (cons_prime p2 (cons_prime p461 (cons_prime p967 (cons_prime p1025277045889 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^27) := by
  change Squarefree (197993299529896845748505386045655543699 : ℕ)
  rw [show (197993299529896845748505386045655543699 : ℕ) = 7 * 28284757075699549392643626577950791957 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 28284757075699549392643626577950791957) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  rw [show (28284757075699549392643626577950791957 : ℕ) = 19 * 1488671425036818389086506661997410103 from rfl]
  refine (Nat.squarefree_mul (m := 19) (n := 1488671425036818389086506661997410103) (by decide +kernel)).2 ⟨square_free_of_prime p19,?_⟩
  rw [show (1488671425036818389086506661997410103 : ℕ) = 43 * 34620265698530660211314108418544421 from rfl]
  refine (Nat.squarefree_mul (m := 43) (n := 34620265698530660211314108418544421) (by decide +kernel)).2 ⟨square_free_of_prime p43,?_⟩
  rw [show (34620265698530660211314108418544421 : ℕ) = 83 * 417111634922056147124266366488487 from rfl]
  refine (Nat.squarefree_mul (m := 83) (n := 417111634922056147124266366488487) (by decide +kernel)).2 ⟨square_free_of_prime p83,?_⟩
  rw [show (417111634922056147124266366488487 : ℕ) = 2161 * 193017878261016264287027471767 from rfl]
  refine (Nat.squarefree_mul (m := 2161) (n := 193017878261016264287027471767) (by decide +kernel)).2 ⟨square_free_of_prime p2161,?_⟩
  rw [show (193017878261016264287027471767 : ℕ) = 2609 * 73981555485249622187438663 from rfl]
  refine (Nat.squarefree_mul (m := 2609) (n := 73981555485249622187438663) (by decide +kernel)).2 ⟨square_free_of_prime p2609,?_⟩
  rw [show (73981555485249622187438663 : ℕ) = 80932849 * 914110356911439287 from rfl]
  refine (Nat.squarefree_mul (m := 80932849) (n := 914110356911439287) (by decide +kernel)).2 ⟨square_free_of_prime p80932849,?_⟩
  exact square_free_of_prime p914110356911439287

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p18691 : Nat.Prime 18691 := by
  apply certificate 18691 3 15 [2, 3, 5, 7, 89]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p7 (cons_prime p89 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p22853 : Nat.Prime 22853 := by
  apply certificate 22853 2 15 [2, 2, 29, 197]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p29 (cons_prime p197 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p45707 : Nat.Prime 45707 := by
  apply certificate 45707 2 16 [2, 22853]
  · exact (cons_prime p2 (cons_prime p22853 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p5051 : Nat.Prime 5051 := by
  apply certificate 5051 2 13 [2, 5, 5, 101]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p101 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p10103 : Nat.Prime 10103 := by
  apply certificate 10103 5 14 [2, 5051]
  · exact (cons_prime p2 (cons_prime p5051 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p727 : Nat.Prime 727 := by norm_num

private theorem p20357 : Nat.Prime 20357 := by
  apply certificate 20357 2 15 [2, 2, 7, 727]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p727 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p688555169 : Nat.Prime 688555169 := by
  apply certificate 688555169 3 30 [2, 2, 2, 2, 2, 7, 151, 20357]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p151 (cons_prime p20357 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41738837234443 : Nat.Prime 41738837234443 := by
  apply certificate 41738837234443 2 46 [2, 3, 10103, 688555169]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p10103 (cons_prime p688555169 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p59009 : Nat.Prime 59009 := by
  apply certificate 59009 3 16 [2, 2, 2, 2, 2, 2, 2, 461]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p461 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p98057 : Nat.Prime 98057 := by
  apply certificate 98057 3 17 [2, 2, 2, 7, 17, 103]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p17 (cons_prime p103 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p784457 : Nat.Prime 784457 := by
  apply certificate 784457 3 20 [2, 2, 2, 98057]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p98057 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p373401533 : Nat.Prime 373401533 := by
  apply certificate 373401533 2 29 [2, 2, 7, 17, 784457]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p17 (cons_prime p784457 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p132204306364783 : Nat.Prime 132204306364783 := by
  apply certificate 132204306364783 3 47 [2, 3, 59009, 373401533]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p59009 (cons_prime p373401533 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem at_zero : Squarefree (N - 1) := by
  change Squarefree (197993299529896845748505386045789761426 : ℕ)
  rw [show (197993299529896845748505386045789761426 : ℕ) = 2 * 98996649764948422874252693022894880713 from rfl]
  refine (Nat.squarefree_mul (m := 2) (n := 98996649764948422874252693022894880713) (by decide +kernel)).2 ⟨square_free_of_prime p2,?_⟩
  rw [show (98996649764948422874252693022894880713 : ℕ) = 3 * 32998883254982807624750897674298293571 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 32998883254982807624750897674298293571) (by decide +kernel)).2 ⟨square_free_of_prime p3,?_⟩
  rw [show (32998883254982807624750897674298293571 : ℕ) = 7 * 4714126179283258232107271096328327653 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 4714126179283258232107271096328327653) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  rw [show (4714126179283258232107271096328327653 : ℕ) = 18691 * 252213695323056991712977962459383 from rfl]
  refine (Nat.squarefree_mul (m := 18691) (n := 252213695323056991712977962459383) (by decide +kernel)).2 ⟨square_free_of_prime p18691,?_⟩
  rw [show (252213695323056991712977962459383 : ℕ) = 45707 * 5518054025052114374449820869 from rfl]
  refine (Nat.squarefree_mul (m := 45707) (n := 5518054025052114374449820869) (by decide +kernel)).2 ⟨square_free_of_prime p45707,?_⟩
  rw [show (5518054025052114374449820869 : ℕ) = 41738837234443 * 132204306364783 from rfl]
  refine (Nat.squarefree_mul (m := 41738837234443) (n := 132204306364783) (by decide +kernel)).2 ⟨square_free_of_prime p41738837234443,?_⟩
  exact square_free_of_prime p132204306364783

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^27) ∧
    ∀ s i : ℕ, 1 ≤ i → Squarefree s → N = s + 2^i → 27 ≤ i := by
  have h : 2^27 < N := by decide +kernel
  refine ⟨⟨N - 2^27, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Positive26

#print axioms Positive26.size
#print axioms Positive26.positive
#print axioms Positive26.N_squarefree
#print axioms Positive26.at_zero
#print axioms Positive26.upper
#print axioms Positive26.first_success
