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

/-- The longer run was found by extending the certificate at prime-set
rank 13902. It rules out all exponents through 19 including zero. -/
def W : ℕ := 515708506729544668942859993

theorem zero_to_nineteen : ∀ i ≤ 19, ¬ Squarefree (W - 2^i) := by
  have pos := check_list W 18
    ![3,23,11,13,31,61,3,7,83,59,29,37,3,19,5,47,127,17,3] (by decide)
  intro i bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 2) (by decide) (by decide)
  exact pos i (by omega) bi

theorem through_nineteen (r : ℕ) (hr : r ≤ 19) :
    ∃ m ≤ 515708506729544668942859993, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
  bound (miss_of_zero (n := W) (by decide) (by decide)
    (fun i hi => zero_to_nineteen i (hi.trans hr)))

/-- Prime witness from rank 17320. -/
def P : ℕ := 44112810128733740988756157

theorem prime_run : ∀ i ≤ 17, ¬ Squarefree (P - 2^i) := by
  have pos := check_list P 16
    ![23,3,89,31,5,59,53,3,11,7,43,19,29,3,13,47,17] (by decide)
  intro i bi
  by_cases hi : i = 0
  · subst i
    exact fails (d := 2) (by decide) (by decide)
  exact pos i (by omega) bi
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

/- Prove the matching upper bounds on the first usable exponents using
Lucas primality certificates for the distinct factors of the remainders. -/

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p2473 : Nat.Prime 2473 := by
  apply certificate 2473 5 12 [2, 2, 2, 3, 103]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p103 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p13681 : Nat.Prime 13681 := by
  apply certificate 13681 22 14 [2, 2, 2, 2, 3, 3, 5, 19]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p19 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p487 : Nat.Prime 487 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p1142503 : Nat.Prime 1142503 := by
  apply certificate 1142503 3 21 [2, 3, 17, 23, 487]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p17 (cons_prime p23 (cons_prime p487 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p6855019 : Nat.Prime 6855019 := by
  apply certificate 6855019 2 23 [2, 3, 1142503]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p1142503 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p21523 : Nat.Prime 21523 := by
  apply certificate 21523 2 15 [2, 3, 17, 211]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p17 (cons_prime p211 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5311460661733 : Nat.Prime 5311460661733 := by
  apply certificate 5311460661733 2 43 [2, 2, 3, 3, 21523, 6855019]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p21523 (cons_prime p6855019 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_at_eighteen : Squarefree (N - 2^18) := by
  change Squarefree (5570800711667488309699 : ℕ)
  rw [show (5570800711667488309699 : ℕ) = 31 * 179703248763467364829 from rfl]
  refine (Nat.squarefree_mul (m := 31) (n := 179703248763467364829) (by decide +kernel)).2 ⟨square_free_of_prime p31,?_⟩
  rw [show (179703248763467364829 : ℕ) = 2473 * 72666093313169173 from rfl]
  refine (Nat.squarefree_mul (m := 2473) (n := 72666093313169173) (by decide +kernel)).2 ⟨square_free_of_prime p2473,?_⟩
  rw [show (72666093313169173 : ℕ) = 13681 * 5311460661733 from rfl]
  refine (Nat.squarefree_mul (m := 13681) (n := 5311460661733) (by decide +kernel)).2 ⟨square_free_of_prime p13681,?_⟩
  exact square_free_of_prime p5311460661733

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p13183 : Nat.Prime 13183 := by
  apply certificate 13183 3 14 [2, 3, 13, 13, 13]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p13 (cons_prime p13 (cons_prime p13 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p484540268557 : Nat.Prime 484540268557 := by
  apply certificate 484540268557 2 39 [2, 2, 3, 103, 131, 227, 13183]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p103 (cons_prime p131 (cons_prime p227 (cons_prime p13183 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p143141 : Nat.Prime 143141 := by
  apply certificate 143141 2 18 [2, 2, 5, 17, 421]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p17 (cons_prime p421 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p2785400355833744285921 : Nat.Prime 2785400355833744285921 := by
  apply certificate 2785400355833744285921 6 72 [2, 2, 2, 2, 2, 5, 251, 143141, 484540268557]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p251 (cons_prime p143141 (cons_prime p484540268557 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_at_zero : Squarefree (N - 2^0) := by
  change Squarefree (5570800711667488571842 : ℕ)
  rw [show (5570800711667488571842 : ℕ) = 2 * 2785400355833744285921 from rfl]
  refine (Nat.squarefree_mul (m := 2) (n := 2785400355833744285921) (by decide +kernel)).2 ⟨square_free_of_prime p2,?_⟩
  exact square_free_of_prime p2785400355833744285921

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p16879 : Nat.Prime 16879 := by
  apply certificate 16879 3 15 [2, 3, 29, 97]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p29 (cons_prime p97 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p150708168703 : Nat.Prime 150708168703 := by
  apply certificate 150708168703 3 38 [2, 3, 3, 3, 7, 13, 23, 79, 16879]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p7 (cons_prime p13 (cons_prime p23 (cons_prime p79 (cons_prime p16879 no_primes)))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1597 : Nat.Prime 1597 := by
  apply certificate 1597 11 11 [2, 2, 3, 7, 19]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p19 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p744203 : Nat.Prime 744203 := by
  apply certificate 744203 2 20 [2, 233, 1597]
  · exact (cons_prime p2 (cons_prime p233 (cons_prime p1597 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p673 : Nat.Prime 673 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p3321207039344329130909 : Nat.Prime 3321207039344329130909 := by
  apply certificate 3321207039344329130909 2 72 [2, 2, 11, 673, 744203, 150708168703]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p11 (cons_prime p673 (cons_prime p744203 (cons_prime p150708168703 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem Z_at_seventeen : Squarefree (Z - 2^17) := by
  change Squarefree (69745347826230911749089 : ℕ)
  rw [show (69745347826230911749089 : ℕ) = 3 * 23248449275410303916363 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 23248449275410303916363) (by decide +kernel)).2 ⟨square_free_of_prime p3,?_⟩
  rw [show (23248449275410303916363 : ℕ) = 7 * 3321207039344329130909 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 3321207039344329130909) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  exact square_free_of_prime p3321207039344329130909

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p48497 : Nat.Prime 48497 := by
  apply certificate 48497 3 16 [2, 2, 2, 2, 7, 433]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p433 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p678959 : Nat.Prime 678959 := by
  apply certificate 678959 13 20 [2, 7, 48497]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p48497 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p8147509 : Nat.Prime 8147509 := by
  apply certificate 8147509 2 23 [2, 2, 3, 678959]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p678959 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p16567 : Nat.Prime 16567 := by
  apply certificate 16567 3 15 [2, 3, 11, 251]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p251 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4049393448091 : Nat.Prime 4049393448091 := by
  apply certificate 4049393448091 10 42 [2, 3, 5, 16567, 8147509]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p16567 (cons_prime p8147509 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p2547253 : Nat.Prime 2547253 := by
  apply certificate 2547253 5 22 [2, 2, 3, 3, 173, 409]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p173 (cons_prime p409 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p15283519 : Nat.Prime 15283519 := by
  apply certificate 15283519 11 24 [2, 3, 2547253]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p2547253 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2376536897371173589593601 : Nat.Prime 2376536897371173589593601 := by
  apply certificate 2376536897371173589593601 13 81 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 15283519, 4049393448091]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p15283519 (cons_prime p4049393448091 no_primes))))))))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem W_at_twenty : Squarefree (W - 2^20) := by
  change Squarefree (515708506729544668941811417 : ℕ)
  rw [show (515708506729544668941811417 : ℕ) = 7 * 73672643818506381277401631 from rfl]
  refine (Nat.squarefree_mul (m := 7) (n := 73672643818506381277401631) (by decide +kernel)).2 ⟨square_free_of_prime p7,?_⟩
  rw [show (73672643818506381277401631 : ℕ) = 31 * 2376536897371173589593601 from rfl]
  refine (Nat.squarefree_mul (m := 31) (n := 2376536897371173589593601) (by decide +kernel)).2 ⟨square_free_of_prime p31,?_⟩
  exact square_free_of_prime p2376536897371173589593601

private theorem p1327 : Nat.Prime 1327 := by
  apply certificate 1327 3 11 [2, 3, 13, 17]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p13 (cons_prime p17 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p132701 : Nat.Prime 132701 := by
  apply certificate 132701 2 18 [2, 2, 5, 5, 1327]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p1327 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p265403 : Nat.Prime 265403 := by
  apply certificate 265403 2 19 [2, 132701]
  · exact (cons_prime p2 (cons_prime p132701 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p530807 : Nat.Prime 530807 := by
  apply certificate 530807 5 20 [2, 265403]
  · exact (cons_prime p2 (cons_prime p265403 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p6701 : Nat.Prime 6701 := by
  apply certificate 6701 2 13 [2, 2, 5, 5, 67]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p67 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p5079359 : Nat.Prime 5079359 := by
  apply certificate 5079359 17 23 [2, 379, 6701]
  · exact (cons_prime p2 (cons_prime p379 (cons_prime p6701 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p10158719 : Nat.Prime 10158719 := by
  apply certificate 10158719 7 24 [2, 5079359]
  · exact (cons_prime p2 (cons_prime p5079359 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p9357449 : Nat.Prime 9357449 := by
  apply certificate 9357449 6 24 [2, 2, 2, 37, 101, 313]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p37 (cons_prime p101 (cons_prime p313 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2857 : Nat.Prime 2857 := by
  apply certificate 2857 11 12 [2, 2, 2, 3, 7, 17]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p7 (cons_prime p17 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p2726891642887 : Nat.Prime 2726891642887 := by
  apply certificate 2726891642887 3 42 [2, 3, 17, 2857, 9357449]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p17 (cons_prime p2857 (cons_prime p9357449 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem P_at_eighteen : Squarefree (P - 2^18) := by
  change Squarefree (44112810128733740988494013 : ℕ)
  rw [show (44112810128733740988494013 : ℕ) = 3 * 14704270042911246996164671 from rfl]
  refine (Nat.squarefree_mul (m := 3) (n := 14704270042911246996164671) (by decide +kernel)).2 ⟨square_free_of_prime p3,?_⟩
  rw [show (14704270042911246996164671 : ℕ) = 530807 * 27701725943537381753 from rfl]
  refine (Nat.squarefree_mul (m := 530807) (n := 27701725943537381753) (by decide +kernel)).2 ⟨square_free_of_prime p530807,?_⟩
  rw [show (27701725943537381753 : ℕ) = 10158719 * 2726891642887 from rfl]
  refine (Nat.squarefree_mul (m := 10158719) (n := 2726891642887) (by decide +kernel)).2 ⟨square_free_of_prime p10158719,?_⟩
  exact square_free_of_prime p2726891642887

private theorem p1343479 : Nat.Prime 1343479 := by
  apply certificate 1343479 6 21 [2, 3, 31, 31, 233]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p31 (cons_prime p31 (cons_prime p233 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3708002041 : Nat.Prime 3708002041 := by
  apply certificate 3708002041 29 32 [2, 2, 2, 3, 5, 23, 1343479]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p23 (cons_prime p1343479 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p659 : Nat.Prime 659 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p207023533 : Nat.Prime 207023533 := by
  apply certificate 207023533 2 28 [2, 2, 3, 47, 557, 659]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p47 (cons_prime p557 (cons_prime p659 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p828094133 : Nat.Prime 828094133 := by
  apply certificate 828094133 2 30 [2, 2, 207023533]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p207023533 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1656188267 : Nat.Prime 1656188267 := by
  apply certificate 1656188267 2 31 [2, 828094133]
  · exact (cons_prime p2 (cons_prime p828094133 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p6116584876418987935213 : Nat.Prime 6116584876418987935213 := by
  apply certificate 6116584876418987935213 2 73 [2, 2, 3, 83, 1656188267, 3708002041]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p83 (cons_prime p1656188267 (cons_prime p3708002041 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p44112810128733740988756157 : Nat.Prime 44112810128733740988756157 := by
  apply certificate 44112810128733740988756157 2 86 [2, 2, 3, 601, 6116584876418987935213]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p601 (cons_prime p6116584876418987935213 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem P_prime : Nat.Prime P := p44112810128733740988756157

/-- The first exponent in an actual representation, with the lower limit
chosen to distinguish positive from nonnegative exponents. -/
def First (lo n k : ℕ) : Prop :=
  lo ≤ k ∧ (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ n = s + 2^k) ∧
  ∀ s i : ℕ, lo ≤ i → Squarefree s → n = s + 2^i → k ≤ i

private lemma at_power {n k : ℕ} (gt : 2^k < n) (h : Squarefree (n - 2^k)) :
    ∃ s : ℕ, 0 < s ∧ Squarefree s ∧ n = s + 2^k :=
  ⟨_, Nat.sub_pos_of_lt gt, h, (Nat.sub_add_cancel gt.le).symm⟩

theorem N_positive : First 1 5570800711667488571843 18 := by
  refine ⟨by decide, at_power (by decide) N_at_eighteen, ?_⟩
  intro s i hi hs e
  by_contra! b
  apply first_seventeen.2.2 i hi (by omega)
  change Squarefree (5570800711667488571843 - 2^i : ℕ)
  simpa [e] using hs

theorem N_nonnegative : First 0 5570800711667488571843 0 :=
  ⟨le_rfl, at_power (by decide) N_at_zero, fun _ _ _ _ _ => Nat.zero_le _⟩

theorem Z_nonnegative : First 0 69745347826230911880161 17 :=
  ⟨by decide, at_power (by decide) Z_at_seventeen,
    fun _ _ _ => no_sum zero_to_sixteen⟩

theorem W_nonnegative : First 0 515708506729544668942859993 20 :=
  ⟨by decide, at_power (by decide) W_at_twenty,
    fun _ _ _ => no_sum zero_to_nineteen⟩

theorem prime_nonnegative :
    Nat.Prime 44112810128733740988756157 ∧ First 0 44112810128733740988756157 18 :=
  ⟨P_prime,by decide, at_power (by decide) P_at_eighteen,
    fun _ _ _ => no_sum prime_run⟩

end PowerRemainders
#print axioms PowerRemainders.upper_seventeen
#print axioms PowerRemainders.upper_sixteen
#print axioms PowerRemainders.exponent_lower_bound
#print axioms PowerRemainders.N_positive
#print axioms PowerRemainders.N_nonnegative
#print axioms PowerRemainders.Z_nonnegative
#print axioms PowerRemainders.through_nineteen
#print axioms PowerRemainders.W_nonnegative
#print axioms PowerRemainders.prime_nonnegative
