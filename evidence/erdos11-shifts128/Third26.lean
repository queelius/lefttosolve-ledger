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

namespace Third26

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

def N : ℕ := 322692593021632453282658029451260394077

theorem size : 2^127 ≤ N ∧ N < 2^128 ∧ N < 2^128 := by decide +kernel

theorem bad : ∀ i : ℕ, 0 ≤ i → i ≤ 26 → ¬ Squarefree (N - 2^i) := by
  have pos := check_list N 25
    ![5, 3, 107, 7, 11, 137, 37, 3, 19, 41, 13, 47, 59, 3, 29, 31, 17, 127, 53, 3, 5, 43, 23, 71, 7, 3] (by decide +kernel)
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
    ∃ m ≤ 322692593021632453282658029451260394077, Miss r m ∧ ∀ a, Miss r a → m ≤ a :=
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

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p474983 : Nat.Prime 474983 := by
  apply certificate 474983 5 19 [2, 31, 47, 163]
  · exact (cons_prime p2 (cons_prime p31 (cons_prime p47 (cons_prime p163 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p949967 : Nat.Prime 949967 := by
  apply certificate 949967 5 20 [2, 474983]
  · exact (cons_prime p2 (cons_prime p474983 no_primes))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p1527109 : Nat.Prime 1527109 := by
  apply certificate 1527109 2 21 [2, 2, 3, 11, 23, 503]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p11 (cons_prime p23 (cons_prime p503 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p6108437 : Nat.Prime 6108437 := by
  apply certificate 6108437 2 23 [2, 2, 1527109]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p1527109 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p2081 : Nat.Prime 2081 := by
  apply certificate 2081 3 12 [2, 2, 2, 2, 2, 5, 13]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p13 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p16649 : Nat.Prime 16649 := by
  apply certificate 16649 3 15 [2, 2, 2, 2081]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2081 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p41417883791 : Nat.Prime 41417883791 := by
  apply certificate 41417883791 7 36 [2, 5, 47, 67, 79, 16649]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p47 (cons_prime p67 (cons_prime p79 (cons_prime p16649 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p499 : Nat.Prime 499 := by norm_num

private theorem p1648697 : Nat.Prime 1648697 := by
  apply certificate 1648697 3 21 [2, 2, 2, 7, 59, 499]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p7 (cons_prime p59 (cons_prime p499 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p25247 : Nat.Prime 25247 := by
  apply certificate 25247 5 15 [2, 13, 971]
  · exact (cons_prime p2 (cons_prime p13 (cons_prime p971 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p353459 : Nat.Prime 353459 := by
  apply certificate 353459 6 19 [2, 7, 25247]
  · exact (cons_prime p2 (cons_prime p7 (cons_prime p25247 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p4241509 : Nat.Prime 4241509 := by
  apply certificate 4241509 2 23 [2, 2, 3, 353459]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p353459 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p101796217 : Nat.Prime 101796217 := by
  apply certificate 101796217 5 27 [2, 2, 2, 3, 4241509]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p4241509 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1342648940633993 : Nat.Prime 1342648940633993 := by
  apply certificate 1342648940633993 3 51 [2, 2, 2, 1648697, 101796217]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p1648697 (cons_prime p101796217 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem N_squarefree : Squarefree N := by
  change Squarefree (322692593021632453282658029451260394077 : ℕ)
  rw [show (322692593021632453282658029451260394077 : ℕ) = 949967 * 339688213402815522310415024365331 from rfl]
  refine (Nat.squarefree_mul (m := 949967) (n := 339688213402815522310415024365331) (by decide +kernel)).2 ⟨square_free_of_prime p949967,?_⟩
  rw [show (339688213402815522310415024365331 : ℕ) = 6108437 * 55609677795287979938307463 from rfl]
  refine (Nat.squarefree_mul (m := 6108437) (n := 55609677795287979938307463) (by decide +kernel)).2 ⟨square_free_of_prime p6108437,?_⟩
  rw [show (55609677795287979938307463 : ℕ) = 41417883791 * 1342648940633993 from rfl]
  refine (Nat.squarefree_mul (m := 41417883791) (n := 1342648940633993) (by decide +kernel)).2 ⟨square_free_of_prime p41417883791,?_⟩
  exact square_free_of_prime p1342648940633993

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p1033 : Nat.Prime 1033 := by
  apply certificate 1033 5 11 [2, 2, 2, 3, 43]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p43 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p883397 : Nat.Prime 883397 := by
  apply certificate 883397 2 20 [2, 2, 269, 821]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p269 (cons_prime p821 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p1321 : Nat.Prime 1321 := by
  apply certificate 1321 13 11 [2, 2, 2, 3, 5, 11]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p11 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p5889019 : Nat.Prime 5889019 := by
  apply certificate 5889019 2 23 [2, 3, 743, 1321]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p743 (cons_prime p1321 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p58890191 : Nat.Prime 58890191 := by
  apply certificate 58890191 23 26 [2, 5, 5889019]
  · exact (cons_prime p2 (cons_prime p5 (cons_prime p5889019 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p10531 : Nat.Prime 10531 := by
  apply certificate 10531 3 14 [2, 3, 3, 3, 3, 5, 13]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p3 (cons_prime p5 (cons_prime p13 no_primes)))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p419 : Nat.Prime 419 := by norm_num

private theorem p62851 : Nat.Prime 62851 := by
  apply certificate 62851 2 16 [2, 3, 5, 5, 419]
  · exact (cons_prime p2 (cons_prime p3 (cons_prime p5 (cons_prime p5 (cons_prime p419 no_primes)))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p3268253 : Nat.Prime 3268253 := by
  apply certificate 3268253 2 22 [2, 2, 13, 62851]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p13 (cons_prime p62851 no_primes))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p92818385201 : Nat.Prime 92818385201 := by
  apply certificate 92818385201 3 37 [2, 2, 2, 2, 5, 5, 71, 3268253]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p5 (cons_prime p71 (cons_prime p3268253 no_primes))))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p1954940829103463 : Nat.Prime 1954940829103463 := by
  apply certificate 1954940829103463 5 51 [2, 10531, 92818385201]
  · exact (cons_prime p2 (cons_prime p10531 (cons_prime p92818385201 no_primes)))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem p316035734432865828581 : Nat.Prime 316035734432865828581 := by
  apply certificate 316035734432865828581 2 69 [2, 2, 5, 59, 137, 1954940829103463]
  · exact (cons_prime p2 (cons_prime p2 (cons_prime p5 (cons_prime p59 (cons_prime p137 (cons_prime p1954940829103463 no_primes))))))
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem good : Squarefree (N - 2^27) := by
  change Squarefree (322692593021632453282658029451126176349 : ℕ)
  rw [show (322692593021632453282658029451126176349 : ℕ) = 19 * 16983820685349076488560948918480325071 from rfl]
  refine (Nat.squarefree_mul (m := 19) (n := 16983820685349076488560948918480325071) (by decide +kernel)).2 ⟨square_free_of_prime p19,?_⟩
  rw [show (16983820685349076488560948918480325071 : ℕ) = 1033 * 16441259133929406087667907955934487 from rfl]
  refine (Nat.squarefree_mul (m := 1033) (n := 16441259133929406087667907955934487) (by decide +kernel)).2 ⟨square_free_of_prime p1033,?_⟩
  rw [show (16441259133929406087667907955934487 : ℕ) = 883397 * 18611404763576745322508348971 from rfl]
  refine (Nat.squarefree_mul (m := 883397) (n := 18611404763576745322508348971) (by decide +kernel)).2 ⟨square_free_of_prime p883397,?_⟩
  rw [show (18611404763576745322508348971 : ℕ) = 58890191 * 316035734432865828581 from rfl]
  refine (Nat.squarefree_mul (m := 58890191) (n := 316035734432865828581) (by decide +kernel)).2 ⟨square_free_of_prime p58890191,?_⟩
  exact square_free_of_prime p316035734432865828581

theorem first_success :
    (∃ s : ℕ, 0 < s ∧ Squarefree s ∧ N = s + 2^27) ∧
    ∀ s i : ℕ, 0 ≤ i → Squarefree s → N = s + 2^i → 27 ≤ i := by
  have h : 2^27 < N := by decide +kernel
  refine ⟨⟨N - 2^27, Nat.sub_pos_of_lt h, good, (Nat.sub_add_cancel h.le).symm⟩, ?_⟩
  exact fun _ _ => needed

end Third26

#print axioms Third26.size
#print axioms Third26.positive
#print axioms Third26.N_squarefree
#print axioms Third26.upper
#print axioms Third26.first_success
