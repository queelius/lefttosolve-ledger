/-
Alexander Richard Towell, 2026. Developed with Shannon (Antigravity).
Ordered-subset harmonic bound and denominator-removal theorem for short
unit-fraction representations of 1 from the two-sided harmonic gap.
-/
import ERootGaps

namespace HarmonicWindow
open Real Finset
noncomputable section

private lemma sum_split_inter_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    ∑ x ∈ A, f x = ∑ x ∈ A ∩ B, f x + ∑ x ∈ A \ B, f x := by
  have hdisj : Disjoint (A ∩ B) (A \ B) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [← sum_union hdisj, hunion]

/-- Among finite sets of integers `≥ n` of cardinality at most `k`, the
    consecutive interval `[n, n + k)` maximizes the sum of reciprocals. -/
theorem sum_inv_le_Ico {R : Finset ℕ} {n k : ℕ} (hn : 1 ≤ n)
    (hmin : ∀ d ∈ R, n ≤ d) (hcard : R.card ≤ k) :
    ∑ d ∈ R, (d : ℝ)⁻¹ ≤ ∑ i ∈ Ico n (n + k), (i : ℝ)⁻¹ := by
  let I := Ico n (n + k)
  have hIcard : I.card = k := by simp [I]
  have hnk : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + k by omega)
  have hR := sum_split_inter_sdiff R I (fun d => (d : ℝ)⁻¹)
  have hI := sum_split_inter_sdiff I R (fun i => (i : ℝ)⁻¹)
  have hdiff_card : (R \ I).card ≤ (I \ R).card := by
    have h1 := card_inter_add_card_sdiff R I
    have h2 := card_inter_add_card_sdiff I R
    rw [inter_comm] at h2
    omega
  have hRI : ∑ d ∈ R \ I, (d : ℝ)⁻¹ ≤
      ((R \ I).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹ := by
    calc
      ∑ d ∈ R \ I, (d : ℝ)⁻¹
          ≤ ∑ _d ∈ R \ I, ((n + k : ℕ) : ℝ)⁻¹ := by
            refine sum_le_sum fun d hd => ?_
            rw [mem_sdiff] at hd
            have hdn : n ≤ d := hmin d hd.1
            have hnot : ¬ (n ≤ d ∧ d < n + k) := by
              simpa [I, mem_Ico] using hd.2
            have hle : ((n + k : ℕ) : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (show n + k ≤ d by omega)
            exact inv_anti₀ hnk hle
      _ = ((R \ I).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹ := by
            simp [nsmul_eq_mul]
  have hIR : ((I \ R).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹ ≤
      ∑ i ∈ I \ R, (i : ℝ)⁻¹ := by
    calc
      ((I \ R).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹
          = ∑ _i ∈ I \ R, ((n + k : ℕ) : ℝ)⁻¹ := by
            simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ I \ R, (i : ℝ)⁻¹ := by
            refine sum_le_sum fun i hi => ?_
            rw [mem_sdiff] at hi
            have hiI : n ≤ i ∧ i < n + k := by
              simpa [I, mem_Ico] using hi.1
            have hi0 : (0 : ℝ) < (i : ℝ) := by
              exact_mod_cast (show 0 < i by omega)
            have hle : (i : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
              exact_mod_cast (show i ≤ n + k by omega)
            exact inv_anti₀ hi0 hle
  have hmid : ((R \ I).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹ ≤
      ((I \ R).card : ℝ) * ((n + k : ℕ) : ℝ)⁻¹ := by
    have hcardR : ((R \ I).card : ℝ) ≤ ((I \ R).card : ℝ) := by
      exact_mod_cast hdiff_card
    exact mul_le_mul_of_nonneg_right hcardR (inv_nonneg.mpr hnk.le)
  rw [hR, hI, inter_comm I R]
  linarith

/-- Consecutive closed-interval form of the ordered-subset harmonic bound. -/
theorem sum_inv_le_block {R : Finset ℕ} {n l : ℕ} (hn : 1 ≤ n) (hl : n ≤ l)
    (hmin : ∀ d ∈ R, n ≤ d) (hcard : R.card ≤ l - n + 1) :
    ∑ d ∈ R, (d : ℝ)⁻¹ ≤ block n l := by
  have h := sum_inv_le_Ico hn hmin hcard
  have heq : Ico n (n + (l - n + 1)) = Icc n l := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  rw [heq] at h
  exact h

/-- Abstract denominator-removal step given any positive gap lower bound
    `1 < (1 - block n l) * n^2 * T`. -/
private theorem large_denominators_of_gap {n l j : ℕ} {T : ℝ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hl : n ≤ l) (hT : 0 < T)
    (hgap : 1 < (1 - block n l) * ((n : ℝ) ^ 2 * T))
    (hmin : ∀ d ∈ S, n ≤ d)
    (hsum : ∑ d ∈ S, (d : ℝ)⁻¹ = 1)
    (hcard : S.card ≤ (l - n + 2) + j) :
    (S.filter fun (d : ℕ) => ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T ≤ (d : ℝ)).card ≤ j := by
  set L : Finset ℕ := S.filter fun (d : ℕ) => ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T ≤ (d : ℝ)
  by_contra hgt
  push Not at hgt
  obtain ⟨L', hL'sub, hL'card⟩ := exists_subset_card_eq hgt
  have hL'S : L' ⊆ S := hL'sub.trans (filter_subset _ _)
  let R := S \ L'
  have hRcard : R.card ≤ l - n + 1 := by
    have hs : R.card = S.card - L'.card := by
      dsimp only [R]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL'S]
    omega
  have hRsum : ∑ d ∈ R, (d : ℝ)⁻¹ ≤ block n l :=
    sum_inv_le_block hn hl (fun d hd => hmin d (mem_sdiff.mp hd).1) hRcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T := by positivity
  have hL'sum : ∑ d ∈ L', (d : ℝ)⁻¹ ≤ ((n : ℝ) ^ 2 * T)⁻¹ := by
    calc
      ∑ d ∈ L', (d : ℝ)⁻¹
          ≤ ∑ _d ∈ L', (((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T)⁻¹ := by
            refine sum_le_sum fun d hd => ?_
            have hdL : ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T ≤ (d : ℝ) :=
              (mem_filter.mp (hL'sub hd)).2
            exact inv_anti₀ hB_pos hdL
      _ = ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * T)⁻¹ := by
            rw [sum_const, hL'card, nsmul_eq_mul]
      _ = ((n : ℝ) ^ 2 * T)⁻¹ := by
            field_simp [hj_pos.ne', hn_pos.ne', hT.ne']
  have hsplit : ∑ d ∈ R, (d : ℝ)⁻¹ + ∑ d ∈ L', (d : ℝ)⁻¹ = 1 := by
    rw [sum_sdiff hL'S, hsum]
  have hle : 1 - block n l ≤ ((n : ℝ) ^ 2 * T)⁻¹ := by linarith
  have hprod_le : (1 - block n l) * ((n : ℝ) ^ 2 * T) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ (n : ℝ) ^ 2 * T by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at hmul
  linarith

/-- Removing `j + 1` denominators at least `(j + 1) * n^2 * gapFactor n`
    from a unit-fraction representation of 1 of length at most `h(n) + j`
    contradicts `root_gap`. Here `l = M - 1` satisfies `block n l ≤ 1`,
    so `h(n) = l - n + 2`. -/
theorem large_denominators_le {n l j : ℕ} {S : Finset ℕ}
    (hn : 37 ≤ n) (hn_hi : n ≤ 10 ^ 100000000) (hl : n ≤ l)
    (hblock : block n l ≤ 1)
    (hmin : ∀ d ∈ S, n ≤ d)
    (hsum : ∑ d ∈ S, (d : ℝ)⁻¹ = 1)
    (hcard : S.card ≤ (l - n + 2) + j) :
    (S.filter fun (d : ℕ) => ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d : ℝ)).card ≤ j := by
  have hgap0 : 1 < |block n l - 1| * (n : ℝ) ^ 2 * gapFactor n := by
    simpa only [block, gapFactor] using root_gap hn hl (Or.inl hblock) hn_hi
  clear hn_hi
  have habs : |block n l - 1| = 1 - block n l := by
    rw [abs_of_nonpos (sub_nonpos.mpr hblock), neg_sub]
  rw [habs, mul_assoc] at hgap0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT_pos : (0 : ℝ) < gapFactor n := by
    unfold gapFactor
    exact lt_min (Real.sqrt_pos.mpr hn_pos) (by norm_num)
  exact large_denominators_of_gap (by omega) hl hT_pos hgap0 hmin hsum hcard

/-- At the first crossing length `h(n) = l - n + 2` (`j = 0`), every
    denominator is strictly below `n^2 * min (√n) (5 * 10^12)`. -/
theorem first_length_denom_lt {n l : ℕ} {S : Finset ℕ}
    (hn : 37 ≤ n) (hn_hi : n ≤ 10 ^ 100000000) (hl : n ≤ l)
    (hblock : block n l ≤ 1)
    (hmin : ∀ d ∈ S, n ≤ d)
    (hsum : ∑ d ∈ S, (d : ℝ)⁻¹ = 1)
    (hcard : S.card ≤ l - n + 2) :
    ∀ d ∈ S, (d : ℝ) < (n : ℝ) ^ 2 * min (√(n : ℝ)) 5000000000000 := by
  have h0 := large_denominators_le (j := 0) hn hn_hi hl hblock hmin hsum (by clear hn_hi; omega)
  clear hn_hi
  have hemp : (S.filter fun (d : ℕ) =>
      ((0 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d : ℝ)) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  intro d hd
  by_contra hge
  push Not at hge
  have hmem : d ∈ S.filter fun (d : ℕ) =>
      ((0 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d : ℝ) := by
    rw [mem_filter]
    refine ⟨hd, ?_⟩
    simpa [gapFactor] using hge
  rw [hemp] at hmem
  exact notMem_empty d hmem

/-- At length `h(n) + 1 = l - n + 3` (`j = 1`), at most one denominator
    can reach `2 * n^2 * min (√n) (5 * 10^12)`. -/
theorem second_length_denom_lt {n l : ℕ} {S : Finset ℕ}
    (hn : 37 ≤ n) (hn_hi : n ≤ 10 ^ 100000000) (hl : n ≤ l)
    (hblock : block n l ≤ 1)
    (hmin : ∀ d ∈ S, n ≤ d)
    (hsum : ∑ d ∈ S, (d : ℝ)⁻¹ = 1)
    (hcard : S.card ≤ l - n + 3) :
    ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ ≠ d₂ →
      min (d₁ : ℝ) (d₂ : ℝ) < 2 * (n : ℝ) ^ 2 * min (√(n : ℝ)) 5000000000000 := by
  have h1 := large_denominators_le (j := 1) hn hn_hi hl hblock hmin hsum (by clear hn_hi; omega)
  clear hn_hi
  intro d₁ hd₁ d₂ hd₂ hne
  by_contra hge
  push Not at hge
  have hle1 : ((1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d₁ : ℝ) := by
    have := (le_min_iff.mp hge).1
    simpa [gapFactor] using this
  have hle2 : ((1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d₂ : ℝ) := by
    have := (le_min_iff.mp hge).2
    simpa [gapFactor] using this
  set L : Finset ℕ := S.filter fun (d : ℕ) =>
    ((1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * gapFactor n ≤ (d : ℝ)
  have h1' : L.card ≤ 1 := h1
  have hpair : ({d₁, d₂} : Finset ℕ) ⊆ L := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨hd₁, hle1⟩
    · exact mem_filter.mpr ⟨hd₂, hle2⟩
  have h2 : 2 ≤ L.card := by
    calc 2 = ({d₁, d₂} : Finset ℕ).card := (card_pair hne).symm
      _ ≤ L.card := card_le_card hpair
  omega

/-- On `37 ≤ n ≤ 25 * 10^24`, `min (√n) (5 * 10^12) = √n`, giving the
    pure `n^(5/2)` denominator cap directly. -/
theorem large_denominators_sqrt_le {n l j : ℕ} {S : Finset ℕ}
    (hn : 37 ≤ n) (hn_hi : n ≤ 25 * 10 ^ 24) (hl : n ≤ l)
    (hblock : block n l ≤ 1)
    (hmin : ∀ d ∈ S, n ≤ d)
    (hsum : ∑ d ∈ S, (d : ℝ)⁻¹ = 1)
    (hcard : S.card ≤ (l - n + 2) + j) :
    (S.filter fun (d : ℕ) => ((j + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * √(n : ℝ) ≤ (d : ℝ)).card ≤ j := by
  have hsqrt : √(n : ℝ) ≤ 5000000000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact_mod_cast (show n ≤ 5000000000000 ^ 2 by omega)
  have hgf : gapFactor n = √(n : ℝ) := min_eq_left hsqrt
  have h26 : 25 * 10 ^ 24 ≤ (10 : ℕ) ^ 26 := by decide
  have hpow : (10 : ℕ) ^ 26 ≤ (10 : ℕ) ^ 100000000 :=
    pow_le_pow_right₀ (show 1 ≤ (10 : ℕ) by decide) (show 26 ≤ 100000000 by decide)
  have hbig : n ≤ (10 : ℕ) ^ 100000000 := hn_hi.trans (h26.trans hpow)
  have hres := large_denominators_le hn hbig hl hblock hmin hsum hcard
  rwa [hgf] at hres

end
end HarmonicWindow
