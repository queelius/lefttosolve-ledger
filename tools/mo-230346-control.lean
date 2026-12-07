import OMAStatements.S_mo_230346

-- Sharpness control for mo-230346:
-- Replacing A = !![theta, theta^6; (theta^2)^(-1), 0] by the diagonal matrix
-- A_diag = !![theta^4, 0; 0, 0] destroys the rowSol vanishing property:
-- there exists a nonzero small rowSol y for A_diag.

namespace OMA.Control_mo_230346

open Matrix Filter OMA.S_mo_230346

section

variable {K : Type} [NormedField K] [CompleteSpace K] [CharP K 2] [IsUltrametricDist K]

private lemma add_self_c (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [← two_mul, h2, zero_mul]

private lemma neg_eq_self_c (x : K) : -x = x := by
  calc -x = -x + (x + x) := by rw [add_self_c, add_zero]
    _ = (-x + x) + x := by ring
    _ = x := by simp

private lemma sub_eq_add_c (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_c]

private lemma add_sq_c (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h := add_self_c (x * y)
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h, add_zero]

private lemma add_pow4_c (x y : K) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [add_sq_c]
    _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := add_sq_c _ _
    _ = x ^ 4 + y ^ 4 := by ring

private lemma norm_add_le_max_c (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max (x + y) x 0
  simp only [dist_eq_norm, add_sub_cancel_left, sub_zero] at h
  simpa [max_comm] using h

private lemma banach_c (f : K → K) (r : ℝ) (hr : 0 ≤ r)
    (hmaps : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ r)
    (hcontr : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x : K, ‖x‖ ≤ r ∧ f x = x := by
  let u : ℕ → K := fun n => f^[n] 0
  have hu_mem : ∀ n, ‖u n‖ ≤ r := by
    intro n; induction n with
    | zero => simpa [u] using hr
    | succ n ih =>
      rw [show u (n + 1) = f (u n) from Function.iterate_succ_apply' f n 0]
      exact hmaps (u n) ih
  have hu_step : ∀ n, dist (u n) (u (n + 1)) ≤ r * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      simp only [u, Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, mul_one,
        dist_eq_norm, zero_sub, norm_neg]
      exact hmaps 0 (by simpa using hr)
    | succ n ih =>
      have h1 : u (n + 1) = f (u n) := Function.iterate_succ_apply' f n 0
      have h2 : u (n + 2) = f (u (n + 1)) := Function.iterate_succ_apply' f (n + 1) 0
      rw [h1, h2, dist_eq_norm]
      calc ‖f (u n) - f (u (n + 1))‖ ≤ (1 / 2 : ℝ) * ‖u n - u (n + 1)‖ :=
            hcontr _ _ (hu_mem n) (hu_mem (n + 1))
        _ = (1 / 2 : ℝ) * dist (u n) (u (n + 1)) := by rw [dist_eq_norm]
        _ ≤ (1 / 2 : ℝ) * (r * (1 / 2 : ℝ) ^ n) := by linarith
        _ = r * (1 / 2 : ℝ) ^ (n + 1) := by ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) r (by norm_num) hu_step)
  have hx_le : ‖x‖ ≤ r := le_of_tendsto hx.norm (Eventually.of_forall hu_mem)
  have hfx : Tendsto (fun n => f (u n)) atTop (nhds (f x)) := by
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖f (u n) - f x‖ ≤ (1 / 2 : ℝ) * ‖u n - x‖ := hcontr _ _ (hu_mem n) hx_le
      _ = (1 / 2 : ℝ) * dist (u n) x := by rw [dist_eq_norm]
      _ < ε := by linarith [hN n hn]
  have hsh : Tendsto (fun n => f (u n)) atTop (nhds x) := by
    have : (fun n => f (u n)) = fun n => u (n + 1) := by
      funext n; exact (Function.iterate_succ_apply' f n 0).symm
    rw [this]; exact hx.comp (tendsto_add_atTop_nat 1)
  exact ⟨x, hx_le, tendsto_nhds_unique hfx hsh⟩

theorem sharpness_diag_rowSol_nonzero (θ : K) (hθ : ‖θ‖ = 2) :
    ∃ y : ℕ → Ix → K, rowSol θ !![θ ^ 4, 0; 0, 0] y ∧ y ≠ 0 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have h0 : ∃ c₀ : K, ‖c₀‖ ≤ 1 / 16 ∧ c₀ ≠ 0 ∧ θ ^ 2 * c₀ ^ 4 + θ ^ 4 * c₀ ^ 2 + c₀ = 0 := by
    let T : K → K := fun c => (θ ^ 4)⁻¹ + (θ ^ 2)⁻¹ * c ^ 3
    have hmaps : ∀ c, ‖c‖ ≤ (1 / 16 : ℝ) → ‖T c‖ ≤ (1 / 16 : ℝ) := by
      intro c hc
      refine (norm_add_le_max_c _ _).trans (max_le ?_ ?_)
      · rw [norm_inv, norm_pow, hθ]; norm_num
      · rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
        have := pow_le_pow_left₀ (norm_nonneg c) hc 3
        norm_num at this ⊢; linarith
    have hcontr : ∀ x y, ‖x‖ ≤ (1 / 16 : ℝ) → ‖y‖ ≤ (1 / 16 : ℝ) →
        ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x y hx hy
      have hdiff : T x - T y = (θ ^ 2)⁻¹ * ((x - y) * (x ^ 2 + x * y + y ^ 2)) := by
        simp only [T]; ring
      rw [hdiff, norm_mul, norm_inv, norm_pow, norm_mul, hθ]
      have hq : ‖x ^ 2 + x * y + y ^ 2‖ ≤ (1 / 16 : ℝ) ^ 2 := by
        refine (norm_add_le_max_c _ _).trans (max_le ((norm_add_le_max_c _ _).trans (max_le ?_ ?_)) ?_)
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hx 2
        · rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg y) hy 2
      norm_num at hq ⊢; nlinarith [norm_nonneg (x - y)]
    obtain ⟨c₀, hc₀, hfix⟩ := banach_c T (1 / 16) (by norm_num) hmaps hcontr
    have hne : c₀ ≠ 0 := by
      intro h; rw [h] at hfix; simp [T] at hfix
      exact hθ0 hfix
    have heq : θ ^ 2 * c₀ ^ 4 + θ ^ 4 * c₀ ^ 2 + c₀ = 0 := by
      have h := congrArg (fun t => θ ^ 4 * c₀ * t) hfix
      dsimp only [T] at h
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      have hθ4 : θ ^ 4 ≠ 0 := pow_ne_zero 4 hθ0
      have hl : θ ^ 4 * c₀ * ((θ ^ 4)⁻¹ + (θ ^ 2)⁻¹ * c₀ ^ 3) = c₀ + θ ^ 2 * c₀ ^ 4 := by
        field_simp [hθ0, hθ2, hθ4]; try ring
      rw [hl] at h
      have hs := add_self_c (θ ^ 4 * c₀ ^ 2)
      linear_combination h + hs
    exact ⟨c₀, hc₀, hne, heq⟩
  have hstep : ∀ (n : ℕ) (cp : K), ‖cp‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n →
      ∃ c : K, ‖c‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ∧
        θ ^ 2 * c ^ 4 + θ ^ 4 * c ^ 2 + c = cp ^ 4 := by
    intro n cp hcp
    let r : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 32 := by
      have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      dsimp [r]; norm_num at this ⊢; linarith
    have hr2 : r ^ 2 ≤ r / 32 := by nlinarith
    have hr3 : r ^ 3 ≤ r / 1024 := by nlinarith
    have hr4 : r ^ 4 ≤ r / 32768 := by nlinarith
    let F : K → K := fun c => cp ^ 4 + θ ^ 2 * c ^ 4 + θ ^ 4 * c ^ 2
    have hmaps : ∀ c, ‖c‖ ≤ r → ‖F c‖ ≤ r := by
      intro c hc
      refine (norm_add_le_max_c _ _).trans (max_le ((norm_add_le_max_c _ _).trans (max_le ?_ ?_)) ?_)
      · rw [norm_pow]
        have hcp2 : ‖cp‖ ≤ 2 * r := by
          have : (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n = 2 * r := by dsimp [r]; ring
          linarith
        have h4 := pow_le_pow_left₀ (norm_nonneg cp) hcp2 4
        have : (2 * r) ^ 4 = 16 * r ^ 4 := by ring
        linarith
      · rw [norm_mul, norm_pow, norm_pow, hθ]
        have h4 := pow_le_pow_left₀ (norm_nonneg c) hc 4
        norm_num; linarith
      · rw [norm_mul, norm_pow, norm_pow, hθ]
        have h2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
        norm_num; linarith
    have hcontr : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x y hx hy
      have hd : ‖x - y‖ ≤ r := by
        rw [sub_eq_add_c]; exact (norm_add_le_max_c _ _).trans (max_le hx hy)
      have hdiff : F x - F y = θ ^ 2 * (x - y) ^ 4 + θ ^ 4 * (x - y) ^ 2 := by
        dsimp only [F]
        have hsq : (x - y) ^ 2 = x ^ 2 - y ^ 2 := by rw [sub_eq_add_c, sub_eq_add_c, add_sq_c]
        have hp4 : (x - y) ^ 4 = x ^ 4 - y ^ 4 := by rw [sub_eq_add_c, sub_eq_add_c, add_pow4_c]
        rw [hsq, hp4]; ring
      rw [hdiff]
      refine (norm_add_le_max_c _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_pow, norm_pow, hθ]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hd 3
        have h4 : ‖x - y‖ ^ 4 = ‖x - y‖ ^ 3 * ‖x - y‖ := by ring
        norm_num; nlinarith [norm_nonneg (x - y)]
      · rw [norm_mul, norm_pow, norm_pow, hθ]
        norm_num; nlinarith [norm_nonneg (x - y)]
    obtain ⟨c, hc, hfix⟩ := banach_c F r hr_pos.le hmaps hcontr
    refine ⟨c, hc, ?_⟩
    have hs1 := add_self_c (cp ^ 4)
    have hs2 := add_self_c c
    linear_combination hfix - hs1 + hs2
  classical
  obtain ⟨c₀, hc₀, hc₀_ne, hc₀_eq⟩ := h0
  let P : ℕ → Type := fun n => {c : K // ‖c‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n}
  let seq : ∀ n, P n := Nat.rec ⟨c₀, by simpa using hc₀⟩
    (fun n p => let hs := hstep n p.1 p.2; ⟨hs.choose, hs.choose_spec.1⟩)
  let c : ℕ → K := fun n => (seq n).1
  let pc : ℕ → K := fun n => match n with | 0 => 0 | k + 1 => c k
  have hc_le : ∀ n, ‖c n‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := fun n => (seq n).2
  have hEq : ∀ n, θ ^ 2 * (c n) ^ 4 + θ ^ 4 * (c n) ^ 2 + c n = (pc n) ^ 4 := by
    intro n; cases n with
    | zero => dsimp only [c, pc, seq]; simpa using hc₀_eq
    | succ k => exact (hstep k (seq k).1 (seq k).2).choose_spec.2
  let y : ℕ → Ix → K := fun n i =>
    match i with
    | Sum.inl 0 => θ * (c n) ^ 2 + (pc n) ^ 2
    | Sum.inl 1 => 0
    | Sum.inr 0 => c n
    | Sum.inr 1 => 0
  have hpc_eq : ∀ n, prev y n (Sum.inr 0) = pc n := by intro n; cases n <;> rfl
  have hzero_tend : ∀ (u : ℕ → K) (C : ℝ), (∀ n, ‖u n‖ ≤ C * (1 / 2 : ℝ) ^ n) →
      Tendsto u atTop (nhds 0) := by
    intro u C hC
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hC ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro i; rcases i with i | i
    · fin_cases i
      · exact hzero_tend (fun n => y n (Sum.inl 0)) 1 (fun n => by
          dsimp only [y]; rw [one_mul]
          refine (norm_add_le_max_c _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_pow, hθ]
            have h1 := hc_le n
            have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith [norm_nonneg (c n)]
          · cases n with
            | zero => simp [pc]
            | succ k =>
              dsimp only [pc]; rw [norm_pow]
              have h1 := hc_le k
              have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have h3 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
              nlinarith [norm_nonneg (c k)])
      · exact tendsto_const_nhds
    · fin_cases i
      · exact hzero_tend c (1 / 16) hc_le
      · exact tendsto_const_nhds
  · intro n; funext i; rcases i with i | i
    · fin_cases i
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_c, hpc_eq, y]; ring
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_c, y]
        cases n <;> simp [prev, y]
    · fin_cases i
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_c, y]
        rw [add_sq_c]
        have hs1 := add_self_c ((pc n) ^ 4)
        have hs2 := add_self_c (c n)
        linear_combination hEq n + hs1 - hs2
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_c, y]
  · intro hy0
    exact hc₀_ne (congrFun (congrFun hy0 0) (Sum.inr 0))

end

end OMA.Control_mo_230346
