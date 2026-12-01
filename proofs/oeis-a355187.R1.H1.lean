import OMAReductions.R_oeis_a355187_R1

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, ?_⟩
  intro n hn
  have h1 := hN n hn
  have h1r : ((k : ℝ) + 1) * |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| <
      16 * (10 : ℝ) ^ n := by
    have hcast :
        (((k : ℤ) + 1) * |16 * (((OMA.S_oeis_a355187.a n) : ℕ) : ℤ) - 15 * (((10 ^ n) : ℕ) : ℤ)| : ℝ) <
        ((16 * (((10 ^ n) : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1
    push_cast at hcast
    exact hcast
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have hdenpos : (0 : ℝ) < 16 * (10 : ℝ) ^ n := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff : (OMA.S_oeis_a355187.a n : ℝ) / (10 : ℝ) ^ n - 15 / 16 =
      (16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n) / (16 * (10 : ℝ) ^ n) := by
    field_simp
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hdenpos]
  have hlt : |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| / (16 * (10 : ℝ) ^ n) <
      1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hdenpos hkpos]
    linarith
  exact hlt.trans hk
