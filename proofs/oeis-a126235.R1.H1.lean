import OMAReductions.R_oeis_a126235_R1

theorem OMA.solution : OMA.R_oeis_a126235_R1.H1 := by
  intro h n hn
  obtain ⟨hex, hlen⟩ := h n hn
  refine ⟨hex, fun T hT => ?_⟩
  rw [hlen T hT]
  set m : ℕ := 2 * (n + 1) / 3
  set k : ℕ := Nat.log 2 m
  have hm_pos : 0 < m := by omega
  have hpow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have hpow_gt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hdiv_le : 3 * m ≤ 2 * (n + 1) := Nat.mul_div_le (2 * (n + 1)) 3
  have hdiv_lt : 2 * (n + 1) < 3 * (m + 1) := by omega
  have hdiv_leR : (m : ℝ) ≤ (2 * ((n : ℝ) + 1)) / 3 := by
    have : (3 : ℝ) * (m : ℝ) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast hdiv_le
    linarith
  have hdiv_ltR : (2 * ((n : ℝ) + 1)) / 3 < (m : ℝ) + 1 := by
    have : 2 * ((n : ℝ) + 1) < (3 : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hdiv_lt
    linarith
  have hpow_leR : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hpow_le
  have hpow_ltR : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
    have : m + 1 ≤ 2 ^ (k + 1) := hpow_gt
    exact_mod_cast this
  have hx_lo : (2 : ℝ) ^ k ≤ (2 * ((n : ℝ) + 1)) / 3 := le_trans hpow_leR hdiv_leR
  have hx_hi : (2 * ((n : ℝ) + 1)) / 3 < (2 : ℝ) ^ (k + 1) := lt_of_lt_of_le hdiv_ltR hpow_ltR
  have hx_pos : (0 : ℝ) < (2 * ((n : ℝ) + 1)) / 3 := by positivity
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog_lo : (k : ℝ) ≤ Real.logb 2 (2 * ((n : ℝ) + 1) / 3) := by
    rw [Real.le_logb_iff_rpow_le h2_gt1 hx_pos]
    simpa [Real.rpow_natCast] using hx_lo
  have hlog_hi : Real.logb 2 (2 * ((n : ℝ) + 1) / 3) < (k : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow h2_gt1 hx_pos]
    have hpow_eq : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
      rw [← Nat.cast_succ, Real.rpow_natCast]
    rw [hpow_eq]
    exact hx_hi
  symm
  rw [Int.floor_eq_iff]
  exact ⟨by simpa using hlog_lo, by simpa using hlog_hi⟩
