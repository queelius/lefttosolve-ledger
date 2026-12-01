import OMAReductions.R_oeis_a369967_R1

theorem OMA.solution : OMA.R_oeis_a369967_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hltZ := hN₀ N hNge
  set s : ℕ := ∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n
  have hltR : ((k : ℝ) + 1) * |5 * (s : ℝ) - (N : ℝ)| < 5 * (N : ℝ) := by
    have hcast : (((((k : ℤ) + 1) * |5 * ((s : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)|) : ℤ) : ℝ) <
        ((5 * ((N : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hltZ
    simpa [Int.cast_abs] using hcast
  rw [Real.dist_eq]
  have hrew : (s : ℝ) / (N : ℝ) - 1 / 5 = (5 * (s : ℝ) - (N : ℝ)) / (5 * (N : ℝ)) := by
    field_simp [hNpos.ne']
  rw [hrew, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 5 * (N : ℝ))]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep : |5 * (s : ℝ) - (N : ℝ)| / (5 * (N : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by linarith) hkpos]
    linarith
  exact lt_trans hstep hk
