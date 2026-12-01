import OMAReductions.R_oeis_a294647_R1

theorem OMA.solution : OMA.R_oeis_a294647_R1.H1 := by
  intro h a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h a ha k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hNge : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hNpos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hltZ := hN₀ n hNge
  set c : ℕ := ((Finset.Icc 1 n).filter (fun i => a i = 1)).card
  have hltR : ((k : ℝ) + 1) * |2 * (c : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    have hcast : (((((k : ℤ) + 1) * |2 * ((c : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)|) : ℤ) : ℝ) <
        ((2 * ((n : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hltZ
    simpa [Int.cast_abs] using hcast
  rw [Real.dist_eq]
  have hrew : (c : ℝ) / (n : ℝ) - 1 / 2 = (2 * (c : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
    field_simp [hNpos.ne']
  rw [hrew, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ))]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep : |2 * (c : ℝ) - (n : ℝ)| / (2 * (n : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by linarith) hkpos]
    linarith
  exact lt_trans hstep hk
