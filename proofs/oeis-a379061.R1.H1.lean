import OMAReductions.R_oeis_a379061_R1

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  have ev1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h1 m).and ev1).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnI : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hn
    have hstep : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ 1 + 1 / ((m : ℝ) + 1) := by
      apply le_of_mul_le_mul_right _ (mul_pos hmR hnR)
      have hL : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) * (((m : ℝ) + 1) * (n : ℝ)) =
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        field_simp [hnR.ne']
      have hR : (1 + 1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (n : ℝ)) = ((m : ℝ) + 2) * (n : ℝ) := by
        field_simp [hmR.ne']
        ring
      linarith
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h2 m).and_eventually ev1).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnI : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hstep : 1 - 1 / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      apply le_of_mul_le_mul_right _ (mul_pos hmR hnR)
      have hL : (1 - 1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (n : ℝ)) = (m : ℝ) * (n : ℝ) := by
        field_simp [hmR.ne']
        ring
      have hR : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) * (((m : ℝ) + 1) * (n : ℝ)) =
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        field_simp [hnR.ne']
      linarith
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h3 m).and ev1).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnI : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hstep : -1 - 1 / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      apply le_of_mul_le_mul_right _ (mul_pos hmR hnR)
      have hL : (-1 - 1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (n : ℝ)) = -(((m : ℝ) + 2) * (n : ℝ)) := by
        field_simp [hmR.ne']
        ring
      have hR : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) * (((m : ℝ) + 1) * (n : ℝ)) =
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        field_simp [hnR.ne']
      linarith
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h4 m).and_eventually ev1).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnI : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hn
    have hstep : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ -1 + 1 / ((m : ℝ) + 1) := by
      apply le_of_mul_le_mul_right _ (mul_pos hmR hnR)
      have hL : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) * (((m : ℝ) + 1) * (n : ℝ)) =
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        field_simp [hnR.ne']
      have hR : (-1 + 1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (n : ℝ)) = -((m : ℝ) * (n : ℝ)) := by
        field_simp [hmR.ne']
        ring
      linarith
    linarith
