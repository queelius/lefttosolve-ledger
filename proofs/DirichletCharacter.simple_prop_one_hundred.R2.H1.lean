import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  let f := DirichletCharacter.LFunction χ
  let o : ℝ → ℝ := fun T =>
    if N f T (2 * T) = 0 then 0 else max (1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 0
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc
    obtain ⟨T₀, hT₀⟩ := h (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    rw [Filter.eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    have ho_nonneg : 0 ≤ o T := by
      dsimp [o]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
    have ho_le : o T ≤ 1 / ((j : ℝ) + 1) := by
      dsimp [o]
      split_ifs with hN0
      · positivity
      · apply max_le _ (by positivity)
        have hNpos : (0 : ℝ) < (N f T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hnat : j * N f T (2 * T) ≤ (j + 1) * Ns f T (2 * T) := by
          simpa using hT₀ T hT
        have hnatR : (j : ℝ) * (N f T (2 * T) : ℝ) ≤ ((j : ℝ) + 1) * (Ns f T (2 * T) : ℝ) := by
          exact_mod_cast hnat
        have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hmul : (1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) * (((j : ℝ) + 1) * (N f T (2 * T) : ℝ)) ≤
            (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * (N f T (2 * T) : ℝ)) := by
          have hL : (1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) * (((j : ℝ) + 1) * (N f T (2 * T) : ℝ)) =
              ((j : ℝ) + 1) * (N f T (2 * T) : ℝ) - ((j : ℝ) + 1) * (Ns f T (2 * T) : ℝ) := by
            field_simp [hNpos.ne']
          have hR : (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * (N f T (2 * T) : ℝ)) = (N f T (2 * T) : ℝ) := by
            field_simp [hjp.ne']
          linarith
        exact le_of_mul_le_mul_right hmul (mul_pos hjp hNpos)
    simpa [Real.norm_eq_abs, abs_of_nonneg ho_nonneg] using le_trans ho_le (le_of_lt hj)
  · intro T _
    dsimp [o]
    split_ifs with hN0
    · simp [f, hN0]
    · have hNpos : (0 : ℝ) < (N f T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hle : 1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ) ≤
          max (1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 0 := le_max_left _ _
      have hmul : (1 - max (1 - (Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 0) * (N f T (2 * T) : ℝ) ≤
          ((Ns f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) * (N f T (2 * T) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        linarith
      simpa [div_mul_cancel₀ _ hNpos.ne'] using hmul
