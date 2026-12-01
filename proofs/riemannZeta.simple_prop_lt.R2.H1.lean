import OMAReductions.R_riemannZeta_simple_prop_lt_R2

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  rintro ⟨a, b, hbpos, hcab, h⟩
  let c0 : ℝ := (a : ℝ) / (b : ℝ)
  let o : ℝ → ℝ := fun T =>
    if N riemannZeta T (2 * T) = 0 then 0
    else max (c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0
  refine ⟨c0, hcab, o, ?_, ?_⟩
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
        have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hbpos
        have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hnat := hT₀ T hT
        have hnatR : ((j : ℝ) + 1) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
            ((j : ℝ) + 1) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
            (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
          exact_mod_cast hnat
        have hden : (0 : ℝ) < ((j : ℝ) + 1) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) :=
          mul_pos (mul_pos hjp hbR) hNpos
        have hmul : (c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
            (((j : ℝ) + 1) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) ≤
            (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) := by
          have hL : (c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
              (((j : ℝ) + 1) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) =
              ((j : ℝ) + 1) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) -
              ((j : ℝ) + 1) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) := by
            dsimp [c0]
            field_simp [hbR.ne', hNpos.ne']
          have hR : (1 / ((j : ℝ) + 1)) *
              (((j : ℝ) + 1) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) =
              (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
            field_simp [hjp.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hden
    simpa [Real.norm_eq_abs, abs_of_nonneg ho_nonneg] using le_trans ho_le (le_of_lt hj)
  · intro T _
    dsimp [o]
    split_ifs with hN0
    · simp [hN0]
    · have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hle : c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤
          max (c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 :=
        le_max_left _ _
      have hmul : (c0 - max (c0 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0) *
          (N riemannZeta T (2 * T) : ℝ) ≤
          ((Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
          (N riemannZeta T (2 * T) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        linarith
      simpa [div_mul_cancel₀ _ hNpos.ne'] using hmul
