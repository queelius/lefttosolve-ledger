import OMAReductions.R_opg_diracs_conjecture_R1

theorem OMA.solution : OMA.R_opg_diracs_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) / 2, ?_⟩
  intro P hP
  obtain ⟨p, hp, hle⟩ := hC P hP
  refine ⟨p, hp, ?_⟩
  have hreal : (P.card : ℝ) ≤ 2 * (OMA.S_opg_diracs_conjecture.linesThrough P p : ℝ) + (C : ℝ) := by
    exact_mod_cast hle
  linarith
