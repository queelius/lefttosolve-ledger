import OMAStatements.S_mo_132786

-- Sharpness control for mo-132786:
-- Demonstrates why strict positivity 0 < sigma is necessary for scale invariance of gain:
-- for n = 3, x = ![0, 1, 2], u = ![0, 1, 0], we have gain x u = 1 while at sigma = 0,
-- gain x (fun i => 0 + 0 * x i + 0 * u i) = 0.

open OMA.S_mo_132786

theorem control_sigma_zero_breaks_gain_invariance :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let u : Fin 3 → ℝ := ![0, 1, 0]
    gain x (fun i => 0 + 0 * x i + 0 * u i) ≠ gain x u := by
  intro x u
  have hnull0 : nullRSS x (fun i => 0 + 0 * x i + 0 * u i) = 0 := by
    unfold nullRSS
    have hmem : (0 : ℝ) ∈ {v | ∃ s a : ℝ, v = loss x (fun i => 0 + 0 * x i + 0 * u i) ∅ s a a} :=
      ⟨0, 0, by simp [loss]⟩
    have hlb : ∀ v ∈ {v | ∃ s a : ℝ, v = loss x (fun i => 0 + 0 * x i + 0 * u i) ∅ s a a}, (0 : ℝ) ≤ v := by
      rintro v ⟨s, a, rfl⟩
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)
  have hgain0 : gain x (fun i => 0 + 0 * x i + 0 * u i) = 0 := by
    unfold gain
    rw [hnull0]
    simp
  have hnull_pos : (1 / 6 : ℝ) ≤ nullRSS x u := by
    unfold nullRSS
    refine le_csInf ⟨_, 0, 0, rfl⟩ ?_
    rintro v ⟨s, a, rfl⟩
    simp only [loss, Fin.sum_univ_three, x, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.notMem_empty, ↓reduceIte]
    nlinarith [sq_nonneg (a + s - 1 / 3), sq_nonneg s]
  have halt0 : alternativeRSS x u = 0 := by
    unfold alternativeRSS
    have hlb : ∀ v ∈ {v | ∃ S ∈ candidates x u, ∃ s a b : ℝ, v = loss x u S s a b}, (0 : ℝ) ≤ v := by
      rintro v ⟨S, _, s, a, b, rfl⟩
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 := rfl
    have hx2 : x 2 = 2 := rfl
    have hx2' : x ⟨2, by decide⟩ = 2 := rfl
    have hu0 : u 0 = 0 := rfl
    have hu1 : u 1 = 1 := rfl
    have hu2 : u 2 = 0 := rfl
    have hu2' : u ⟨2, by decide⟩ = 0 := rfl
    have hcross : crossingSlopes x u = {-1, 0, 1} := by
      ext t
      simp only [crossingSlopes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨hlt, _⟩, rfl⟩
        fin_cases a <;> fin_cases b
        all_goals
          first
          | exact absurd hlt (by decide)
          | (change (u _ - u _) / (x _ - x _) = -1 ∨ _ ∨ _; norm_num [hx0, hx1, hx2, hx2', hu0, hu1, hu2, hu2'])
      · intro ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨1, 2, ⟨by decide, by rw [hx1, hx2]; norm_num⟩, by rw [hx1, hx2, hu1, hu2]; norm_num⟩
        · exact ⟨0, 2, ⟨by decide, by rw [hx0, hx2]; norm_num⟩, by rw [hx0, hx2, hu0, hu2]; norm_num⟩
        · exact ⟨0, 1, ⟨by decide, by rw [hx0, hx1]; norm_num⟩, by rw [hx0, hx1, hu0, hu1]; norm_num⟩
    have hs_mem : (1 / 2 : ℝ) ∈ intervalSamples (crossingSlopes x u) := by
      rw [hcross]
      unfold intervalSamples
      have hne : ({-1, 0, 1} : Finset ℝ).Nonempty := by simp
      rw [dif_pos hne]
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, by simp, ?_⟩)
      have hfilt : (({-1, 0, 1} : Finset ℝ).filter fun b => (0 : ℝ) < b) = {1} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hb⟩ <;> linarith
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by norm_num⟩
      simp only [hfilt, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
      norm_num
    let S := Finset.univ.filter fun i : Fin 3 => rank x u (1 / 2 : ℝ) i < 2
    have hS_cand : S ∈ candidates x u := by
      unfold candidates
      refine Finset.mem_biUnion.mpr ⟨1 / 2, hs_mem, Finset.mem_image.mpr ⟨2, by decide, rfl⟩⟩
    have hS_eq : S = {0, 2} := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i
      · have hflt : (Finset.univ.filter fun j : Fin 3 =>
            u j - 1 / 2 * x j < u 0 - 1 / 2 * x 0 ∨
            (u j - 1 / 2 * x j = u 0 - 1 / 2 * x 0 ∧ j < 0)) = {2} := by
          ext j; fin_cases j <;> simp [hx0, hx1, hx2, hu0, hu1, hu2] <;> norm_num
        change rank x u (1 / 2 : ℝ) 0 < 2 ↔ (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 2
        unfold rank
        rw [hflt]
        simp
      · have hflt : (Finset.univ.filter fun j : Fin 3 =>
            u j - 1 / 2 * x j < u 1 - 1 / 2 * x 1 ∨
            (u j - 1 / 2 * x j = u 1 - 1 / 2 * x 1 ∧ j < 1)) = {0, 2} := by
          ext j; fin_cases j <;> simp [hx0, hx1, hx2, hu0, hu1, hu2] <;> norm_num
        change rank x u (1 / 2 : ℝ) 1 < 2 ↔ (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2
        unfold rank
        rw [hflt]
        simp
      · have hflt : (Finset.univ.filter fun j : Fin 3 =>
            u j - 1 / 2 * x j < u 2 - 1 / 2 * x 2 ∨
            (u j - 1 / 2 * x j = u 2 - 1 / 2 * x 2 ∧ j < 2)) = ∅ := by
          ext j; fin_cases j <;> simp [hx0, hx1, hx2, hu0, hu1, hu2] <;> norm_num
        change rank x u (1 / 2 : ℝ) 2 < 2 ↔ (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 2
        unfold rank
        rw [hflt]
        simp
    have hmem : (0 : ℝ) ∈ {v | ∃ S ∈ candidates x u, ∃ s a b : ℝ, v = loss x u S s a b} := by
      refine ⟨S, hS_cand, 0, 0, 1, ?_⟩
      rw [hS_eq]
      simp [loss, Fin.sum_univ_three, hx0, hx1, hx2, hu0, hu1, hu2]
    exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)
  have hgain_u : gain x u = 1 := by
    unfold gain
    have hne : nullRSS x u ≠ 0 := by linarith
    simp [hne, halt0]
  rw [hgain0, hgain_u]
  norm_num
