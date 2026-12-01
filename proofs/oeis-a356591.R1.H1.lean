import OMAReductions.R_oeis_a356591_R1

open OMA.S_oeis_a356591

theorem OMA.solution : OMA.R_oeis_a356591_R1.H1 := by
  intro h
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφ_pos
  have hpos : ∀ᶠ N : ℕ in Filter.atTop,
      (0 : ℝ) < ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard :=
    h.eventually (Ioi_mem_nhds hinv_pos)
  have heq : (fun N : ℕ => 1 - ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
      =ᶠ[Filter.atTop]
      (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard) := by
    refine hpos.mono fun N hN => ?_
    have htot_ne : ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hN
      exact lt_irrefl _ hN
    let A : Set ℕ := {k | k ∈ S ∧ k ≤ N ∧ Odd k}
    let B : Set ℕ := {k | k ∈ S ∧ k ≤ N ∧ Even k}
    have hAfin : A.Finite := (Set.finite_Iic N).subset fun k hk => hk.2.1
    have hBfin : B.Finite := (Set.finite_Iic N).subset fun k hk => hk.2.1
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun k hkA hkB =>
      (Nat.not_even_iff_odd.mpr hkA.2.2) hkB.2.2
    have hunion : A ∪ B = {k | k ∈ S ∧ k ≤ N} := by
      ext k
      simp only [Set.mem_union, Set.mem_setOf_eq, A, B]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.even_or_odd k with he | ho
        · exact Or.inr ⟨h1, h2, he⟩
        · exact Or.inl ⟨h1, h2, ho⟩
    have hcard : A.ncard + B.ncard = {k | k ∈ S ∧ k ≤ N}.ncard := by
      rw [← hunion, Set.ncard_union_eq hdisj hAfin hBfin]
    have hcardR : (A.ncard : ℝ) + (B.ncard : ℝ) = ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) := by
      exact_mod_cast hcard
    change 1 - (A.ncard : ℝ) / ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) =
      (B.ncard : ℝ) / ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ)
    field_simp [htot_ne]
    linarith
  have hsub : Filter.Tendsto
      (fun N : ℕ => 1 - ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
      Filter.atTop (nhds (1 - Real.goldenRatio⁻¹)) :=
    tendsto_const_nhds.sub h
  have hlim : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hne : Real.goldenRatio ≠ 0 := hφ_pos.ne'
    apply mul_right_cancel₀ (pow_ne_zero 2 hne)
    calc
      (1 - Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2
          = Real.goldenRatio ^ 2 - Real.goldenRatio⁻¹ * Real.goldenRatio * Real.goldenRatio := by ring
      _ = Real.goldenRatio ^ 2 - 1 * Real.goldenRatio := by rw [inv_mul_cancel₀ hne]
      _ = 1 := by linarith
      _ = (Real.goldenRatio⁻¹ * Real.goldenRatio) ^ 2 := by rw [inv_mul_cancel₀ hne]; norm_num
      _ = Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ 2 := by ring
  rw [hlim] at hsub
  exact hsub.congr' heq
