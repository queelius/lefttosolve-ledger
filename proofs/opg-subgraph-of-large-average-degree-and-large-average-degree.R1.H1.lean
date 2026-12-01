import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1

theorem OMA.solution :
    OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  intro h g k hg hk
  obtain ⟨d, hd⟩ := h g k hg hk
  refine ⟨max d 1, ?_⟩
  intro V _ G havg
  by_cases hV : Fintype.card V = 0
  · rw [hV] at havg
    simp only [Nat.cast_zero, div_zero] at havg
    have h1 : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
    linarith
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hdle : (d : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left d 1
    have havg' : (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) := hdle.trans havg
    have hmul : (d : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) :=
      (le_div_iff₀ hVpos).mp havg'
    have hnat : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by exact_mod_cast hmul
    obtain ⟨H, hne, hkH, hgirth⟩ := hd V G hnat
    refine ⟨H, hne, ?_, hgirth⟩
    have hHpos_nat : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite H.verts)).mpr hne
    have hHpos : (0 : ℝ) < (H.verts.ncard : ℝ) := Nat.cast_pos.mpr hHpos_nat
    have hkH' : (k : ℝ) * (H.verts.ncard : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hkH
    exact (le_div_iff₀ hHpos).mpr hkH'
