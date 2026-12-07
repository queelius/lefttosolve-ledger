import OMAStatements.S_mo_402576

-- Sharpness control for mo-402576:
-- Demonstrates why the straight-line restriction in OMA.S_mo_402576.main is sharp:
-- the linear function affine 1 0 0 (x, y) = x has at most 1 sign change on any straight line,
-- yet along the smooth injective curve path u = (sin u, u) it alternates arbitrarily many times.

open OMA.S_mo_402576 Real

theorem control_affine_line_at_most_one_sign_change (b : ℝ × ℝ) (θ : ℝ) :
    ¬ alternates (fun u => affine 1 0 0 (point b θ u 0)) 2 := by
  rintro ⟨u, hu, hsign⟩
  have h01 := hsign 0
  have h12 := hsign 1
  simp only [affine, point, Prod.fst_add, one_mul, zero_mul, add_zero, sub_zero] at h01 h12
  have h0 : (0 : Fin 2).castSucc = 0 := rfl
  have h1a : (0 : Fin 2).succ = 1 := rfl
  have h1b : (1 : Fin 2).castSucc = 1 := rfl
  have h2 : (1 : Fin 2).succ = 2 := rfl
  rw [h0, h1a] at h01
  rw [h1b, h2] at h12
  have hu01 : u 0 < u 1 := hu (by decide)
  have hu12 : u 1 < u 2 := hu (by decide)
  rcases le_or_gt (Real.cos θ) 0 with hc | hc
  · have hle1 : b.1 + u 1 * Real.cos θ ≤ b.1 + u 0 * Real.cos θ := by nlinarith
    have hle2 : b.1 + u 2 * Real.cos θ ≤ b.1 + u 1 * Real.cos θ := by nlinarith
    rcases le_or_gt (b.1 + u 1 * Real.cos θ) 0 with h1 | h1 <;> nlinarith
  · have hge1 : b.1 + u 0 * Real.cos θ ≤ b.1 + u 1 * Real.cos θ := by nlinarith
    have hge2 : b.1 + u 1 * Real.cos θ ≤ b.1 + u 2 * Real.cos θ := by nlinarith
    rcases le_or_gt (b.1 + u 1 * Real.cos θ) 0 with h1 | h1 <;> nlinarith

theorem control_affine_path_alternates_arbitrarily (n : ℕ) :
    alternates (fun u => affine 1 0 0 (path u)) n := by
  refine ⟨fun i => Real.pi / 2 + (i.1 : ℝ) * Real.pi, ?_, ?_⟩
  · intro i j hij
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    nlinarith [Real.pi_pos]
  · intro i
    simp only [affine, path, one_mul, zero_mul, add_zero]
    have hsin : ∀ m : ℕ, Real.sin (Real.pi / 2 + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
        ring
    simp only [Fin.val_castSucc, Fin.val_succ, hsin, pow_succ]
    have hsq : ((-1 : ℝ) ^ i.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith
