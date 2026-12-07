import OMAStatements.S_mo_334008

-- Sharpness control for mo-334008:
-- If f(z, w) = z * conj w (complex-differentiable in z for every fixed w, but NOT jointly
-- complex-differentiable in w), then taylorCoeff 1 ![1] f = Complex.conj, which fails to be
-- DifferentiableOn C on Metric.ball 0 1 (not even DifferentiableAt C at 0).

open OMA.S_mo_334008

private def fConj : (Fin 1 → ℂ) × ℂ → ℂ := fun p => p.1 0 * starRingEnd ℂ p.2

theorem conj_control_fixed_z_diff (w : ℂ) :
    Differentiable ℂ (fun z : ℂ => fConj (Fin.cons z Fin.elim0, w)) := by
  have heq : (fun z : ℂ => fConj (Fin.cons z Fin.elim0, w)) = fun z => z * starRingEnd ℂ w := by
    ext z; simp [fConj]
  rw [heq]
  exact differentiable_id.mul (differentiable_const _)

theorem conj_control_not_holomorphic :
    ¬ DifferentiableOn ℂ (taylorCoeff 1 (fun _ => 1) fConj) (Metric.ball (0 : ℂ) 1) := by
  intro hdiff
  have h0 : DifferentiableAt ℂ (taylorCoeff 1 (fun _ => 1) fConj) 0 :=
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have heq : taylorCoeff 1 (fun _ => 1) fConj = fun w : ℂ => starRingEnd ℂ w := by
    ext w
    simp only [taylorCoeff, fConj, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_one, Fin.cons_zero]
    have hlin : HasDerivAt (fun z : ℂ => z * starRingEnd ℂ w) (1 * starRingEnd ℂ w) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul_const (starRingEnd ℂ w)
    simp [hlin.deriv]
  rw [heq] at h0
  have h1 : HasFDerivAt (fun w : ℂ => starRingEnd ℂ w) Complex.conjCLE.toContinuousLinearMap (0 : ℂ) :=
    Complex.conjCLE.hasFDerivAt
  have h2 := (h0.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have huniq := h1.unique h2
  have h_one := congrArg (fun L => L (1 : ℂ)) huniq
  have h_I := congrArg (fun L => L Complex.I) huniq
  simp at h_one h_I
  have hmul : (1 : ℂ) * Complex.I = -Complex.I := by
    calc (1 : ℂ) * Complex.I = deriv (fun w : ℂ => starRingEnd ℂ w) 0 * Complex.I := by
          rw [← h_one]
      _ = -Complex.I := by rw [mul_comm, ← h_I]
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination hmul
  have h2ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact h2ne this
