import OMAStatements.S_mo_66904

-- Negative/sharpness control for mo-66904:
-- On a Hilbert space E (here E = ℝ), alpha(T) = sqrt(sum_i |T(e_i)|^2) is the Hilbert-Schmidt
-- norm, so the triangle inequality alpha(T1 + T2) <= alpha(T1) + alpha(T2) DOES hold.
-- Thus the failure of the triangle inequality in mo-66904 requires a non-Hilbertian Banach space.

open OMA.S_mo_66904
open scoped BigOperators

theorem hilbert_triangle_inequality (d : ℕ) (T₁ T₂ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (h1 : infL2Sq T₁ = ∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2)
    (h2 : infL2Sq T₂ = ∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2)
    (h12 : infL2Sq (T₁ + T₂) = ∑ i : Fin d, ‖(T₁ + T₂) (Pi.single i 1)‖ ^ 2) :
    alpha (T₁ + T₂) ≤ alpha T₁ + alpha T₂ := by
  unfold alpha
  rw [h1, h2, h12]
  have ha : 0 ≤ ∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab : 0 ≤ ∑ i : Fin d, ‖(T₁ + T₂) (Pi.single i 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) +
      Real.sqrt (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs : (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖) ^ 2 ≤
      (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) * (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hcs_sqrt : ∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖ ≤
      Real.sqrt (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) *
      Real.sqrt (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2) := by
    rw [← Real.sqrt_mul ha]
    have hnn : 0 ≤ ∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖
          = Real.sqrt ((∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖) ^ 2) :=
            (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) * (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2)) :=
            Real.sqrt_le_sqrt hcs
  have hsum_le : ∑ i : Fin d, ‖(T₁ + T₂) (Pi.single i 1)‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) +
       Real.sqrt (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2)) ^ 2 := by
    have hpt : ∑ i : Fin d, ‖(T₁ + T₂) (Pi.single i 1)‖ ^ 2 ≤
        ∑ i : Fin d, (‖T₁ (Pi.single i 1)‖ ^ 2 +
          2 * (‖T₁ (Pi.single i 1)‖ * ‖T₂ (Pi.single i 1)‖) + ‖T₂ (Pi.single i 1)‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have htri : ‖(T₁ + T₂) (Pi.single i 1)‖ ≤ ‖T₁ (Pi.single i 1)‖ + ‖T₂ (Pi.single i 1)‖ :=
        norm_add_le _ _
      nlinarith [norm_nonneg ((T₁ + T₂) (Pi.single i 1)), norm_nonneg (T₁ (Pi.single i 1)),
        norm_nonneg (T₂ (Pi.single i 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, hcs_sqrt]
  calc
    Real.sqrt (∑ i : Fin d, ‖(T₁ + T₂) (Pi.single i 1)‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) +
            Real.sqrt (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (∑ i : Fin d, ‖T₁ (Pi.single i 1)‖ ^ 2) +
          Real.sqrt (∑ i : Fin d, ‖T₂ (Pi.single i 1)‖ ^ 2) := Real.sqrt_sq hrhs
