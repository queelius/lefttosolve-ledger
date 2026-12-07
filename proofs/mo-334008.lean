import OMAStatements.S_mo_334008

-- Problem: Clarification of Shabat's proof of Hartogs' lemma
-- Upstream: formal-conjectures statements/mo-334008.lean:0 (declaration OMA.S_mo_334008.main)
-- Credit: @queelius (Alexander Richard Towell)

namespace OMA_mo_334008

open OMA.S_mo_334008 MeasureTheory Filter Topology Real Complex
open scoped BigOperators

private lemma isOpen_polydisc (m : ℕ) (r R : ℝ) : IsOpen (polydisc m r R) := by
  have h1 : IsOpen {p : (Fin m → ℂ) × ℂ | ∀ j : Fin m, ‖p.1 j‖ < r} := by
    have heq : {p : (Fin m → ℂ) × ℂ | ∀ j : Fin m, ‖p.1 j‖ < r} =
        ⋂ j : Fin m, {p : (Fin m → ℂ) × ℂ | ‖p.1 j‖ < r} := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp continuous_fst).norm continuous_const
  have h2 : IsOpen {p : (Fin m → ℂ) × ℂ | ‖p.2‖ < R} :=
    isOpen_lt continuous_snd.norm continuous_const
  exact h1.inter h2

private lemma cons_mem_polydisc {m : ℕ} {r R : ℝ} {z₀ : ℂ} {p : (Fin m → ℂ) × ℂ}
    (hz : ‖z₀‖ < r) (hp : p ∈ polydisc m r R) :
    (Fin.cons z₀ p.1, p.2) ∈ polydisc (m + 1) r R := by
  refine ⟨fun j => ?_, hp.2⟩
  refine Fin.cases ?_ ?_ j
  · simpa using hz
  · intro i; simpa using hp.1 i

private lemma differentiable_cons_left {m : ℕ} (p : (Fin m → ℂ) × ℂ) :
    Differentiable ℂ (fun z₀ : ℂ => ((Fin.cons z₀ p.1 : Fin (m + 1) → ℂ), p.2)) := by
  refine Differentiable.prodMk ?_ (differentiable_const p.2)
  refine differentiable_pi.mpr fun j => ?_
  cases j using Fin.cases with
  | zero => simpa using differentiable_id
  | succ i => simpa using differentiable_const (p.1 i)

private lemma differentiable_cons_right {m : ℕ} (z₀ : ℂ) :
    Differentiable ℂ (fun p : (Fin m → ℂ) × ℂ => ((Fin.cons z₀ p.1 : Fin (m + 1) → ℂ), p.2)) := by
  refine Differentiable.prodMk ?_ differentiable_snd
  refine differentiable_pi.mpr fun j => ?_
  cases j using Fin.cases with
  | zero => simp [differentiable_const]
  | succ i =>
    simp only [Fin.cons_succ]
    exact (differentiable_apply (𝕜 := ℂ) i).comp
      (differentiable_fst : Differentiable ℂ (Prod.fst : (Fin m → ℂ) × ℂ → Fin m → ℂ))

private lemma taylor_step {m : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {f : (Fin (m + 1) → ℂ) × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc (m + 1) r R)) (d : ℕ) :
    DifferentiableOn ℂ
      (fun p : (Fin m → ℂ) × ℂ =>
        ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z₀ => f (Fin.cons z₀ p.1, p.2)) 0))
      (polydisc m r R) := by
  intro p₀ hp₀
  apply DifferentiableAt.differentiableWithinAt
  -- Choose radius rho = r/2 and slack delta > 0 around p0 inside polydisc m r R
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr
  have hρ_lt : ρ < r := half_lt_self hr
  -- Find delta > 0 such that closedBall p0 (2*delta) ⊆ polydisc m r R and 2*delta < r - rho
  have hnhds : polydisc m r R ∈ 𝓝 p₀ := (isOpen_polydisc m r R).mem_nhds hp₀
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (ε / 4) ((r - ρ) / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have h2δ_lt_ε : 2 * δ < ε := by
    have : δ ≤ ε / 4 := min_le_left _ _
    linarith
  have hρδ_lt : ρ + 2 * δ < r := by
    have : δ ≤ (r - ρ) / 4 := min_le_right _ _
    linarith
  have hball_sub : Metric.closedBall p₀ (2 * δ) ⊆ polydisc m r R :=
    (Metric.closedBall_subset_ball h2δ_lt_ε).trans hε_sub
  -- Compact box K_big inside polydisc (m+1) r R containing all circle points + 2*delta perturbations
  let K_big : Set ((Fin (m + 1) → ℂ) × ℂ) :=
    (fun q : ℂ × ((Fin m → ℂ) × ℂ) => (Fin.cons q.1 q.2.1, q.2.2)) ''
      (Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall p₀ (2 * δ))
  have hK_compact : IsCompact K_big := by
    refine ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall p₀ (2 * δ))).image ?_
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    refine continuous_pi fun j => ?_
    cases j using Fin.cases with
    | zero => simpa using (continuous_fst : Continuous (Prod.fst : ℂ × ((Fin m → ℂ) × ℂ) → ℂ))
    | succ i =>
      have hc : Continuous (fun q : ℂ × ((Fin m → ℂ) × ℂ) => q.2.1 i) :=
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      simpa using hc
  have hK_sub : K_big ⊆ polydisc (m + 1) r R := by
    rintro _ ⟨⟨z, p⟩, ⟨hz, hp⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact cons_mem_polydisc (lt_of_le_of_lt hz hρ_lt) (hball_sub hp)
  -- Uniform bound M on ‖f‖ over K_big
  have hK_nonempty : K_big.Nonempty :=
    ⟨(Fin.cons 0 p₀.1, p₀.2), ⟨0, p₀⟩,
      ⟨Metric.mem_closedBall_self hρ_pos.le, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
  obtain ⟨q_max, _, hq_max⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty (hf.continuousOn.mono hK_sub).norm
  let M : ℝ := max (‖f q_max‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le_M : ∀ q ∈ K_big, ‖f q‖ ≤ M := fun q hq =>
    (hq_max hq).trans (le_max_left _ _)
  -- Rewrite the Taylor coefficient on Metric.ball p0 δ as a parametric integral over (0, 2*pi]
  let w_ker : ℝ → ℂ := fun θ =>
    (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 ρ) θ * (1 / (circleMap 0 ρ θ) ^ (d + 1)))
  let F : ((Fin m → ℂ) × ℂ) → ℝ → ℂ := fun p θ =>
    w_ker θ * f (Fin.cons (circleMap 0 ρ θ) p.1, p.2)
  have hF_eq : ∀ p ∈ Metric.ball p₀ δ,
      ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z₀ => f (Fin.cons z₀ p.1, p.2)) 0) =
      ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F p θ := by
    intro p hp
    have hp_poly : p ∈ polydisc m r R :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : δ ≤ 2 * δ) hp))
    have hdiff_z : DiffContOnCl ℂ (fun z₀ => f (Fin.cons z₀ p.1, p.2)) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hρ_pos.ne']
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hmem : (Fin.cons z p.1, p.2) ∈ polydisc (m + 1) r R :=
        cons_mem_polydisc (lt_of_le_of_lt hz hρ_lt) hp_poly
      exact ((hf.differentiableAt ((isOpen_polydisc (m + 1) r R).mem_nhds hmem)).comp z
        (differentiable_cons_left p z)).differentiableWithinAt
    have hcif := hdiff_z.circleIntegral_one_div_sub_center_pow_smul hρ_pos d
    simp only [sub_zero, smul_eq_mul] at hcif
    have hcoeff : ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z₀ => f (Fin.cons z₀ p.1, p.2)) 0) =
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ), (1 / z ^ (d + 1)) * f (Fin.cons z p.1, p.2) := by
      rw [hcif]
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2pi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]
    rw [hcoeff, circleIntegral, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      ← integral_const_mul]
    congr 1
    ext θ
    simp only [F, w_ker, smul_eq_mul]
    ring
  -- Define the candidate partial Frechet derivative F' p θ
  let F' : ((Fin m → ℂ) × ℂ) → ℝ → (((Fin m → ℂ) × ℂ) →L[ℂ] ℂ) := fun p θ =>
    w_ker θ • fderiv ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p
  have hF_hasFDeriv : ∀ θ : ℝ, ∀ p ∈ Metric.ball p₀ δ, HasFDerivAt (F · θ) (F' p θ) p := by
    intro θ p hp
    have hp_poly : p ∈ polydisc m r R :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : δ ≤ 2 * δ) hp))
    have hmem : (Fin.cons (circleMap 0 ρ θ) p.1, p.2) ∈ polydisc (m + 1) r R := by
      refine cons_mem_polydisc ?_ hp_poly
      simpa [norm_circleMap_zero, abs_of_pos hρ_pos] using hρ_lt
    have hdiff_p : DifferentiableAt ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p :=
      (hf.differentiableAt ((isOpen_polydisc (m + 1) r R).mem_nhds hmem)).comp p
        (differentiable_cons_right (circleMap 0 ρ θ) p)
    exact hdiff_p.hasFDerivAt.const_mul (w_ker θ)
  -- Uniform bound on ‖w_ker θ‖
  have hw_ker_bound : ∀ θ : ℝ, ‖w_ker θ‖ ≤ ρ⁻¹ ^ d := by
    intro θ
    have hcm_norm : ‖circleMap 0 ρ θ‖ = ρ := by
      simp [norm_circleMap_zero, abs_of_pos hρ_pos]
    have hderiv_norm : ‖deriv (circleMap 0 ρ) θ‖ = ρ := by
      rw [deriv_circleMap]
      simp [abs_of_pos hρ_pos]
    have h2pi_norm : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    simp only [w_ker, norm_mul, norm_inv, norm_div, norm_one, norm_pow, hcm_norm, hderiv_norm, h2pi_norm]
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have h1 : (2 * π)⁻¹ * (ρ * (1 / ρ ^ (d + 1))) ≤ 1 * (ρ * (1 / ρ ^ (d + 1))) := by
      apply mul_le_mul_of_nonneg_right
      · exact inv_le_one_of_one_le₀ h2pi_ge1
      · positivity
    refine h1.trans_eq ?_
    rw [one_mul, pow_succ, one_div, mul_inv, ← mul_assoc, mul_comm ρ, mul_assoc, mul_inv_cancel₀ hρ_pos.ne',
      mul_one, inv_pow]
  -- Uniform bound on ‖fderiv‖ along any unit direction v via 1D Cauchy estimate on circle of radius δ
  have hdir_bound : ∀ θ : ℝ, ∀ p ∈ Metric.ball p₀ δ, ∀ v : (Fin m → ℂ) × ℂ, ‖v‖ ≤ 1 →
      ‖fderiv ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p v‖ ≤ M / δ := by
    intro θ p hp v hv
    let g : ℂ → ℂ := fun ζ => f (Fin.cons (circleMap 0 ρ θ) (p + ζ • v).1, (p + ζ • v).2)
    have hsub_K : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ,
        (Fin.cons (circleMap 0 ρ θ) (p + ζ • v).1, (p + ζ • v).2) ∈ K_big := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      refine ⟨(circleMap 0 ρ θ, (p + ζ • v)), ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ_pos]
      · rw [Metric.mem_closedBall]
        have hp_dist : dist p p₀ < δ := Metric.mem_ball.mp hp
        have hstep : dist (p + ζ • v) p ≤ δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
          exact (mul_le_mul_of_nonneg_left hv (norm_nonneg ζ)).trans (by simpa using hζ)
        exact (dist_triangle (p + ζ • v) p p₀).trans (by linarith)
    have hg_diff : DiffContOnCl ℂ g (Metric.ball 0 δ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hδ_pos.ne']
      intro ζ hζ
      have hmem : (Fin.cons (circleMap 0 ρ θ) (p + ζ • v).1, (p + ζ • v).2) ∈ polydisc (m + 1) r R :=
        hK_sub (hsub_K ζ hζ)
      have hline : DifferentiableAt ℂ (fun t : ℂ => p + t • v) ζ :=
        (differentiableAt_const p).add (differentiableAt_id.smul_const v)
      have hmid : DifferentiableAt ℂ
          (fun t : ℂ => ((Fin.cons (circleMap 0 ρ θ) (p + t • v).1 : Fin (m + 1) → ℂ), (p + t • v).2)) ζ :=
        (differentiable_cons_right (circleMap 0 ρ θ) (p + ζ • v)).comp ζ hline
      have hcomp : DifferentiableAt ℂ g ζ :=
        (hf.differentiableAt ((isOpen_polydisc (m + 1) r R).mem_nhds hmem)).comp ζ hmid
      exact hcomp.differentiableWithinAt
    have hcif1 : ∮ ζ in C(0, δ), (1 / (ζ - 0) ^ 2) • g ζ = (2 * π * I : ℂ) • deriv g 0 := by
      simpa using hg_diff.circleIntegral_one_div_sub_center_pow_smul hδ_pos 1
    have hnorm_int : ‖∮ ζ in C(0, δ), (1 / (ζ - 0) ^ 2) • g ζ‖ ≤ 2 * π * δ * (M / δ ^ 2) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hδ_pos.le fun ζ hζ => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      have hζ_cl : ζ ∈ Metric.closedBall (0 : ℂ) δ := by
        rw [Metric.mem_closedBall, dist_zero_right, hζ]
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hζ]
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf_le_M _ (hsub_K ζ hζ_cl)) (sq_nonneg δ)
    have hderiv_le : ‖deriv g 0‖ ≤ M / δ := by
      rw [hcif1, smul_eq_mul, norm_mul] at hnorm_int
      have h2pi_norm : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
      rw [h2pi_norm] at hnorm_int
      have h2pi_pos : 0 < 2 * π := by positivity
      have hrhs : 2 * π * δ * (M / δ ^ 2) = 2 * π * (M / δ) := by
        field_simp [hδ_pos.ne']
      rw [hrhs] at hnorm_int
      exact (mul_le_mul_iff_right₀ h2pi_pos).mp hnorm_int
    have hmem0 : (Fin.cons (circleMap 0 ρ θ) p.1, p.2) ∈ polydisc (m + 1) r R := by
      have := hsub_K 0 (Metric.mem_closedBall_self hδ_pos.le)
      simpa using hK_sub this
    have hfp : DifferentiableAt ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p :=
      (hf.differentiableAt ((isOpen_polydisc (m + 1) r R).mem_nhds hmem0)).comp p
        (differentiable_cons_right (circleMap 0 ρ θ) p)
    have hline0 : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add p
    have hg0 : HasDerivAt g (fderiv ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p v) 0 := by
      have hfp0 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2))
          (fderiv ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p) (p + (0 : ℂ) • v) := by
        simpa using hfp.hasFDerivAt
      exact hfp0.comp_hasDerivAt 0 hline0
    rwa [hg0.deriv] at hderiv_le
  -- Combine coordinate bounds into operator norm bound for F' p θ
  let B : ℝ := ρ⁻¹ ^ d * ((m + 1 : ℝ) * (M / δ))
  have hF'_bound : ∀ θ : ℝ, ∀ p ∈ Metric.ball p₀ δ, ‖F' p θ‖ ≤ B := by
    intro θ p hp
    dsimp only [F', B]
    rw [norm_smul]
    refine mul_le_mul (hw_ker_bound θ) ?_ (norm_nonneg _) (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    let L := fderiv ℂ (fun q : (Fin m → ℂ) × ℂ => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p
    have hdecomp : h = (∑ j : Fin m, h.1 j • (Pi.single j (1 : ℂ), (0 : ℂ))) + h.2 • ((0 : Fin m → ℂ), (1 : ℂ)) := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum]
    have htri : ‖(∑ j : Fin m, L (h.1 j • (Pi.single j 1, (0 : ℂ)))) + L (h.2 • (0, 1))‖ ≤
        (∑ j : Fin m, ‖h.1 j‖ * ‖L (Pi.single j 1, (0 : ℂ))‖) + ‖h.2‖ * ‖L (0, 1)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [map_smul, norm_smul]
      · rw [map_smul, norm_smul]
    refine htri.trans ?_
    have hnorm_single : ∀ j : Fin m, ‖((Pi.single j (1 : ℂ) : Fin m → ℂ), (0 : ℂ))‖ ≤ 1 := by
      intro j
      rw [Prod.norm_def]
      refine max_le ?_ (by simp)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    have hnorm_snd : ‖((0 : Fin m → ℂ), (1 : ℂ))‖ ≤ 1 := by
      rw [Prod.norm_def]; simp
    have hsum_le : ∑ j : Fin m, ‖h.1 j‖ * ‖L (Pi.single j 1, (0 : ℂ))‖ ≤ (m : ℝ) * (M / δ) * ‖h‖ := by
      calc
        ∑ j : Fin m, ‖h.1 j‖ * ‖L (Pi.single j 1, (0 : ℂ))‖
            ≤ ∑ _j : Fin m, ‖h‖ * (M / δ) := by
                refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hdir_bound θ p hp _ (hnorm_single j))
                  (norm_nonneg _) (norm_nonneg h)
                exact (norm_le_pi_norm h.1 j).trans (le_max_left _ _)
        _ = (m : ℝ) * (M / δ) * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsnd_le : ‖h.2‖ * ‖L (0, 1)‖ ≤ (M / δ) * ‖h‖ := by
      have hh2 : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
      have hL2 := hdir_bound θ p hp _ hnorm_snd
      calc
        ‖h.2‖ * ‖L (0, 1)‖ ≤ ‖h‖ * (M / δ) := mul_le_mul hh2 hL2 (norm_nonneg _) (norm_nonneg h)
        _ = (M / δ) * ‖h‖ := mul_comm _ _
    linarith
  -- Continuity of w_ker and F p
  have hw_ker_cont : Continuous w_ker := by
    have hcm_cont : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
    have hcm_ne : ∀ θ, circleMap 0 ρ θ ≠ 0 := fun θ => by
      intro h0
      have := norm_circleMap_zero ρ θ
      rw [h0, norm_zero, abs_of_pos hρ_pos] at this
      linarith
    have hd_cont : Continuous (deriv (circleMap 0 ρ)) := by
      have heq : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I := by
        ext θ; exact deriv_circleMap 0 ρ θ
      rw [heq]
      exact hcm_cont.mul continuous_const
    exact continuous_const.mul (hd_cont.mul (continuous_const.div (hcm_cont.pow _) fun θ => pow_ne_zero _ (hcm_ne θ)))
  have hF_cont : ∀ p ∈ Metric.ball p₀ δ, Continuous (F p) := by
    intro p hp
    have hp_poly : p ∈ polydisc m r R :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : δ ≤ 2 * δ) hp))
    refine hw_ker_cont.mul ?_
    have hmap : Continuous (fun θ : ℝ => ((Fin.cons (circleMap 0 ρ θ) p.1 : Fin (m + 1) → ℂ), p.2)) :=
      (differentiable_cons_left p).continuous.comp (continuous_circleMap 0 ρ)
    refine hf.continuousOn.comp_continuous hmap fun θ => ?_
    refine cons_mem_polydisc ?_ hp_poly
    simpa [norm_circleMap_zero, abs_of_pos hρ_pos] using hρ_lt
  -- AEStronglyMeasurable of F' p0 on μ = volume.restrict (Set.Ioc 0 (2*pi))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hF'_meas : AEStronglyMeasurable (F' p₀) μ := by
    have hcoord_meas : ∀ v : (Fin m → ℂ) × ℂ, ‖v‖ ≤ 1 →
        AEStronglyMeasurable (fun θ : ℝ => F' p₀ θ v) μ := by
      intro v hv
      -- Pointwise limit of continuous difference quotients for large n
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      let seq : ℕ → ℝ → ℂ := fun n θ =>
        ((n + N + 1 : ℂ)) * (F (p₀ + ((n + N + 1 : ℂ)⁻¹) • v) θ - F p₀ θ)
      have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) μ := by
        intro n
        have hstep_in : p₀ + ((n + N + 1 : ℂ)⁻¹) • v ∈ Metric.ball p₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv]
          have hpos : (0 : ℝ) < (n : ℝ) + N + 1 := by positivity
          have hnorm_n : ‖((n : ℂ) + (N : ℂ) + 1)‖ = (n : ℝ) + N + 1 := by
            have heq : ((n : ℂ) + (N : ℂ) + 1) = (((n : ℝ) + N + 1 : ℝ) : ℂ) := by push_cast; ring
            rw [heq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
          rw [hnorm_n]
          calc
            ((n : ℝ) + N + 1)⁻¹ * ‖v‖ ≤ ((n : ℝ) + N + 1)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hv (by positivity)
            _ = ((n : ℝ) + N + 1)⁻¹ := mul_one _
            _ < δ := by
              rw [inv_lt_comm₀ hpos hδ_pos]
              rw [one_div] at hN
              linarith
        exact (continuous_const.mul ((hF_cont _ hstep_in).sub
          (hF_cont p₀ (Metric.mem_ball_self hδ_pos)))).aestronglyMeasurable
      have htend : ∀ θ : ℝ, Tendsto (fun n => seq n θ) atTop (𝓝 (F' p₀ θ v)) := by
        intro θ
        have hfd : HasFDerivAt (F · θ) (F' p₀ θ) (p₀ + (0 : ℂ) • v) := by
          simpa using hF_hasFDeriv θ p₀ (Metric.mem_ball_self hδ_pos)
        have hline : HasDerivAt (fun t : ℂ => p₀ + t • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add p₀
        have hd0 : HasDerivAt (fun t : ℂ => F (p₀ + t • v) θ) (F' p₀ θ v) 0 := by
          exact hfd.comp_hasDerivAt 0 hline
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + N + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          have hadd : Tendsto (fun n : ℕ => (n : ℝ) + ((N : ℝ) + 1)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (N : ℝ) + 1))
          have hc := tendsto_inv_atTop_zero.comp hadd
          refine hc.congr fun n => ?_
          simp only [Function.comp_apply, add_assoc]
        have hcomp := (hd0.tendsto_slope_zero).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Complex.continuous_ofReal.tendsto 0).comp hinv)
            (Eventually.of_forall fun n => by
              simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
              have hpos : (0 : ℝ) < (n : ℝ) + (N : ℝ) + 1 := by positivity
              exact inv_ne_zero hpos.ne'))
        refine hcomp.congr fun n => ?_
        simp only [seq, slope_def_field, smul_eq_mul, zero_add, sub_zero, zero_smul, add_zero,
          Function.comp_apply]
        have heq : ((((n : ℝ) + (N : ℝ) + 1)⁻¹ : ℝ) : ℂ) = ((n : ℂ) + (N : ℂ) + 1)⁻¹ := by
          push_cast; rfl
        rw [heq, inv_inv]
      exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall htend)
    -- Reconstruct F' p0 θ from its coordinates
    let e_fst : Fin m → (((Fin m → ℂ) × ℂ) →L[ℂ] ℂ) :=
      fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ)
    let e_snd : ((Fin m → ℂ) × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ
    have hF'_eq : F' p₀ = fun θ =>
        (∑ j : Fin m, (F' p₀ θ (Pi.single j 1, (0 : ℂ))) • e_fst j) +
        (F' p₀ θ ((0 : Fin m → ℂ), 1)) • e_snd := by
      funext θ
      apply ContinuousLinearMap.ext
      intro h
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, e_fst, e_snd, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
      have hdecomp : h = (∑ j : Fin m, h.1 j • (Pi.single j (1 : ℂ), (0 : ℂ))) + h.2 • ((0 : Fin m → ℂ), (1 : ℂ)) := by
        refine Prod.ext ?_ ?_
        · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · rw [map_smul, smul_eq_mul, mul_comm]
    rw [hF'_eq]
    have hnorm_single : ∀ j : Fin m, ‖((Pi.single j (1 : ℂ) : Fin m → ℂ), (0 : ℂ))‖ ≤ 1 := by
      intro j
      rw [Prod.norm_def]
      refine max_le ?_ (by simp)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    have hnorm_snd : ‖((0 : Fin m → ℂ), (1 : ℂ))‖ ≤ 1 := by
      rw [Prod.norm_def]; simp
    refine AEStronglyMeasurable.add ?_ ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (hcoord_meas _ (hnorm_single j)).smul_const (e_fst j)
    · exact (hcoord_meas _ hnorm_snd).smul_const e_snd
  -- Apply hasFDerivAt_integral_of_dominated_of_fderiv_le on μ
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF_int : Integrable (F p₀) μ := by
    have hcont := hF_cont p₀ (Metric.mem_ball_self hδ_pos)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hbound_int : Integrable (fun _ : ℝ => B) μ := integrable_const B
  have hderiv_int :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      (Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
        fun p hp => (hF_cont p hp).aestronglyMeasurable)
      hF_int
      hF'_meas
      (Eventually.of_forall fun θ p hp => hF'_bound θ p hp)
      hbound_int
      (Eventually.of_forall fun θ p hp => hF_hasFDeriv θ p hp)
  have hev_eq : (fun p : (Fin m → ℂ) × ℂ =>
      ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z₀ => f (Fin.cons z₀ p.1, p.2)) 0)) =ᶠ[𝓝 p₀]
      (fun p => ∫ θ, F p θ ∂μ) :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) hF_eq
  exact (hderiv_int.congr_of_eventuallyEq hev_eq).differentiableAt

private lemma taylorCoeff_differentiableOn :
    ∀ (m : ℕ) (r R : ℝ), 0 < r → 0 < R →
      ∀ f : (Fin m → ℂ) × ℂ → ℂ,
        DifferentiableOn ℂ f (polydisc m r R) →
        ∀ k : Fin m → ℕ,
          DifferentiableOn ℂ (taylorCoeff m k f) (Metric.ball (0 : ℂ) R)
  | 0, r, R, hr, hR, f, hf, k => by
      intro w hw
      have hmem : (Fin.elim0, w) ∈ polydisc 0 r R := by
        refine ⟨fun j => Fin.elim0 j, ?_⟩
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hpair : DifferentiableAt ℂ (fun z : ℂ => ((Fin.elim0 : Fin 0 → ℂ), z)) w :=
        (differentiableAt_const (Fin.elim0 : Fin 0 → ℂ)).prodMk differentiableAt_id
      exact ((hf.differentiableAt ((isOpen_polydisc 0 r R).mem_nhds hmem)).comp w hpair).differentiableWithinAt
  | m + 1, r, R, hr, hR, f, hf, k =>
      taylorCoeff_differentiableOn m r R hr hR _ (taylor_step hr hR hf (k 0)) (Fin.tail k)

end OMA_mo_334008

theorem OMA.solution : type_of% @OMA.S_mo_334008.main := by
  intro m r R hr hR f hf k
  have hdiff := OMA_mo_334008.taylorCoeff_differentiableOn m r R hr hR f hf k
  exact ⟨hdiff, hdiff.analyticOnNhd Metric.isOpen_ball⟩
