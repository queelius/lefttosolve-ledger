import OMAStatements.S_mo_145533
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-- Negative control 3: The dimension hypothesis `1 < d` in `mo-145533` is sharp.
In `d = 1` with `σ = 1`, `f(x) = e * exp(-x^2)` and
`g(x) = (e - (e + e⁻¹)) * exp(-x^2) + e^(1/4) * exp(-(x - 1/2)^2) + e^(1/4) * exp(-(x + 1/2)^2)`
have identical superlevel sets `{x | 1 ≤ f x} = {x | 1 ≤ g x} = [-1, 1]` (nonempty interior),
yet `f ≠ g` since `f(0) = e ≠ g(0) = 2 - e⁻¹`. -/
theorem neg_control_d1_counterexample :
    ∃ (n : ℕ) (_ : 0 < n) (σ : ℝ) (_ : 0 < σ)
      (c : Fin n → EuclideanSpace ℝ (Fin 1)) (a b : Fin n → ℝ),
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ∑ i, a i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2)
      let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ∑ i, b i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2)
      (interior {x | 1 ≤ f x}).Nonempty ∧
      {x | 1 ≤ f x} = {x | 1 ≤ g x} ∧
      f ≠ g := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let c : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i => match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => (1 / 2 : ℝ) • e1 | ⟨2, _⟩ => (-1 / 2 : ℝ) • e1
  let a : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => Real.exp 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  let b : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => Real.exp 1 - (Real.exp 1 + Real.exp (-1))
    | ⟨1, _⟩ => Real.exp (1 / 4)
    | ⟨2, _⟩ => Real.exp (1 / 4)
  refine ⟨3, by norm_num, 1, by norm_num, c, a, b, ?_, ?_, ?_⟩
  · have hf_simp : ∀ x : EuclideanSpace ℝ (Fin 1),
        (∑ i : Fin 3, a i * Real.exp (-‖x - c i‖ ^ 2 / (1 : ℝ) ^ 2)) =
          Real.exp (1 - ‖x‖ ^ 2) := by
      intro x
      simp only [Fin.sum_univ_three, a, c, zero_mul, add_zero, sub_zero, one_pow, div_one, ← Real.exp_add]
      ring_nf
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
    intro x hx
    simp only [Set.mem_setOf_eq, hf_simp]
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact Real.one_le_exp (by nlinarith [norm_nonneg x])
  · let u : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t) - Real.exp (t ^ 2)
    have hexp_neg : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := fun t => by
      simpa using (hasDerivAt_id' t).neg.exp
    have hexp_sq : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x ^ 2)) (2 * t * Real.exp (t ^ 2)) t := fun t => by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa [two_mul] using ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq x)
      simpa [mul_comm] using hsq.exp
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (Real.exp t - Real.exp (-t) - 2 * t * Real.exp (t ^ 2)) t := fun t => by
      have h := ((Real.hasDerivAt_exp t).add (hexp_neg t)).sub (hexp_sq t)
      exact h.congr_deriv (by ring)
    have hcosh_nonneg : ∀ s : ℝ, 0 ≤ s → Real.exp s + Real.exp (-s) ≤ 2 * Real.exp (s ^ 2) := by
      intro s hs
      have h2e : ∀ r : ℝ, 0 ≤ r → 0 < (4 + 8 * r ^ 2) * Real.exp (r ^ 2) - (Real.exp r + Real.exp (-r)) := by
        intro r hr
        have h1 : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
        have h2 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
        have h3 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (r ^ 2 - r) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 1 / 2)])
        have h4 : (3 / 4 : ℝ) * Real.exp r ≤ Real.exp (r ^ 2) := by
          have := mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos r).le
          rwa [← Real.exp_add, sub_add_cancel] at this
        nlinarith [Real.exp_pos (r ^ 2), Real.exp_pos r]
      let q' : ℝ → ℝ := fun r => 4 * r * Real.exp (r ^ 2) - Real.exp r + Real.exp (-r)
      have hq'_deriv : ∀ r, HasDerivAt q' ((4 + 8 * r ^ 2) * Real.exp (r ^ 2) - (Real.exp r + Real.exp (-r))) r := fun r => by
        have d1 := ((hasDerivAt_id' r).const_mul 4).mul (hexp_sq r)
        have h := ((d1.sub (Real.hasDerivAt_exp r)).add (hexp_neg r))
        exact h.congr_deriv (by ring)
      have hq'_nonneg : ∀ r ∈ Set.Ici (0 : ℝ), 0 ≤ q' r := by
        intro r hr
        have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hq'_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hq'_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hq'_deriv x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            exact (h2e x hx0).le)
        have h0 : q' 0 = 0 := by simp [q']
        rw [← h0]; exact hmono (Set.mem_Ici.mpr le_rfl) hr hr
      let q : ℝ → ℝ := fun r => 2 * Real.exp (r ^ 2) - Real.exp r - Real.exp (-r)
      have hq_deriv : ∀ r, HasDerivAt q (q' r) r := fun r => by
        have h := (((hexp_sq r).const_mul 2).sub (Real.hasDerivAt_exp r)).sub (hexp_neg r)
        exact h.congr_deriv (by simp only [q']; ring)
      have hq_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hq_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hq_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hq_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          exact hq'_nonneg x hx0)
      have h0 : q 0 = 0 := by simp [q]; norm_num
      have := hq_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      rw [h0] at this; simp only [q] at this; linarith
    have hu_deriv_neg : ∀ t : ℝ, 0 < t → Real.exp t - Real.exp (-t) - 2 * t * Real.exp (t ^ 2) < 0 := by
      intro t ht
      let w : ℝ → ℝ := fun s => 2 * s * Real.exp (s ^ 2) - (Real.exp s - Real.exp (-s))
      have hw_deriv : ∀ s, HasDerivAt w ((2 + 4 * s ^ 2) * Real.exp (s ^ 2) - (Real.exp s + Real.exp (-s))) s := fun s => by
        have d1 := ((hasDerivAt_id' s).const_mul 2).mul (hexp_sq s)
        have h := d1.sub ((Real.hasDerivAt_exp s).sub (hexp_neg s))
        exact h.congr_deriv (by ring)
      have hw_strict := strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (hw_deriv x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [(hw_deriv x).deriv]
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          have hle := hcosh_nonneg x hx0.le
          have hpos : 0 < 4 * x ^ 2 * Real.exp (x ^ 2) := by positivity
          linarith)
      have hw0 : w 0 = 0 := by simp [w]
      have hwt := hw_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
      rw [hw0] at hwt; simp only [w] at hwt; linarith
    have hu_strictAnti : StrictAntiOn u (Set.Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0)
        (fun x _ => (hu_deriv x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [(hu_deriv x).deriv]
          exact hu_deriv_neg x (by simpa [interior_Ici] using hx))
    ext x
    simp only [Set.mem_setOf_eq]
    have hnorm_eq : ∀ r : ℝ, ‖x - r • e1‖ ^ 2 = (x 0 - r) ^ 2 := by
      intro r
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1, EuclideanSpace.single_apply]
    have hnorm0 : ‖x‖ ^ 2 = (x 0) ^ 2 := by simpa using hnorm_eq 0
    have hf_val : (∑ i : Fin 3, a i * Real.exp (-‖x - c i‖ ^ 2 / (1 : ℝ) ^ 2)) =
        Real.exp (-(x 0) ^ 2) * Real.exp 1 := by
      simp only [Fin.sum_univ_three, a, c, zero_mul, add_zero, sub_zero, one_pow, div_one, hnorm0]
      ring
    have hg_val : (∑ i : Fin 3, b i * Real.exp (-‖x - c i‖ ^ 2 / (1 : ℝ) ^ 2)) =
        Real.exp (-(x 0) ^ 2) * (Real.exp 1 - (Real.exp 1 + Real.exp (-1)) + Real.exp (x 0) + Real.exp (-(x 0))) := by
      simp only [Fin.sum_univ_three, b, c, sub_zero, one_pow, div_one, hnorm0, hnorm_eq]
      have h1 : Real.exp (1 / 4) * Real.exp (-(x 0 - 1 / 2) ^ 2) = Real.exp (-(x 0) ^ 2) * Real.exp (x 0) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (1 / 4) * Real.exp (-(x 0 - -1 / 2) ^ 2) = Real.exp (-(x 0) ^ 2) * Real.exp (-(x 0)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1, h2]; ring
    rw [hf_val, hg_val]
    have hexp_pos : 0 < Real.exp ((x 0) ^ 2) := Real.exp_pos _
    have hmul_iff : ∀ M : ℝ, 1 ≤ Real.exp (-(x 0) ^ 2) * M ↔ Real.exp ((x 0) ^ 2) ≤ M := fun M => by
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h hexp_pos.le
        rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        exact this
      · intro h
        have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(x 0) ^ 2)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    rw [hmul_iff, hmul_iff]
    have hleft : Real.exp ((x 0) ^ 2) ≤ Real.exp 1 ↔ |x 0| ≤ 1 := by
      rw [Real.exp_le_exp, ← sq_abs (x 0)]
      constructor
      · intro h; nlinarith [abs_nonneg (x 0)]
      · intro h; nlinarith [abs_nonneg (x 0)]
    have hu_even : u |x 0| = Real.exp (x 0) + Real.exp (-(x 0)) - Real.exp ((x 0) ^ 2) := by
      simp only [u, sq_abs]
      rcases le_or_gt 0 (x 0) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_neg]; ring
    have hright : Real.exp ((x 0) ^ 2) ≤ Real.exp 1 - (Real.exp 1 + Real.exp (-1)) + Real.exp (x 0) + Real.exp (-(x 0)) ↔
        u 1 ≤ u |x 0| := by
      rw [hu_even]; simp only [u, one_pow]; constructor <;> intro h <;> linarith
    rw [hleft, hright]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (hu_strictAnti (Set.mem_Ici.mpr (abs_nonneg _)) (by norm_num) hlt).le
    · intro hu_le
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hu_le (hu_strictAnti (by norm_num) (Set.mem_Ici.mpr (abs_nonneg _)) hgt)
  · intro hfg
    have h0 := congr_fun hfg 0
    simp only [Fin.sum_univ_three, a, b, c, zero_mul, add_zero, sub_zero, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, one_pow, div_one, norm_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
      Real.exp_zero, mul_one] at h0
    have he1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_single]
    rw [he1] at h0
    have hmul : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h0' : Real.exp 1 = (Real.exp 1 - (Real.exp 1 + Real.exp (-1))) +
        Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) + Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) := by
      convert h0 using 2 <;> norm_num
    have hexp1 : 2 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    linarith [h0', hmul, Real.exp_pos (-1)]
