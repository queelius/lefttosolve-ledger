import OMAStatements.S_mo_326854

-- Problem: Why should we give special attention to at most polynomially growing solutions of PDEs?
-- Upstream: formal-conjectures statements/mo-326854.lean:0 (declaration OMA.S_mo_326854.main)
-- Credit: @queelius (Alexander Richard Towell)

namespace OMA_mo_326854

open OMA.S_mo_326854 Filter Topology Real
open scoped BigOperators Real

/-! ### Part 1: Trivial solution u ≡ 0 -/

private lemma zero_isClassicalSolution : IsClassicalSolution (fun _ _ => 0) := by
  refine ⟨continuousOn_const, fun _ => rfl, fun _ _ _ => ?_, ?_, ?_, ?_, fun _ _ _ => ?_⟩
  · refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
    have h0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext; exact deriv_const _ _
    rw [h0]
    exact differentiableAt_const _
  · have h0 : (fun p : ℝ × ℝ => deriv (fun _ : ℝ => (0 : ℝ)) p.1) = fun _ => 0 := by
      ext; exact deriv_const _ _
    rw [h0]; exact continuousOn_const
  · have h0 : (fun p : ℝ × ℝ => deriv (fun _ : ℝ => (0 : ℝ)) p.2) = fun _ => 0 := by
      ext; exact deriv_const _ _
    rw [h0]; exact continuousOn_const
  · have h0 : (fun p : ℝ × ℝ => deriv (deriv (fun _ : ℝ => (0 : ℝ))) p.2) = fun _ => 0 := by
      ext p
      have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext; exact deriv_const _ _
      rw [hd]; exact deriv_const _ _
    rw [h0]; exact continuousOn_const
  · have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext; exact deriv_const _ _
    rw [hd, deriv_const]
    simp [σ, μ]

/-! ### Part 2: Complex analytic G(z) = exp(-1/z^2) and Cauchy derivative bounds -/

private noncomputable def G (z : ℂ) : ℂ := Complex.exp (-(z ^ 2)⁻¹)

private noncomputable def g (t : ℝ) : ℝ := if 0 < t then Real.exp (-(t ^ 2)⁻¹) else 0

private lemma differentiableOn_G : DifferentiableOn ℂ G ({(0 : ℂ)}ᶜ) := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hpow : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := differentiableAt_id.pow 2
  have hinv : DifferentiableAt ℂ (fun w : ℂ => (w ^ 2)⁻¹) z := hpow.inv (pow_ne_zero 2 hz0)
  exact (hinv.neg.cexp).differentiableWithinAt

private lemma differentiableOn_iteratedDeriv_G :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k G) ({(0 : ℂ)}ᶜ)
  | 0 => by simpa [iteratedDeriv_zero] using differentiableOn_G
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_G k).deriv isOpen_compl_singleton

private lemma differentiableAt_iteratedDeriv_G (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (iteratedDeriv k G) z :=
  (differentiableOn_iteratedDeriv_G k).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

private lemma iteratedDeriv_g_eq_G :
    ∀ (k : ℕ) {t : ℝ}, 0 < t →
      ((iteratedDeriv k g t : ℝ) : ℂ) = iteratedDeriv k G (t : ℂ) ∧
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have heq : ((iteratedDeriv 0 g t : ℝ) : ℂ) = iteratedDeriv 0 G (t : ℂ) := by
      simp only [iteratedDeriv_zero, g, ht, ↓reduceIte, G]
      push_cast
      rfl
    have hG_deriv : HasDerivAt G (deriv G (t : ℂ)) (t : ℂ) :=
      (differentiableOn_G.differentiableAt (isOpen_compl_singleton.mem_nhds (Complex.ofReal_ne_zero.mpr ht.ne'))).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => G (s : ℂ)) (deriv G (t : ℂ)) t :=
      hG_deriv.comp_ofReal
    have hev : (fun s : ℝ => (g s : ℂ)) =ᶠ[𝓝 t] (fun s : ℝ => G (s : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      simp only [g, hs', ↓reduceIte, G]
      push_cast
      rfl
    have hg_c : HasDerivAt (fun s : ℝ => (g s : ℂ)) (deriv G (t : ℂ)) t := hcomp.congr_of_eventuallyEq hev
    have hre : HasDerivAt g (deriv G (t : ℂ)).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg_c
      have hfun : (⇑Complex.reCLM ∘ fun s : ℝ => (g s : ℂ)) = g := by ext s; simp
      rw [hfun] at h1
      exact h1
    have hderiv_g : deriv g t = (deriv G (t : ℂ)).re := hre.deriv
    refine ⟨heq, ?_⟩
    rw [iteratedDeriv_zero, iteratedDeriv_one, hderiv_g]
    exact hre
  | succ k ih =>
    intro t ht
    have hG_deriv : HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) G (t : ℂ)) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_G k (Complex.ofReal_ne_zero.mpr ht.ne')).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => iteratedDeriv k G (s : ℂ)) (iteratedDeriv (k + 1) G (t : ℂ)) t :=
      hG_deriv.comp_ofReal
    have hev : (fun s : ℝ => ((iteratedDeriv k g s : ℝ) : ℂ)) =ᶠ[𝓝 t]
        (fun s : ℝ => iteratedDeriv k G (s : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (ih hs).1
    have hkc : HasDerivAt (fun s : ℝ => ((iteratedDeriv k g s : ℝ) : ℂ))
        (iteratedDeriv (k + 1) G (t : ℂ)) t := hcomp.congr_of_eventuallyEq hev
    have hre : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) G (t : ℂ)).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hkc
      have hfun : (⇑Complex.reCLM ∘ fun s : ℝ => ((iteratedDeriv k g s : ℝ) : ℂ)) = iteratedDeriv k g := by ext s; simp
      rw [hfun] at h1
      exact h1
    have him : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (iteratedDeriv (k + 1) G (t : ℂ)).im t := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hkc
      have hfun : (⇑Complex.imCLM ∘ fun s : ℝ => ((iteratedDeriv k g s : ℝ) : ℂ)) = fun _ => 0 := by ext s; simp
      rw [hfun] at h1
      exact h1
    have him0 : (iteratedDeriv (k + 1) G (t : ℂ)).im = 0 :=
      him.unique (hasDerivAt_const t (0 : ℝ))
    have hval : iteratedDeriv (k + 1) g t = (iteratedDeriv (k + 1) G (t : ℂ)).re := by
      rw [iteratedDeriv_succ]
      exact hre.deriv
    have hce : ((iteratedDeriv (k + 1) g t : ℝ) : ℂ) = iteratedDeriv (k + 1) G (t : ℂ) := by
      apply Complex.ext
      · simp [hval]
      · simp [him0]
    have hG_deriv2 : HasDerivAt (iteratedDeriv (k + 1) G) (iteratedDeriv (k + 2) G (t : ℂ)) (t : ℂ) := by
      rw [iteratedDeriv_succ (n := k + 1)]
      exact (differentiableAt_iteratedDeriv_G (k + 1) (Complex.ofReal_ne_zero.mpr ht.ne')).hasDerivAt
    have hcomp2 : HasDerivAt (fun s : ℝ => iteratedDeriv (k + 1) G (s : ℂ)) (iteratedDeriv (k + 2) G (t : ℂ)) t :=
      hG_deriv2.comp_ofReal
    have hev2 : (fun s : ℝ => ((iteratedDeriv (k + 1) g s : ℝ) : ℂ)) =ᶠ[𝓝 t]
        (fun s : ℝ => iteratedDeriv (k + 1) G (s : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      have hGs : HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) G (s : ℂ)) (s : ℂ) := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_G k (Complex.ofReal_ne_zero.mpr hs'.ne')).hasDerivAt
      have hcs : HasDerivAt (fun r : ℝ => ((iteratedDeriv k g r : ℝ) : ℂ))
          (iteratedDeriv (k + 1) G (s : ℂ)) s :=
        hGs.comp_ofReal.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hs'] with r hr; exact (ih hr).1)
      have hres : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) G (s : ℂ)).re s := by
        have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcs
        have hfun : (⇑Complex.reCLM ∘ fun r : ℝ => ((iteratedDeriv k g r : ℝ) : ℂ)) = iteratedDeriv k g := by ext r; simp
        rw [hfun] at h1
        exact h1
      have hims : (iteratedDeriv (k + 1) G (s : ℂ)).im = 0 := by
        have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hcs
        have hfun : (⇑Complex.imCLM ∘ fun r : ℝ => ((iteratedDeriv k g r : ℝ) : ℂ)) = fun _ => 0 := by ext r; simp
        rw [hfun] at h1
        exact h1.unique (hasDerivAt_const s (0 : ℝ))
      have hvs : iteratedDeriv (k + 1) g s = (iteratedDeriv (k + 1) G (s : ℂ)).re := by
        rw [iteratedDeriv_succ]; exact hres.deriv
      apply Complex.ext
      · simp [hvs]
      · simp [hims]
    have hre2 : HasDerivAt (iteratedDeriv (k + 1) g) (iteratedDeriv (k + 2) G (t : ℂ)).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcomp2.congr_of_eventuallyEq hev2)
      have hfun : (⇑Complex.reCLM ∘ fun s : ℝ => ((iteratedDeriv (k + 1) g s : ℝ) : ℂ)) = iteratedDeriv (k + 1) g := by ext s; simp
      rw [hfun] at h1
      exact h1
    have hval2 : iteratedDeriv (k + 2) g t = (iteratedDeriv (k + 2) G (t : ℂ)).re := by
      rw [iteratedDeriv_succ (n := k + 1)]; exact hre2.deriv
    exact ⟨hce, hval2.symm ▸ hre2⟩

private lemma hasDerivAt_iteratedDeriv_g (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t :=
  (iteratedDeriv_g_eq_G k ht).2

private lemma continuousOn_iteratedDeriv_g (k : ℕ) :
    ContinuousOn (iteratedDeriv k g) (Set.Ioi 0) :=
  fun _ ht => (hasDerivAt_iteratedDeriv_g k ht).continuousAt.continuousWithinAt

private lemma norm_G_le_on_closedBall {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Metric.closedBall (t : ℂ) (t / 4)) :
    ‖G z‖ ≤ Real.exp (-1 / (8 * t ^ 2)) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre_dist : |z.re - t| ≤ t / 4 := by
    have h1 : |z.re - t| = |(z - (t : ℂ)).re| := by simp
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hz
  have him_dist : |z.im| ≤ t / 4 := by
    have h1 : |z.im| = |(z - (t : ℂ)).im| := by simp
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans hz
  have ha_lo : 3 * t / 4 ≤ z.re := by linarith [(abs_le.mp hre_dist).1]
  have ha_hi : z.re ≤ 5 * t / 4 := by linarith [(abs_le.mp hre_dist).2]
  have hb_lo : -(t / 4) ≤ z.im := (abs_le.mp him_dist).1
  have hb_hi : z.im ≤ t / 4 := (abs_le.mp him_dist).2
  have hsq_re : t ^ 2 / 2 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have hnormSq_pos : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]; nlinarith
  have hnormSq_hi : Complex.normSq z ≤ 2 * t ^ 2 := by
    rw [Complex.normSq_apply]; nlinarith
  have hinv_re : 1 / (8 * t ^ 2) ≤ ((z ^ 2)⁻¹).re := by
    rw [Complex.inv_re, sq z, Complex.mul_re, Complex.normSq_mul]
    have hnum : t ^ 2 / 2 ≤ z.re * z.re - z.im * z.im := by nlinarith
    have hden_pos : 0 < Complex.normSq z * Complex.normSq z := mul_pos hnormSq_pos hnormSq_pos
    have hden_le : Complex.normSq z * Complex.normSq z ≤ 4 * t ^ 4 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  unfold G
  rw [Complex.norm_exp, Complex.neg_re]
  have hneg : -((z ^ 2)⁻¹).re ≤ -1 / (8 * t ^ 2) := by
    have : -1 / (8 * t ^ 2) = -(1 / (8 * t ^ 2)) := by ring
    linarith
  exact Real.exp_le_exp.mpr hneg

private lemma abs_iteratedDeriv_g_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv n g t| ≤ (n.factorial : ℝ) * (4 / t) ^ n * Real.exp (-1 / (8 * t ^ 2)) := by
  have hce := (iteratedDeriv_g_eq_G n ht).1
  have habs : |iteratedDeriv n g t| = ‖iteratedDeriv n G (t : ℂ)‖ := by
    rw [← hce, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  have hρ : 0 < t / 4 := by linarith
  have hsub : Metric.closedBall (t : ℂ) (t / 4) ⊆ ({(0 : ℂ)}ᶜ) := by
    intro z hz h0
    rw [Set.mem_singleton_iff] at h0
    subst h0
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hz
    linarith
  have hdiff : DiffContOnCl ℂ G (Metric.ball (t : ℂ) (t / 4)) := by
    have hcl : closure (Metric.ball (t : ℂ) (t / 4)) ⊆ Metric.closedBall (t : ℂ) (t / 4) :=
      Metric.closure_ball_subset_closedBall
    exact (differentiableOn_G.mono (hcl.trans hsub)).diffContOnCl
  have hci := hdiff.circleIntegral_one_div_sub_center_pow_smul hρ n
  have hbound_int : ‖∮ z in C((t : ℂ), t / 4), (1 / (z - (t : ℂ)) ^ (n + 1)) • G z‖ ≤
      2 * Real.pi * (t / 4) * ((t / 4)⁻¹ ^ (n + 1) * Real.exp (-1 / (8 * t ^ 2))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_cl : z ∈ Metric.closedBall (t : ℂ) (t / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_left (norm_G_le_on_closedBall ht hz_cl) (by positivity)
  have hnorm_eq : ‖((n.factorial : ℂ)⁻¹) • iteratedDeriv n G (t : ℂ)‖ =
      ‖(2 * Real.pi * Complex.I)⁻¹ • ∮ z in C((t : ℂ), t / 4), (1 / (z - (t : ℂ)) ^ (n + 1)) • G z‖ := by
    rw [hci, smul_smul]
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    congr 2
    field_simp [h2piI]
  rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hnorm_eq
  have hdiv : (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n G (t : ℂ)‖ ≤
      (4 / t) ^ n * Real.exp (-1 / (8 * t ^ 2)) := by
    rw [hnorm_eq]
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C((t : ℂ), t / 4), (1 / (z - (t : ℂ)) ^ (n + 1)) • G z‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (t / 4) * ((t / 4)⁻¹ ^ (n + 1) * Real.exp (-1 / (8 * t ^ 2)))) :=
            mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = (4 / t) ^ n * Real.exp (-1 / (8 * t ^ 2)) := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have htne : t ≠ 0 := ht.ne'
            rw [pow_succ]
            field_simp [hpi, htne]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have := mul_le_mul_of_nonneg_left hdiv hfac_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at this
  linarith

/-! ### Part 3: Factorial inequalities and Tychonoff series -/

private lemma factorial_sq_le_double (n : ℕ) : n.factorial * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : (k + 1) * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc
      (k + 1) * k.factorial * ((k + 1) * k.factorial)
          = (k + 1) * (k + 1) * (k.factorial * k.factorial) := by ring
      _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := Nat.mul_le_mul h2 ih
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

private lemma factorial_mul_le_two_mul_add_one (n : ℕ) :
    (n + 1).factorial * n.factorial ≤ (2 * n + 1).factorial := by
  rw [Nat.factorial_succ (2 * n), Nat.factorial_succ n]
  calc
    (n + 1) * n.factorial * n.factorial = (n + 1) * (n.factorial * n.factorial) := by ring
    _ ≤ (2 * n + 1) * (2 * n).factorial := Nat.mul_le_mul (by omega) (factorial_sq_le_double n)

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private noncomputable def termU (n : ℕ) (t x : ℝ) : ℝ :=
  iteratedDeriv n g t / ((2 * n).factorial : ℝ) * x ^ (2 * n)

private noncomputable def termUt (n : ℕ) (t x : ℝ) : ℝ :=
  iteratedDeriv (n + 1) g t / ((2 * n).factorial : ℝ) * x ^ (2 * n)

private noncomputable def termUx (n : ℕ) (t x : ℝ) : ℝ :=
  iteratedDeriv (n + 1) g t / ((2 * n + 1).factorial : ℝ) * x ^ (2 * n + 1)

private noncomputable def uTych (t x : ℝ) : ℝ :=
  if 0 < t then ∑' n : ℕ, termU n t x else 0

private noncomputable def utTych (t x : ℝ) : ℝ := ∑' n : ℕ, termUt n t x

private noncomputable def uxTych (t x : ℝ) : ℝ := ∑' n : ℕ, termUx n t x

private lemma norm_termU_le (n : ℕ) {t x M : ℝ} (ht : 0 < t) (hx : |x| ≤ M) :
    ‖termU n t x‖ ≤ (4 * M ^ 2 / t) ^ n / (n.factorial : ℝ) * Real.exp (-1 / (8 * t ^ 2)) := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  rw [Real.norm_eq_abs]
  unfold termU
  rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (2 * n)), abs_pow]
  have hderiv := abs_iteratedDeriv_g_le n ht
  have hfac_le : (n.factorial : ℝ) / ((2 * n).factorial : ℝ) ≤ 1 / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (2 * n)) (by exact_mod_cast Nat.factorial_pos n)]
    rw [one_mul]
    exact_mod_cast factorial_sq_le_double n
  have hx_pow : |x| ^ (2 * n) ≤ (M ^ 2) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [abs_nonneg x]) n
  calc
    |iteratedDeriv n g t| / ((2 * n).factorial : ℝ) * |x| ^ (2 * n)
        ≤ ((n.factorial : ℝ) * (4 / t) ^ n * Real.exp (-1 / (8 * t ^ 2))) /
            ((2 * n).factorial : ℝ) * (M ^ 2) ^ n := by
          refine mul_le_mul (div_le_div_of_nonneg_right hderiv (by positivity)) hx_pow (by positivity) (by positivity)
    _ = ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) * ((4 / t) ^ n * (M ^ 2) ^ n) *
          Real.exp (-1 / (8 * t ^ 2)) := by ring
    _ ≤ (1 / (n.factorial : ℝ)) * ((4 / t) ^ n * (M ^ 2) ^ n) * Real.exp (-1 / (8 * t ^ 2)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac_le (by positivity)) (Real.exp_pos _).le
    _ = (4 * M ^ 2 / t) ^ n / (n.factorial : ℝ) * Real.exp (-1 / (8 * t ^ 2)) := by
          rw [← mul_pow]
          have : 4 / t * M ^ 2 = 4 * M ^ 2 / t := by ring
          rw [this]; ring

private lemma norm_termUt_le (n : ℕ) {t t0 x M : ℝ} (ht0 : 0 < t0) (ht : t0 ≤ t) (hx : |x| ≤ M) :
    ‖termUt n t x‖ ≤ (4 / t0) * ((8 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  rw [Real.norm_eq_abs]
  unfold termUt
  rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (2 * n)), abs_pow]
  have hderiv := abs_iteratedDeriv_g_le (n + 1) ht_pos
  have hexp_le : Real.exp (-1 / (8 * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have h4t : 4 / t ≤ 4 / t0 := div_le_div_of_nonneg_left (by norm_num) ht0 ht
  have hfac_le : ((n + 1).factorial : ℝ) / ((2 * n).factorial : ℝ) ≤ (2 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (2 * n)) (by exact_mod_cast Nat.factorial_pos n)]
    have h1 : (n + 1).factorial * n.factorial ≤ 2 ^ n * (2 * n).factorial := by
      rw [Nat.factorial_succ]
      calc
        (n + 1) * n.factorial * n.factorial = (n + 1) * (n.factorial * n.factorial) := by ring
        _ ≤ 2 ^ n * (2 * n).factorial := Nat.mul_le_mul (add_one_le_two_pow n) (factorial_sq_le_double n)
    exact_mod_cast h1
  have hx_pow : |x| ^ (2 * n) ≤ (M ^ 2) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [abs_nonneg x]) n
  calc
    |iteratedDeriv (n + 1) g t| / ((2 * n).factorial : ℝ) * |x| ^ (2 * n)
        ≤ (((n + 1).factorial : ℝ) * (4 / t) ^ (n + 1) * 1) / ((2 * n).factorial : ℝ) * (M ^ 2) ^ n := by
          refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hx_pow (by positivity) (by positivity)
          exact hderiv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ ≤ (((n + 1).factorial : ℝ) * (4 / t0) ^ (n + 1)) / ((2 * n).factorial : ℝ) * (M ^ 2) ^ n := by
          rw [mul_one]
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4t _) (by positivity))
            (by positivity)) (by positivity)
    _ = (4 / t0) * (((n + 1).factorial : ℝ) / ((2 * n).factorial : ℝ)) * ((4 / t0) ^ n * (M ^ 2) ^ n) := by
          rw [pow_succ]; ring
    _ ≤ (4 / t0) * ((2 : ℝ) ^ n / (n.factorial : ℝ)) * ((4 / t0) ^ n * (M ^ 2) ^ n) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac_le (by positivity)) (by positivity)
    _ = (4 / t0) * ((8 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) := by
          have hpow : (2 : ℝ) ^ n * ((4 / t0) ^ n * (M ^ 2) ^ n) = (8 * M ^ 2 / t0) ^ n := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
          calc
            4 / t0 * ((2 : ℝ) ^ n / (n.factorial : ℝ)) * ((4 / t0) ^ n * (M ^ 2) ^ n)
                = (4 / t0) * (((2 : ℝ) ^ n * ((4 / t0) ^ n * (M ^ 2) ^ n)) / (n.factorial : ℝ)) := by ring
            _ = (4 / t0) * ((8 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) := by rw [hpow]

private lemma norm_termUx_le (n : ℕ) {t t0 x M : ℝ} (ht0 : 0 < t0) (ht : t0 ≤ t) (hx : |x| ≤ M) :
    ‖termUx n t x‖ ≤ (4 * M / t0) * ((4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  rw [Real.norm_eq_abs]
  unfold termUx
  rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (2 * n + 1)), abs_pow]
  have hderiv := abs_iteratedDeriv_g_le (n + 1) ht_pos
  have hexp_le : Real.exp (-1 / (8 * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have h4t : 4 / t ≤ 4 / t0 := div_le_div_of_nonneg_left (by norm_num) ht0 ht
  have hfac_le : ((n + 1).factorial : ℝ) / ((2 * n + 1).factorial : ℝ) ≤ 1 / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (2 * n + 1)) (by exact_mod_cast Nat.factorial_pos n),
      one_mul]
    exact_mod_cast factorial_mul_le_two_mul_add_one n
  have hx_pow : |x| ^ (2 * n + 1) ≤ M * (M ^ 2) ^ n := by
    rw [pow_succ, pow_mul]
    have h1 : (|x| ^ 2) ^ n ≤ (M ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [abs_nonneg x]) n
    have := mul_le_mul h1 hx (abs_nonneg x) (by positivity)
    linarith
  calc
    |iteratedDeriv (n + 1) g t| / ((2 * n + 1).factorial : ℝ) * |x| ^ (2 * n + 1)
        ≤ (((n + 1).factorial : ℝ) * (4 / t) ^ (n + 1) * 1) / ((2 * n + 1).factorial : ℝ) * (M * (M ^ 2) ^ n) := by
          refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hx_pow (by positivity) (by positivity)
          exact hderiv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ ≤ (((n + 1).factorial : ℝ) * (4 / t0) ^ (n + 1)) / ((2 * n + 1).factorial : ℝ) * (M * (M ^ 2) ^ n) := by
          rw [mul_one]
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4t _) (by positivity))
            (by positivity)) (by positivity)
    _ = (4 * M / t0) * (((n + 1).factorial : ℝ) / ((2 * n + 1).factorial : ℝ)) * ((4 / t0) ^ n * (M ^ 2) ^ n) := by
          rw [pow_succ]; ring
    _ ≤ (4 * M / t0) * (1 / (n.factorial : ℝ)) * ((4 / t0) ^ n * (M ^ 2) ^ n) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac_le (by positivity)) (by positivity)
    _ = (4 * M / t0) * ((4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) := by
          rw [← mul_pow]
          have : 4 / t0 * M ^ 2 = 4 * M ^ 2 / t0 := by ring
          rw [this]; ring

private lemma summable_termU {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun n : ℕ => termU n t x) := by
  refine Summable.of_norm_bounded (g := fun n => (4 * |x| ^ 2 / t) ^ n / (n.factorial : ℝ) * Real.exp (-1 / (8 * t ^ 2))) ?_ ?_
  · exact (Real.summable_pow_div_factorial _).mul_right _
  · intro n; exact norm_termU_le n ht (le_refl _)

private lemma summable_termUt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun n : ℕ => termUt n t x) := by
  refine Summable.of_norm_bounded (g := fun n => (4 / t) * ((8 * |x| ^ 2 / t) ^ n / (n.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial _).mul_left _
  · intro n; exact norm_termUt_le n ht (le_refl _) (le_refl _)

private lemma summable_termUx {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun n : ℕ => termUx n t x) := by
  refine Summable.of_norm_bounded (g := fun n => (4 * |x| / t) * ((4 * |x| ^ 2 / t) ^ n / (n.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial _).mul_left _
  · intro n; exact norm_termUx_le n ht (le_refl _) (le_refl _)

/-! ### Part 4: Termwise differentiation and PDE u_t = u_xx -/

private lemma hasDerivAt_uTych_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => uTych s x) (utTych t x) t := by
  have hev : (fun s => uTych s x) =ᶠ[𝓝 t] (fun s => ∑' n : ℕ, termU n s x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp [uTych, hs']
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  unfold utTych
  let t0 := t / 2
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have hmem : t ∈ Set.Ioi t0 := by change t / 2 < t; linarith
  have hu : Summable (fun n : ℕ => (4 / t0) * ((8 * |x| ^ 2 / t0) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (8 * |x| ^ 2 / t0)).mul_left (4 / t0)
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ => (4 / t0) * ((8 * |x| ^ 2 / t0) ^ n / (n.factorial : ℝ)))
    (g := fun n s => termU n s x) (g' := fun n s => termUt n s x)
    (t := Set.Ioi t0) (y₀ := t)
    ?_ isOpen_Ioi isPreconnected_Ioi ?_ ?_ hmem (summable_termU ht x) hmem
  · exact hu
  · intro n s hs
    have hs_pos : 0 < s := lt_trans ht0 hs
    unfold termU termUt
    exact ((hasDerivAt_iteratedDeriv_g n hs_pos).div_const _).mul_const _
  · intro n s hs
    exact norm_termUt_le n ht0 hs.le (le_refl _)

private lemma hasDerivAt_uTych_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => uTych t y) (uxTych t x) x := by
  have heq : (fun y => uTych t y) = fun y => ∑' n : ℕ, termU n t y := by
    ext y; simp [uTych, ht]
  rw [heq]
  have hsplit : (fun y => ∑' n : ℕ, termU n t y) = fun y => g t + ∑' n : ℕ, termU (n + 1) t y := by
    ext y
    rw [(summable_termU ht y).tsum_eq_zero_add]
    simp [termU]
  rw [hsplit]
  have hderiv_tail : HasDerivAt (fun y => ∑' n : ℕ, termU (n + 1) t y) (uxTych t x) x := by
    unfold uxTych
    let M := |x| + 1
    let S := Metric.ball x 1
    have hu : Summable (fun n : ℕ => (4 * M / t) * ((4 * M ^ 2 / t) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (4 * M ^ 2 / t)).mul_left (4 * M / t)
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ => (4 * M / t) * ((4 * M ^ 2 / t) ^ n / (n.factorial : ℝ)))
      (g := fun n y => termU (n + 1) t y) (g' := fun n y => termUx n t y)
      (t := S) (y₀ := x)
      ?_ Metric.isOpen_ball (convex_ball x 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self zero_lt_one)
      ((summable_nat_add_iff 1).mpr (summable_termU ht x))
      (Metric.mem_ball_self zero_lt_one)
    · exact hu
    · intro n y _
      unfold termU termUx
      have hp : HasDerivAt (fun z : ℝ => z ^ (2 * (n + 1))) ((2 * n + 2 : ℝ) * y ^ (2 * n + 1)) y :=
        (hasDerivAt_pow (2 * (n + 1)) y).congr_deriv (by
          have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          rw [hexp]; push_cast; ring)
      refine (hp.const_mul _).congr_deriv ?_
      have hfac : ((2 * (n + 1)).factorial : ℝ) = (2 * n + 2 : ℝ) * ((2 * n + 1).factorial : ℝ) := by
        have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        push_cast; ring
      have h2ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [h2ne]
    · intro n y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hyM : |y| ≤ M := by
        have := abs_sub_abs_le_abs_sub y x
        linarith
      exact norm_termUx_le n ht (le_refl _) hyM
  simpa using hderiv_tail.const_add (g t)

private lemma hasDerivAt_uxTych_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => uxTych t y) (utTych t x) x := by
  unfold uxTych utTych
  let M := |x| + 1
  let S := Metric.ball x 1
  have hu : Summable (fun n : ℕ => (4 / t) * ((8 * M ^ 2 / t) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (8 * M ^ 2 / t)).mul_left (4 / t)
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ => (4 / t) * ((8 * M ^ 2 / t) ^ n / (n.factorial : ℝ)))
    (g := fun n y => termUx n t y) (g' := fun n y => termUt n t y)
    (t := S) (y₀ := x)
    ?_ Metric.isOpen_ball (convex_ball x 1).isPreconnected ?_ ?_
    (Metric.mem_ball_self zero_lt_one)
    (summable_termUx ht x)
    (Metric.mem_ball_self zero_lt_one)
  · exact hu
  · intro n y _
    unfold termUx termUt
    have hp : HasDerivAt (fun z : ℝ => z ^ (2 * n + 1)) ((2 * n + 1 : ℝ) * y ^ (2 * n)) y :=
      (hasDerivAt_pow (2 * n + 1) y).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)
    refine (hp.const_mul _).congr_deriv ?_
    have hfac : ((2 * n + 1).factorial : ℝ) = (2 * n + 1 : ℝ) * ((2 * n).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast; ring
    have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hne]
  · intro n y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyM : |y| ≤ M := by
      have := abs_sub_abs_le_abs_sub y x
      linarith
    exact norm_termUt_le n ht (le_refl _) hyM

private lemma deriv_uTych_x_eq {t : ℝ} (ht : 0 < t) :
    deriv (fun y => uTych t y) = fun y => uxTych t y := by
  ext y
  exact (hasDerivAt_uTych_x ht y).deriv

/-! ### Part 5: Continuity on (0, infty) x R and [0, infty) x R -/

private lemma continuousOn_utTych :
    ContinuousOn (fun p : ℝ × ℝ => utTych p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  let t0 := p.1 / 2
  let M := |p.2| + 1
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  let B : Set (ℝ × ℝ) := Set.Ioi t0 ×ˢ Metric.ball p.2 1
  have hB_open : IsOpen B := isOpen_Ioi.prod Metric.isOpen_ball
  have hpB : p ∈ B := ⟨by change p.1 / 2 < p.1; linarith, Metric.mem_ball_self zero_lt_one⟩
  have hcontB : ContinuousOn (fun q : ℝ × ℝ => utTych q.1 q.2) B := by
    unfold utTych
    have hu : Summable (fun n : ℕ => (4 / t0) * ((8 * M ^ 2 / t0) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (8 * M ^ 2 / t0)).mul_left (4 / t0)
    refine continuousOn_tsum (u := fun n : ℕ => (4 / t0) * ((8 * M ^ 2 / t0) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_
    · intro n
      unfold termUt
      have h1 : ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv (n + 1) g q.1) B :=
        (continuousOn_iteratedDeriv_g (n + 1)).comp continuousOn_fst (fun q hq => lt_trans ht0 hq.1)
      exact (h1.div_const _).mul (continuousOn_snd.pow _)
    · exact hu
    · intro n q hq
      have hq2 : |q.2| ≤ M := by
        have hdist : |q.2 - p.2| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
        linarith [abs_sub_abs_le_abs_sub q.2 p.2]
      exact norm_termUt_le n ht0 hq.1.le hq2
  exact (hcontB.continuousAt (hB_open.mem_nhds hpB)).continuousWithinAt

private lemma continuousOn_uxTych :
    ContinuousOn (fun p : ℝ × ℝ => uxTych p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  let t0 := p.1 / 2
  let M := |p.2| + 1
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  let B : Set (ℝ × ℝ) := Set.Ioi t0 ×ˢ Metric.ball p.2 1
  have hB_open : IsOpen B := isOpen_Ioi.prod Metric.isOpen_ball
  have hpB : p ∈ B := ⟨by change p.1 / 2 < p.1; linarith, Metric.mem_ball_self zero_lt_one⟩
  have hcontB : ContinuousOn (fun q : ℝ × ℝ => uxTych q.1 q.2) B := by
    unfold uxTych
    have hu : Summable (fun n : ℕ => (4 * M / t0) * ((4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (4 * M ^ 2 / t0)).mul_left (4 * M / t0)
    refine continuousOn_tsum (u := fun n : ℕ => (4 * M / t0) * ((4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_
    · intro n
      unfold termUx
      have h1 : ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv (n + 1) g q.1) B :=
        (continuousOn_iteratedDeriv_g (n + 1)).comp continuousOn_fst (fun q hq => lt_trans ht0 hq.1)
      exact (h1.div_const _).mul (continuousOn_snd.pow _)
    · exact hu
    · intro n q hq
      have hq2 : |q.2| ≤ M := by
        have hdist : |q.2 - p.2| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
        linarith [abs_sub_abs_le_abs_sub q.2 p.2]
      exact norm_termUx_le n ht0 hq.1.le hq2
  exact (hcontB.continuousAt (hB_open.mem_nhds hpB)).continuousWithinAt

private lemma continuousOn_uTych_pos :
    ContinuousOn (fun p : ℝ × ℝ => uTych p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  let t0 := p.1 / 2
  let M := |p.2| + 1
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  let B : Set (ℝ × ℝ) := Set.Ioi t0 ×ˢ Metric.ball p.2 1
  have hB_open : IsOpen B := isOpen_Ioi.prod Metric.isOpen_ball
  have hpB : p ∈ B := ⟨by change p.1 / 2 < p.1; linarith, Metric.mem_ball_self zero_lt_one⟩
  have hcontB : ContinuousOn (fun q : ℝ × ℝ => ∑' n : ℕ, termU n q.1 q.2) B := by
    have hu : Summable (fun n : ℕ => (4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (4 * M ^ 2 / t0)
    refine continuousOn_tsum (u := fun n : ℕ => (4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ)) ?_ ?_ ?_
    · intro n
      unfold termU
      have h1 : ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv n g q.1) B :=
        (continuousOn_iteratedDeriv_g n).comp continuousOn_fst (fun q hq => lt_trans ht0 hq.1)
      exact (h1.div_const _).mul (continuousOn_snd.pow _)
    · exact hu
    · intro n q hq
      have hq2 : |q.2| ≤ M := by
        have hdist : |q.2 - p.2| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
        linarith [abs_sub_abs_le_abs_sub q.2 p.2]
      have hq_pos : 0 < q.1 := lt_trans ht0 hq.1
      have hle := norm_termU_le n hq_pos hq2
      have hexp : Real.exp (-1 / (8 * q.1 ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have hdiv : 4 * M ^ 2 / q.1 ≤ 4 * M ^ 2 / t0 :=
        div_le_div_of_nonneg_left (by positivity) ht0 hq.1.le
      calc
        ‖termU n q.1 q.2‖
            ≤ (4 * M ^ 2 / q.1) ^ n / (n.factorial : ℝ) * 1 :=
              hle.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ ≤ (4 * M ^ 2 / t0) ^ n / (n.factorial : ℝ) := by
              rw [mul_one]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv n) (by positivity)
  have hev : (fun q : ℝ × ℝ => uTych q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => ∑' n : ℕ, termU n q.1 q.2) := by
    filter_upwards [hB_open.mem_nhds hpB] with q hq
    simp [uTych, lt_trans ht0 hq.1]
  exact ((hcontB.continuousAt (hB_open.mem_nhds hpB)).congr hev.symm).continuousWithinAt

private lemma abs_uTych_le {t x M : ℝ} (ht : 0 < t) (hx : |x| ≤ M) :
    |uTych t x| ≤ Real.exp (4 * M ^ 2 / t - 1 / (8 * t ^ 2)) := by
  simp only [uTych, ht, ↓reduceIte]
  have hsum : Summable (fun n : ℕ => (4 * M ^ 2 / t) ^ n / (n.factorial : ℝ) * Real.exp (-1 / (8 * t ^ 2))) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hnorm : ‖∑' n : ℕ, termU n t x‖ ≤
      ∑' n : ℕ, (4 * M ^ 2 / t) ^ n / (n.factorial : ℝ) * Real.exp (-1 / (8 * t ^ 2)) :=
    norm_tsum_le_tsum_norm (summable_termU ht x).norm |>.trans
      (Summable.tsum_le_tsum (fun n => norm_termU_le n ht hx) (summable_termU ht x).norm hsum)
  have hexp_sum : ∑' n : ℕ, (4 * M ^ 2 / t) ^ n / (n.factorial : ℝ) = Real.exp (4 * M ^ 2 / t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [Real.norm_eq_abs, tsum_mul_right, hexp_sum, ← Real.exp_add] at hnorm
  have hsub : 4 * M ^ 2 / t + -1 / (8 * t ^ 2) = 4 * M ^ 2 / t - 1 / (8 * t ^ 2) := by ring
  rw [hsub] at hnorm
  exact hnorm

private lemma continuousOn_uTych :
    ContinuousOn (fun p : ℝ × ℝ => uTych p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) := by
  intro p hp
  have hp1 : 0 ≤ p.1 := hp.1
  rcases lt_or_eq_of_le hp1 with ht | ht0
  · exact (continuousOn_uTych_pos.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).continuousWithinAt
  · -- Continuity at (0, p.2) within [0, infty) x R
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M := |p.2| + 1
    -- For 0 < t <= δ, 4*M^2/t - 1/(8*t^2) <= -1/(16*t^2) and exp(-1/(16*t^2)) < ε
    have htend : Tendsto (fun t : ℝ => Real.exp (-(1 / (16 * t ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => 16 * t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ => 16 * t ^ 2) := by fun_prop
          have h0 : Tendsto (fun t : ℝ => 16 * t ^ 2) (𝓝[>] 0) (𝓝 (16 * (0 : ℝ) ^ 2)) :=
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := ht
          change 0 < 16 * t ^ 2
          positivity
      have hinv : Tendsto (fun t : ℝ => (16 * t ^ 2)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsq
      have hneg : Tendsto (fun t : ℝ => -(1 / (16 * t ^ 2))) (𝓝[>] 0) atBot := by
        have h1 : (fun t : ℝ => -(1 / (16 * t ^ 2))) = (fun y : ℝ => -y) ∘ (fun t : ℝ => (16 * t ^ 2)⁻¹) := by
          ext t; simp [one_div]
        rw [h1]
        exact tendsto_neg_atTop_atBot.comp hinv
      exact Real.tendsto_exp_atBot.comp hneg
    have hev := htend.eventually (Iio_mem_nhds hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let δ := min (min δ₁ 1) (1 / (64 * M ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos zero_lt_one) (by positivity)
    refine ⟨δ, hδ_pos, fun q hq hdist => ?_⟩
    have hq0 : 0 ≤ q.1 := hq.1
    have hu_p : uTych p.1 p.2 = 0 := by simp [uTych, ← ht0]
    rw [Real.dist_eq, hu_p, sub_zero]
    rcases lt_or_eq_of_le hq0 with hqt | hqt0
    · have hq1_lt : q.1 < δ := by
        have h1 : |q.1 - p.1| < δ := by
          have := (Prod.dist_eq (x := q) (y := p)).symm
          have hle : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
          simpa [Real.dist_eq] using lt_of_le_of_lt hle hdist
        rw [← ht0, sub_zero, abs_of_pos hqt] at h1
        exact h1
      have hq2_le : |q.2| ≤ M := by
        have h2 : |q.2 - p.2| < δ := by
          have hle : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
          simpa [Real.dist_eq] using lt_of_le_of_lt hle hdist
        have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [abs_sub_abs_le_abs_sub q.2 p.2]
      have hq_δ₁ : q.1 ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hqt]
        exact lt_of_lt_of_le hq1_lt ((min_le_left _ _).trans (min_le_left _ _))
      have hq_small : q.1 ≤ 1 / (64 * M ^ 2 + 1) := hq1_lt.le.trans (min_le_right _ _)
      have hexp_le : 4 * M ^ 2 / q.1 - 1 / (8 * q.1 ^ 2) ≤ -(1 / (16 * q.1 ^ 2)) := by
        have h64 : (64 * M ^ 2 + 1) * q.1 ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M ^ 2 + 1)).mp hq_small
          linarith
        have hmul : 4 * M ^ 2 * q.1 ≤ 1 / 16 := by nlinarith
        have hdiv : (4 * M ^ 2 * q.1) / q.1 ^ 2 ≤ (1 / 16) / q.1 ^ 2 :=
          div_le_div_of_nonneg_right hmul (sq_nonneg q.1)
        have h1 : 4 * M ^ 2 / q.1 = (4 * M ^ 2 * q.1) / q.1 ^ 2 := by field_simp [hqt.ne']
        have h2 : (1 / 16) / q.1 ^ 2 = 1 / (16 * q.1 ^ 2) := by ring
        have h3 : 1 / (8 * q.1 ^ 2) = 2 * (1 / (16 * q.1 ^ 2)) := by ring
        linarith
      calc
        |uTych q.1 q.2| ≤ Real.exp (4 * M ^ 2 / q.1 - 1 / (8 * q.1 ^ 2)) := abs_uTych_le hqt hq2_le
        _ ≤ Real.exp (-(1 / (16 * q.1 ^ 2))) := Real.exp_le_exp.mpr hexp_le
        _ < ε := hδ₁ ⟨hq_δ₁, hqt⟩
    · simp [uTych, ← hqt0, hε]

private lemma uTych_isClassicalSolution : IsClassicalSolution uTych := by
  refine ⟨continuousOn_uTych, fun x => by simp [uTych, φ], fun t ht x => ?_, ?_, ?_, ?_, fun t ht x => ?_⟩
  · refine ⟨(hasDerivAt_uTych_t ht x).differentiableAt,
      (hasDerivAt_uTych_x ht x).differentiableAt, ?_⟩
    rw [deriv_uTych_x_eq ht]
    exact (hasDerivAt_uxTych_x ht x).differentiableAt
  · refine continuousOn_utTych.congr fun p hp => ?_
    exact (hasDerivAt_uTych_t hp.1 p.2).deriv
  · refine continuousOn_uxTych.congr fun p hp => ?_
    exact (hasDerivAt_uTych_x hp.1 p.2).deriv
  · refine continuousOn_utTych.congr fun p hp => ?_
    rw [deriv_uTych_x_eq hp.1]
    exact (hasDerivAt_uxTych_x hp.1 p.2).deriv
  · rw [(hasDerivAt_uTych_t ht x).deriv, deriv_uTych_x_eq ht, (hasDerivAt_uxTych_x ht x).deriv]
    simp only [σ, μ, zero_mul, add_zero]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

private lemma uTych_nonzero : ∃ t x : ℝ, uTych t x ≠ 0 := by
  refine ⟨1, 0, ?_⟩
  simp only [uTych, zero_lt_one, ↓reduceIte]
  rw [tsum_eq_single 0]
  · simp [termU, g]
  · intro n hn
    unfold termU
    rw [zero_pow (by omega : 2 * n ≠ 0), mul_zero]

end OMA_mo_326854

theorem OMA.solution : type_of% @OMA.S_mo_326854.main :=
  ⟨OMA_mo_326854.zero_isClassicalSolution,
   OMA_mo_326854.uTych,
   OMA_mo_326854.uTych_isClassicalSolution,
   OMA_mo_326854.uTych_nonzero⟩
