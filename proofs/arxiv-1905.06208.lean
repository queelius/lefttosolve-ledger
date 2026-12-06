import OMAStatements.S_arxiv_1905_06208

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace A1905

/-! ### Part 1: Exponential distribution, 4-point log-concavity (IsTP2), and Exponential Transfer -/

noncomputable def expDensity (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-t) else 0

lemma expDensity_nonneg (t : ℝ) : 0 ≤ expDensity t := by
  unfold expDensity
  split_ifs
  · positivity
  · exact le_rfl

lemma measurable_expDensity : Measurable expDensity :=
  Measurable.ite measurableSet_Ici (Real.measurable_exp.comp measurable_neg) measurable_const

lemma integrable_expDensity : Integrable expDensity volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) volume := by
    have h1' : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) volume := by
      simpa using h1
    exact h1'.congr_set_ae Ioi_ae_eq_Ici.symm
  have h3 : expDensity = Set.indicator (Set.Ici 0) (fun t : ℝ => Real.exp (-t)) := by
    ext t
    simp [expDensity, Set.indicator]
  rw [h3, integrable_indicator_iff measurableSet_Ici]
  exact h2

lemma integral_expDensity : ∫ t : ℝ, expDensity t = 1 := by
  have h3 : expDensity = Set.indicator (Set.Ici 0) (fun t : ℝ => Real.exp (-t)) := by
    ext t; simp [expDensity, Set.indicator]
  rw [h3, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h4 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  simpa using h4

lemma lintegral_expDensity : ∫⁻ t : ℝ, ENNReal.ofReal (expDensity t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_expDensity (ae_of_all _ expDensity_nonneg),
    integral_expDensity, ENNReal.ofReal_one]

noncomputable def expLaw : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (expDensity t))

instance isProbabilityMeasure_expLaw : IsProbabilityMeasure expLaw := by
  refine ⟨?_⟩
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_expDensity

lemma integral_expLaw {g : ℝ → ℝ} :
    ∫ t, g t ∂expLaw = ∫ t, expDensity t * g t := by
  rw [expLaw, integral_withDensity_eq_integral_toReal_smul
    measurable_expDensity.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [ENNReal.toReal_ofReal (expDensity_nonneg t)]

lemma integral_expLaw_Ioi {g : ℝ → ℝ} :
    ∫ t, g t ∂expLaw = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * g t := by
  rw [integral_expLaw, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  ext t
  by_cases ht : 0 ≤ t <;> simp [expDensity, ht]

lemma integrable_expLaw_iff {g : ℝ → ℝ} :
    Integrable g expLaw ↔ Integrable (fun t => expDensity t * g t) volume := by
  let fNN : ℝ → ℝ≥0 := fun t => Real.toNNReal (expDensity t)
  have hfNN_eq : (fun t => ENNReal.ofReal (expDensity t)) = fun t => (fNN t : ℝ≥0∞) := rfl
  have hfNN_meas : AEMeasurable fNN volume :=
    (measurable_expDensity.real_toNNReal).aemeasurable
  rw [expLaw, hfNN_eq, integrable_withDensity_iff_integrable_smul₀ hfNN_meas]
  refine integrable_congr (ae_of_all _ fun t => ?_)
  change (fNN t : ℝ) * g t = expDensity t * g t
  simp [fNN, Real.coe_toNNReal _ (expDensity_nonneg t)]

lemma expLaw_Iic_zero : expLaw (Set.Iic 0) = 0 := by
  rw [expLaw, withDensity_apply _ measurableSet_Iic]
  have h : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (expDensity t) =
      ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (expDensity t) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  rw [h]
  refine setLIntegral_eq_zero measurableSet_Iio ?_
  intro t ht
  have : ¬ (0 ≤ t) := not_le.mpr ht
  simp [expDensity, this]

lemma ae_pos_expLaw : ∀ᵐ t ∂expLaw, 0 < t := by
  rw [ae_iff]
  have h : {t : ℝ | ¬ 0 < t} = Set.Iic 0 := by ext t; simp
  rw [h]
  exact expLaw_Iic_zero

lemma expLaw_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    expLaw (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [expLaw, withDensity_apply _ measurableSet_Ioi]
  have heq : Set.EqOn (fun t => ENNReal.ofReal (expDensity t))
      (fun t => ENNReal.ofReal (Real.exp (-t))) (Set.Ioi a) := by
    intro t ht
    have h0 : 0 ≤ t := le_trans ha (le_of_lt ht)
    simp [expDensity, h0]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi a) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hval := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  simp only [neg_mul, one_mul] at hval
  rw [hval]
  congr 1
  ring

lemma expLaw_Ici_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    expLaw (Set.Ici a) = ENNReal.ofReal (Real.exp (-a)) := by
  have h : expLaw (Set.Ici a) = expLaw (Set.Ioi a) := by
    have h1 : expLaw {a} = 0 := by
      rw [expLaw, withDensity_apply _ (measurableSet_singleton a)]
      simp
    have h2 : Set.Ici a = Set.Ioi a ∪ {a} := by ext x; simp [le_iff_eq_or_lt]
    rw [h2, measure_union (by simp) (measurableSet_singleton a), h1, add_zero]
  rw [h, expLaw_Ioi_of_nonneg ha]

noncomputable def expProd (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => expLaw)

instance isProbabilityMeasure_expProd (m : ℕ) : IsProbabilityMeasure (expProd m) := by
  unfold expProd
  infer_instance

/-! ### 4-point log-concavity (`IsTP2`) -/

def IsTP2 (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y Δ : ℝ, x ≤ y → 0 ≤ Δ → f (x - Δ) * f (y + Δ) ≤ f x * f y

lemma isTP2_expDensity : IsTP2 expDensity := by
  refine ⟨expDensity_nonneg, fun x y Δ hxy hΔ => ?_⟩
  by_cases h1 : 0 ≤ x - Δ
  · have h2 : 0 ≤ x := by linarith
    have h3 : 0 ≤ y := by linarith
    have h4 : 0 ≤ y + Δ := by linarith
    simp only [expDensity, h1, h2, h3, h4, ↓reduceIte]
    rw [← Real.exp_add, ← Real.exp_add]
    have : -(x - Δ) + -(y + Δ) = -x + -y := by ring
    rw [this]
  · simp only [expDensity, h1, ↓reduceIte, zero_mul]
    exact mul_nonneg (expDensity_nonneg x) (expDensity_nonneg y)

lemma IsTP2.mul_exp {f : ℝ → ℝ} (hf : IsTP2 f) (c : ℝ) :
    IsTP2 (fun x => f x * Real.exp (c * x)) := by
  refine ⟨fun x => mul_nonneg (hf.1 x) (Real.exp_pos _).le, fun x y Δ hxy hΔ => ?_⟩
  have h1 := hf.2 x y Δ hxy hΔ
  have hexp : Real.exp (c * (x - Δ)) * Real.exp (c * (y + Δ)) =
      Real.exp (c * x) * Real.exp (c * y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc f (x - Δ) * Real.exp (c * (x - Δ)) * (f (y + Δ) * Real.exp (c * (y + Δ)))
      = (f (x - Δ) * f (y + Δ)) * (Real.exp (c * (x - Δ)) * Real.exp (c * (y + Δ))) := by ring
    _ = (f (x - Δ) * f (y + Δ)) * (Real.exp (c * x) * Real.exp (c * y)) := by rw [hexp]
    _ ≤ (f x * f y) * (Real.exp (c * x) * Real.exp (c * y)) := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = f x * Real.exp (c * x) * (f y * Real.exp (c * y)) := by ring

lemma IsTP2.neg {f : ℝ → ℝ} (hf : IsTP2 f) : IsTP2 (fun x => f (-x)) := by
  refine ⟨fun x => hf.1 (-x), fun x y Δ hxy hΔ => ?_⟩
  have h1 := hf.2 (-y) (-x) Δ (by linarith) hΔ
  have e1 : -y - Δ = -(y + Δ) := by ring
  have e2 : -x + Δ = -(x - Δ) := by ring
  rw [e1, e2] at h1
  linarith [mul_comm (f (-(x - Δ))) (f (-(y + Δ))), mul_comm (f (-x)) (f (-y))]

lemma IsTP2.const_mul {f : ℝ → ℝ} (hf : IsTP2 f) {c : ℝ} (hc : 0 ≤ c) :
    IsTP2 (fun x => c * f x) := by
  refine ⟨fun x => mul_nonneg hc (hf.1 x), fun x y Δ hxy hΔ => ?_⟩
  have h1 := hf.2 x y Δ hxy hΔ
  nlinarith [mul_nonneg hc hc]

lemma IsTP2.four_point {f : ℝ → ℝ} (hf : IsTP2 f) {a b c d : ℝ}
    (hab : a ≤ b) (hac : a ≤ c) (hsum : a + d = b + c) :
    f a * f d ≤ f b * f c := by
  rcases le_total b c with hbc | hcb
  · have h1 := hf.2 b c (b - a) hbc (by linarith)
    have e1 : b - (b - a) = a := by ring
    have e2 : c + (b - a) = d := by linarith
    rw [e1, e2] at h1
    exact h1
  · have h1 := hf.2 c b (c - a) hcb (by linarith)
    have e1 : c - (c - a) = a := by ring
    have e2 : b + (c - a) = d := by linarith
    rw [e1, e2] at h1
    linarith [mul_comm (f c) (f b)]

lemma IsTP2.integral_Iic {f : ℝ → ℝ} (hf : IsTP2 f)
    (hint : ∀ x, IntegrableOn f (Set.Iic x) volume) :
    IsTP2 (fun x => ∫ u in Set.Iic x, f u) := by
  refine ⟨fun x => integral_nonneg fun u => hf.1 u, fun x y Δ hxy hΔ => ?_⟩
  set H : ℝ → ℝ := fun z => ∫ u in Set.Iic z, f u
  set D : ℝ := y - x + Δ
  have hD : 0 ≤ D := by linarith
  have hHx : H x = H (x - Δ) + ∫ u in Set.Ioc (x - Δ) x, f u := by
    have hunion : Set.Iic (x - Δ) ∪ Set.Ioc (x - Δ) x = Set.Iic x :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj : Disjoint (Set.Iic (x - Δ)) (Set.Ioc (x - Δ) x) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iic.mp hz1, hz2.1]
    have hIoc : IntegrableOn f (Set.Ioc (x - Δ) x) volume :=
      (hint x).mono_set (fun z hz => hz.2)
    simpa [H, hunion] using
      setIntegral_union hdisj measurableSet_Ioc (hint (x - Δ)) hIoc
  have hHy : H (y + Δ) = H y + ∫ v in Set.Ioc y (y + Δ), f v := by
    have hunion : Set.Iic y ∪ Set.Ioc y (y + Δ) = Set.Iic (y + Δ) :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj : Disjoint (Set.Iic y) (Set.Ioc y (y + Δ)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iic.mp hz1, hz2.1]
    have hIoc : IntegrableOn f (Set.Ioc y (y + Δ)) volume :=
      (hint (y + Δ)).mono_set (fun z hz => hz.2)
    simpa [H, hunion] using
      setIntegral_union hdisj measurableSet_Ioc (hint y) hIoc
  have hshift1 : H (x - Δ) = ∫ w in Set.Iic y, f (w - D) := by
    have h1 : x - Δ = y - D := by simp [D]; ring
    rw [show H (x - Δ) = ∫ w, Set.indicator (Set.Iic (y - D)) f w from by
      simp [H, h1, integral_indicator measurableSet_Iic]]
    rw [← integral_sub_right_eq_self (fun w => Set.indicator (Set.Iic (y - D)) f w) D]
    rw [← integral_indicator measurableSet_Iic]
    congr 1; ext w
    by_cases hw : w ≤ y
    · have hw' : w - D ≤ y - D := by linarith
      simp [Set.indicator, hw, hw']
    · have hw' : ¬ (w - D ≤ y - D) := by linarith
      simp [Set.indicator, hw, hw']
  have hshift2 : ∫ v in Set.Ioc y (y + Δ), f v = ∫ u in Set.Ioc (x - Δ) x, f (u + D) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    rw [← integral_add_right_eq_self (fun v => Set.indicator (Set.Ioc y (y + Δ)) f v) D]
    congr 1; ext u
    have hiff : (y < u + D ∧ u + D ≤ y + Δ) ↔ (x - Δ < u ∧ u ≤ x) := by
      simp only [D]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hu : x - Δ < u ∧ u ≤ x
    · have hu' := hiff.mpr hu
      simp [Set.indicator, Set.mem_Ioc, hu, hu']
    · have hu' : ¬ (y < u + D ∧ u + D ≤ y + Δ) := mt hiff.mp hu
      simp [Set.indicator, Set.mem_Ioc, hu, hu']
  have hint_sub : IntegrableOn (fun w => f (w - D)) (Set.Iic y) volume := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    have heq : Set.indicator (Set.Iic y) (fun w => f (w - D)) =
        fun w => Set.indicator (Set.Iic (y - D)) f (w - D) := by
      ext w
      by_cases hw : w ≤ y
      · have hw' : w - D ≤ y - D := by linarith
        simp [Set.indicator, hw, hw']
      · have hw' : ¬ (w - D ≤ y - D) := by linarith
        simp [Set.indicator, hw, hw']
    rw [heq]
    have h0 : Integrable (Set.indicator (Set.Iic (y - D)) f) volume :=
      (integrable_indicator_iff measurableSet_Iic).mpr (hint (y - D))
    exact h0.comp_sub_right D
  have hint_add : IntegrableOn (fun u => f (u + D)) (Set.Ioc (x - Δ) x) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioc]
    have heq : Set.indicator (Set.Ioc (x - Δ) x) (fun u => f (u + D)) =
        fun u => Set.indicator (Set.Ioc y (y + Δ)) f (u + D) := by
      ext u
      have hiff : (y < u + D ∧ u + D ≤ y + Δ) ↔ (x - Δ < u ∧ u ≤ x) := by
        simp only [D]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases hu : x - Δ < u ∧ u ≤ x
      · simp [Set.indicator, Set.mem_Ioc, hu, hiff.mpr hu]
      · simp [Set.indicator, Set.mem_Ioc, hu, mt hiff.mp hu]
    rw [heq]
    have h0 : Integrable (Set.indicator (Set.Ioc y (y + Δ)) f) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr ((hint (y + Δ)).mono_set (fun z hz => hz.2))
    exact h0.comp_add_right D
  have hint_Ioc_x : IntegrableOn f (Set.Ioc (x - Δ) x) volume :=
    (hint x).mono_set (fun z hz => hz.2)
  have hmain : H (x - Δ) * (∫ v in Set.Ioc y (y + Δ), f v) ≤
      H y * (∫ u in Set.Ioc (x - Δ) x, f u) := by
    rw [hshift1, hshift2]
    rw [← integral_mul_const, ← integral_mul_const]
    refine setIntegral_mono_on (hint_sub.mul_const _) ((hint y).mul_const _) measurableSet_Iic ?_
    intro w hw
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (hint_add.const_mul _) (hint_Ioc_x.const_mul _) measurableSet_Ioc ?_
    intro u hu
    have hwle : w ≤ y := Set.mem_Iic.mp hw
    exact hf.four_point
      (by linarith [hD])
      (by simp only [D]; linarith [hu.1])
      (by ring)
  rw [hHx, hHy]
  linarith

/-! ### Exponential Convolutions -/

noncomputable def convPos (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s, f (x - a * s) ∂expLaw

noncomputable def convNeg (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s, f (x + b * s) ∂expLaw

lemma convNeg_eq_convPos_neg (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convNeg b f x = convPos b (fun u => f (-u)) (-x) := by
  unfold convNeg convPos
  congr 1; ext s
  congr 1; ring

lemma convPos_nonneg (a : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ convPos a f x :=
  integral_nonneg fun _ => hf _

lemma convNeg_nonneg (b : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ convNeg b f x :=
  integral_nonneg fun _ => hf _

lemma integrable_prod_shift {f : ℝ → ℝ} (hf : Integrable f volume) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => f (p.1 + a * p.2)) (volume.prod expLaw) := by
  have hφ : Measurable (fun p : ℝ × ℝ => p.1 + a * p.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.1 + a * p.2)) (volume.prod expLaw) := by
    have hcomp : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 + a * p.2) (volume.prod expLaw) volume := by
      refine ⟨hφ, Measure.AbsolutelyContinuous.mk fun s hs hvol => ?_⟩
      rw [Measure.map_apply hφ hs, Measure.prod_apply_symm (hs.preimage hφ)]
      have hzero : ∀ t : ℝ, volume ((fun x : ℝ => (x, t)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + a * p.2) ⁻¹' s)) = 0 := by
        intro t
        have hpre : (fun x : ℝ => (x, t)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + a * p.2) ⁻¹' s) =
            (fun x : ℝ => x + a * t) ⁻¹' s := rfl
        rw [hpre, (measurePreserving_add_right volume (a * t)).measure_preimage hs.nullMeasurableSet]
        exact hvol
      simp [hzero]
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hcomp
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
  have hinner : ∀ t : ℝ, ∫⁻ x : ℝ, ‖f (x + a * t)‖ₑ ∂volume = ∫⁻ x : ℝ, ‖f x‖ₑ ∂volume := fun t =>
    lintegral_add_right_eq_self (fun x => ‖f x‖ₑ) (a * t)
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  exact hf.2

lemma integrable_convPos {f : ℝ → ℝ} (hf : Integrable f volume) (a : ℝ) :
    Integrable (convPos a f) volume := by
  have h := integrable_prod_shift hf (-a)
  have h2 : Integrable (fun x => ∫ s, f (x + (-a) * s) ∂expLaw) volume := h.integral_prod_left
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp [convPos, sub_eq_add_neg, neg_mul]

lemma integrable_convNeg {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    Integrable (convNeg b f) volume :=
  (integrable_prod_shift hf b).integral_prod_left

lemma integral_convPos {f : ℝ → ℝ} (hf : Integrable f volume) (a : ℝ) :
    ∫ x, convPos a f x = ∫ x, f x := by
  have h : Integrable (Function.uncurry fun x s => f (x + (-a) * s)) (volume.prod expLaw) :=
    integrable_prod_shift hf (-a)
  have hswap := integral_integral_swap h
  have h1 : ∀ s : ℝ, ∫ x, f (x + (-a) * s) = ∫ x, f x := fun s =>
    integral_add_right_eq_self f ((-a) * s)
  calc ∫ x, convPos a f x
      = ∫ x, (∫ s, f (x + (-a) * s) ∂expLaw) := by simp [convPos, sub_eq_add_neg, neg_mul]
    _ = ∫ s, (∫ x, f (x + (-a) * s)) ∂expLaw := hswap
    _ = ∫ s, (∫ x, f x) ∂expLaw := by simp_rw [h1]
    _ = ∫ x, f x := by simp

lemma integral_convNeg {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    ∫ x, convNeg b f x = ∫ x, f x := by
  have h : Integrable (Function.uncurry fun x s => f (x + b * s)) (volume.prod expLaw) :=
    integrable_prod_shift hf b
  have hswap := integral_integral_swap h
  have h1 : ∀ s : ℝ, ∫ x, f (x + b * s) = ∫ x, f x := fun s =>
    integral_add_right_eq_self f (b * s)
  calc ∫ x, convNeg b f x
      = ∫ s, (∫ x, f (x + b * s)) ∂expLaw := hswap
    _ = ∫ s, (∫ x, f x) ∂expLaw := by simp_rw [h1]
    _ = ∫ x, f x := by simp

lemma integral_mul_convPos {f φ : ℝ → ℝ} (hf : Integrable f volume)
    (hφm : Measurable φ) {C : ℝ} (hφb : ∀ x, ‖φ x‖ ≤ C) (a : ℝ) :
    ∫ x, φ x * convPos a f x = ∫ y, f y * ∫ s, φ (y + a * s) ∂expLaw := by
  have hshift := integrable_prod_shift hf (-a)
  have hprod : Integrable (Function.uncurry fun x s => φ x * f (x + (-a) * s)) (volume.prod expLaw) := by
    refine Integrable.mono' (hshift.norm.const_mul (max C 0))
      ((hφm.comp measurable_fst).aestronglyMeasurable.mul hshift.aestronglyMeasurable) ?_
    refine ae_of_all _ fun p => ?_
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hφb p.1) (le_max_left _ _)) (norm_nonneg _)
  have hprod2 : Integrable (Function.uncurry fun y s => f y * φ (y + a * s)) (volume.prod expLaw) := by
    have hfst : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * (1 : ℝ)) (volume.prod expLaw) :=
      hf.norm.mul_prod (integrable_const (1 : ℝ))
    refine Integrable.mono' (hfst.const_mul (max C 0)) ?_ ?_
    · exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        ((hφm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aestronglyMeasurable)
    · refine ae_of_all _ fun p => ?_
      simp only [Function.uncurry, norm_mul, mul_one]
      rw [mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left (le_trans (hφb _) (le_max_left _ _)) (norm_nonneg (f p.1))
  calc ∫ x, φ x * convPos a f x
      = ∫ x, (∫ s, φ x * f (x + (-a) * s) ∂expLaw) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp [convPos, sub_eq_add_neg, neg_mul, integral_const_mul]
    _ = ∫ s, (∫ x, φ x * f (x + (-a) * s)) ∂expLaw := integral_integral_swap hprod
    _ = ∫ s, (∫ y, f y * φ (y + a * s)) ∂expLaw := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          rw [← integral_add_right_eq_self (fun y => φ y * f (y + (-a) * s)) (a * s)]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          have : y + a * s + -a * s = y := by ring
          rw [this, mul_comm]
    _ = ∫ y, (∫ s, f y * φ (y + a * s) ∂expLaw) := (integral_integral_swap hprod2).symm
    _ = ∫ y, f y * ∫ s, φ (y + a * s) ∂expLaw := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [integral_const_mul]

lemma integral_mul_convNeg {f φ : ℝ → ℝ} (hf : Integrable f volume)
    (hφm : Measurable φ) {C : ℝ} (hφb : ∀ x, ‖φ x‖ ≤ C) (b : ℝ) :
    ∫ x, φ x * convNeg b f x = ∫ y, f y * ∫ s, φ (y - b * s) ∂expLaw := by
  have h := integral_mul_convPos hf hφm hφb (-b)
  simpa [convPos, convNeg, sub_eq_add_neg, neg_mul] using h

lemma convPos_eq_Iic {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (x : ℝ) :
    convPos a f x = a⁻¹ * Real.exp (-x / a) * ∫ u in Set.Iic x, f u * Real.exp (u / a) := by
  rw [convPos, integral_expLaw_Ioi]
  have h1 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * f (x - a * s) =
      ∫ s in Set.Ioi (0 : ℝ), (fun t => Real.exp (-t / a) * f (x - t)) (a * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only
    have hne : a ≠ 0 := ne_of_gt ha
    have : -(a * s) / a = -s := by field_simp
    rw [this]
  rw [h1, integral_comp_mul_left_Ioi (fun t => Real.exp (-t / a) * f (x - t)) 0 ha,
    mul_zero, smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi]
  have hsub : ∫ t : ℝ, Set.indicator (Set.Ioi 0) (fun t => Real.exp (-t / a) * f (x - t)) t =
      ∫ u : ℝ, Set.indicator (Set.Iio x) (fun u => Real.exp (-(x - u) / a) * f u) u := by
    have hcomp := integral_sub_left_eq_self
      (fun t => Set.indicator (Set.Ioi 0) (fun t => Real.exp (-t / a) * f (x - t)) t) volume x
    rw [← hcomp]
    congr 1; ext u
    by_cases hu : u < x
    · have hu' : 0 < x - u := by linarith
      simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hu']
    · have hu' : ¬ (0 < x - u) := by linarith
      simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hu']
  rw [hsub, integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic]
  have hfactor : ∀ u : ℝ, Real.exp (-(x - u) / a) * f u =
      Real.exp (-x / a) * (f u * Real.exp (u / a)) := fun u => by
    have : -(x - u) / a = -x / a + u / a := by ring
    rw [this, Real.exp_add]; ring
  simp_rw [hfactor, integral_const_mul]
  ring

lemma isTP2_convPos {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : IsTP2 f) (hint : Integrable f volume) :
    IsTP2 (convPos a f) := by
  have heq : convPos a f = fun x =>
      a⁻¹ * ((∫ u in Set.Iic x, f u * Real.exp (u / a)) * Real.exp ((-1 / a) * x)) := by
    ext x
    rw [convPos_eq_Iic ha f x]
    have : -x / a = (-1 / a) * x := by ring
    rw [this]; ring
  rw [heq]
  have hf_exp : IsTP2 (fun u => f u * Real.exp (u / a)) := by
    simpa [div_eq_mul_inv, mul_comm] using hf.mul_exp (a⁻¹)
  have hint_exp : ∀ x, IntegrableOn (fun u => f u * Real.exp (u / a)) (Set.Iic x) volume := by
    intro x
    refine Integrable.mono' ((hint.integrableOn).norm.const_mul (Real.exp (x / a))) ?_ ?_
    · exact hint.integrableOn.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp (continuous_id.div_const a)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu ha.le)) (norm_nonneg _)
  exact ((hf_exp.integral_Iic hint_exp).mul_exp (-1 / a)).const_mul (inv_nonneg.mpr ha.le)

lemma isTP2_convNeg {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : IsTP2 f) (hint : Integrable f volume) :
    IsTP2 (convNeg b f) := by
  have heq : convNeg b f = fun x => convPos b (fun u => f (-u)) (-x) := by
    ext x; exact convNeg_eq_convPos_neg b f x
  rw [heq]
  exact (isTP2_convPos hb hf.neg hint.comp_neg).neg

lemma integrable_shift_neg_expLaw {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hint : Integrable f volume) (z : ℝ) :
    Integrable (fun s => f (z - a * s)) expLaw := by
  rw [integrable_expLaw_iff]
  have hcomp : IntegrableOn (fun u => f u * Real.exp (u / a)) (Set.Iic z) volume := by
    refine Integrable.mono' ((hint.integrableOn).norm.const_mul (Real.exp (z / a)))
      (hint.integrableOn.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (continuous_id.div_const a)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu ha.le)) (norm_nonneg _)
  have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun t => Real.exp (-t / a) * f (z - t))) volume := by
    have h4 : Integrable (Set.indicator (Set.Iio z) (fun u => Real.exp (-(z - u) / a) * f u)) volume := by
      rw [integrable_indicator_iff measurableSet_Iio]
      have h5 : IntegrableOn (fun u => Real.exp (-z / a) * (f u * Real.exp (u / a))) (Set.Iio z) volume :=
        (hcomp.mono_set Set.Iio_subset_Iic_self).const_mul _
      refine h5.congr_fun (fun u _ => ?_) measurableSet_Iio
      have : -(z - u) / a = -z / a + u / a := by ring
      rw [this, Real.exp_add]; ring
    have h5 := h4.comp_sub_left z
    refine h5.congr (ae_of_all _ fun t => ?_)
    by_cases ht : 0 < t
    · simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, ht, show z - t < z by linarith]
    · simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, ht, show ¬ (z - t < z) by linarith]
  have h4 := h3.comp_mul_left' (ne_of_gt ha)
  have h2 : IntegrableOn (fun s => Real.exp (-s) * f (z - a * s)) (Set.Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h4.congr (ae_of_all _ fun s => ?_)
    have hiff : 0 < a * s ↔ 0 < s := mul_pos_iff_of_pos_left ha
    by_cases hs : 0 < s
    · have hne : a ≠ 0 := ne_of_gt ha
      have hdiv : -(a * s) / a = -s := by field_simp
      simp [Set.indicator, Set.mem_Ioi, hs, hiff.mpr hs, hdiv]
    · simp [Set.indicator, Set.mem_Ioi, hs, mt hiff.mp hs]
  have h2' : IntegrableOn (fun s => expDensity s * f (z - a * s)) (Set.Ioi 0) volume :=
    h2.congr_fun (fun s hs => by simp [expDensity, le_of_lt (Set.mem_Ioi.mp hs)]) measurableSet_Ioi
  have hci : IntegrableOn (fun s => expDensity s * f (z - a * s)) (Set.Ici 0) volume :=
    h2'.congr_set_ae Ioi_ae_eq_Ici.symm
  have heq : (fun s => expDensity s * f (z - a * s)) =
      Set.indicator (Set.Ici 0) (fun s => expDensity s * f (z - a * s)) := by
    ext s; by_cases hs : 0 ≤ s <;> simp [expDensity, hs]
  rw [heq, integrable_indicator_iff measurableSet_Ici]
  exact hci

lemma integrable_shift_pos_expLaw {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hint : Integrable f volume) (z : ℝ) :
    Integrable (fun t => f (z + b * t)) expLaw := by
  have h := integrable_shift_neg_expLaw hb hint.comp_neg (-z)
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp only
  congr 1; ring

lemma lr_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : IsTP2 f)
    (hint : Integrable f volume) {x y : ℝ} (hyx : y ≤ x) :
    convNeg b f x * convPos a f y ≤ convPos a f x * convNeg b f y := by
  have hpos_int : ∀ z, Integrable (fun s => f (z - a * s)) expLaw :=
    integrable_shift_neg_expLaw ha hint
  have hneg_int : ∀ z, Integrable (fun t => f (z + b * t)) expLaw :=
    integrable_shift_pos_expLaw hb hint
  rw [convNeg, convPos, convPos, convNeg]
  rw [mul_comm (∫ t, f (x + b * t) ∂expLaw) (∫ s, f (y - a * s) ∂expLaw)]
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae ((hpos_int y).mul_const _) ((hpos_int x).mul_const _) ?_
  filter_upwards [ae_pos_expLaw] with s hs
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((hneg_int x).const_mul _) ((hneg_int y).const_mul _) ?_
  filter_upwards [ae_pos_expLaw] with t ht
  exact hf.four_point
    (by nlinarith)
    (by nlinarith)
    (by ring)

/-! ### 1D Stein Identities for alpha and beta -/

noncomputable def alphaFn (d : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - Real.exp (-x / d) else 0

noncomputable def betaFn (c : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else Real.exp (x / c)

noncomputable def uFn (d : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x / d) else 0

noncomputable def vFn (c : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then Real.exp (x / c) else 0

lemma measurable_alphaFn (d : ℝ) : Measurable (alphaFn d) :=
  Measurable.ite measurableSet_Ici
    (measurable_const.sub (Real.measurable_exp.comp (measurable_neg.div_const d)))
    measurable_const

lemma measurable_betaFn (c : ℝ) : Measurable (betaFn c) :=
  Measurable.ite measurableSet_Ici
    measurable_const
    (Real.measurable_exp.comp (measurable_id.div_const c))

lemma measurable_uFn (d : ℝ) : Measurable (uFn d) :=
  Measurable.ite measurableSet_Ici
    (Real.measurable_exp.comp (measurable_neg.div_const d))
    measurable_const

lemma measurable_vFn (c : ℝ) : Measurable (vFn c) :=
  Measurable.ite measurableSet_Iio
    (Real.measurable_exp.comp (measurable_id.div_const c))
    measurable_const

lemma norm_alphaFn_le {d : ℝ} (hd : 0 < d) (x : ℝ) : ‖alphaFn d x‖ ≤ 1 := by
  unfold alphaFn
  split_ifs with h
  · rw [Real.norm_of_nonneg]
    · linarith [Real.exp_pos (-x / d)]
    · have : -x / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      linarith [Real.exp_le_one_iff.mpr this]
  · simp

lemma norm_betaFn_le {c : ℝ} (hc : 0 < c) (x : ℝ) : ‖betaFn c x‖ ≤ 1 := by
  unfold betaFn
  split_ifs with h
  · simp
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have : x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    exact Real.exp_le_one_iff.mpr this

lemma norm_uFn_le {d : ℝ} (hd : 0 < d) (x : ℝ) : ‖uFn d x‖ ≤ 1 := by
  unfold uFn
  split_ifs with h
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have : -x / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    exact Real.exp_le_one_iff.mpr this
  · simp

lemma norm_vFn_le {c : ℝ} (hc : 0 < c) (x : ℝ) : ‖vFn c x‖ ≤ 1 := by
  unfold vFn
  split_ifs with h
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have : x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    exact Real.exp_le_one_iff.mpr this
  · simp

/-- Helper: ∫_{r}^{∞} exp(-k * s) ds = exp(-k * r) / k for k > 0. -/
lemma integral_exp_neg_mul_Ioi {k : ℝ} (hk : 0 < k) (r : ℝ) :
    ∫ s in Set.Ioi r, Real.exp (-(k * s)) = Real.exp (-(k * r)) / k := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hk) r
  have h1 : ∀ s, Real.exp ((-k) * s) = Real.exp (-(k * s)) := fun s => by congr 1; ring
  simp_rw [h1] at h
  rw [h]
  field_simp

/-- 1D Stein identity for alphaFn, positive shift:
    d * (E[alpha(y + a E)] - alpha(y)) = a * E[u(y + a E)]. -/
lemma stein_alpha_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (y : ℝ) :
    d * ((∫ s, alphaFn d (y + a * s) ∂expLaw) - alphaFn d y) =
      a * ∫ s, uFn d (y + a * s) ∂expLaw := by
  rw [integral_expLaw_Ioi, integral_expLaw_Ioi]
  set k : ℝ := 1 + a / d
  have hk : 0 < k := by positivity
  by_cases hy : 0 ≤ y
  · have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ y + a * s := fun s hs => by nlinarith [Set.mem_Ioi.mp hs]
    have hL : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * alphaFn d (y + a * s) =
        1 - Real.exp (-y / d) / k := by
      have heq : Set.EqOn (fun s => Real.exp (-s) * alphaFn d (y + a * s))
          (fun s => Real.exp (-s) - Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi 0) := by
        intro s hs
        simp only [alphaFn, hpos s hs, ↓reduceIte]
        have hexp : Real.exp (-s) * Real.exp (-(y + a * s) / d) =
            Real.exp (-y / d) * Real.exp (-(k * s)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; simp only [k]; field_simp; ring
        linarith [mul_sub (Real.exp (-s)) 1 (Real.exp (-(y + a * s) / d)), hexp]
      rw [setIntegral_congr_fun measurableSet_Ioi heq]
      have hi1 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) volume := by
        simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have hi2 : IntegrableOn (fun s : ℝ => Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi 0) volume := by
        have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0
        have h' : IntegrableOn (fun s : ℝ => Real.exp (-(k * s))) (Set.Ioi 0) volume := by
          simpa [neg_mul] using h
        exact h'.const_mul _
      rw [integral_sub hi1 hi2, integral_const_mul]
      have h1 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) = 1 := by
        simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      rw [h1, integral_exp_neg_mul_Ioi hk 0]
      simp [div_eq_mul_inv]
    have hR : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * uFn d (y + a * s) =
        Real.exp (-y / d) / k := by
      have heq : Set.EqOn (fun s => Real.exp (-s) * uFn d (y + a * s))
          (fun s => Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi 0) := by
        intro s hs
        simp only [uFn, hpos s hs, ↓reduceIte]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; simp only [k]; field_simp; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_exp_neg_mul_Ioi hk 0]
      simp [div_eq_mul_inv]
    rw [hL, hR]
    simp only [alphaFn, hy, ↓reduceIte, k]
    have hdk : d + a ≠ 0 := by linarith
    field_simp
    ring
  · push Not at hy
    set r : ℝ := -y / a
    have hr : 0 < r := div_pos (by linarith) ha
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r :=
      (Set.Ioc_union_Ioi_eq_Ioi hr.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, Set.mem_Ioi.mp hs2]
    have hzero_a : ∀ s ∈ Set.Ioc (0 : ℝ) r, ¬ (0 ≤ y + a * s) ∨ y + a * s = 0 := fun s hs => by
      have hle : y + a * s ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hs.2 ha.le
        have har : a * r = -y := mul_div_cancel₀ (-y) (ne_of_gt ha)
        linarith
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; linarith
      · right; exact heq
    have hpos_r : ∀ s ∈ Set.Ioi r, 0 ≤ y + a * s := fun s hs => by
      have := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hs) ha
      have har : a * r = -y := mul_div_cancel₀ (-y) (ne_of_gt ha)
      linarith
    have hIoc_a : ∫ s in Set.Ioc 0 r, Real.exp (-s) * alphaFn d (y + a * s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rcases hzero_a s hs with hlt | heq
      · simp [alphaFn, hlt]
      · simp [alphaFn, heq]
    have hIoc_u : ∫ s in Set.Ioc 0 r, Real.exp (-s) * uFn d (y + a * s) = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hlt : y + a * s < 0 := by
        have := mul_lt_mul_of_pos_left hs.2 ha
        have har : a * r = -y := mul_div_cancel₀ (-y) (ne_of_gt ha)
        linarith
      simp [uFn, not_le.mpr hlt]
    have hi_exp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hi_a : IntegrableOn (fun s => Real.exp (-s) * alphaFn d (y + a * s)) (Set.Ioi 0) volume := by
      refine Integrable.mono' hi_exp
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
          ((measurable_alphaFn d).comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_left (norm_alphaFn_le hd (y + a * s)) (Real.exp_pos (-s)).le
    have hi_u : IntegrableOn (fun s => Real.exp (-s) * uFn d (y + a * s)) (Set.Ioi 0) volume := by
      refine Integrable.mono' hi_exp
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
          ((measurable_uFn d).comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_left (norm_uFn_le hd (y + a * s)) (Real.exp_pos (-s)).le
    have hL : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * alphaFn d (y + a * s) =
        Real.exp (-r) - Real.exp (-r) / k := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hi_a.mono_set (Set.Ioc_subset_Ioi_self)) (hi_a.mono_set (Set.Ioi_subset_Ioi hr.le)),
        hIoc_a, zero_add]
      have heq : Set.EqOn (fun s => Real.exp (-s) * alphaFn d (y + a * s))
          (fun s => Real.exp (-s) - Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi r) := by
        intro s hs
        simp only [alphaFn, hpos_r s hs, ↓reduceIte]
        have hexp : Real.exp (-s) * Real.exp (-(y + a * s) / d) =
            Real.exp (-y / d) * Real.exp (-(k * s)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; simp only [k]; field_simp; ring
        linarith [mul_sub (Real.exp (-s)) 1 (Real.exp (-(y + a * s) / d)), hexp]
      rw [setIntegral_congr_fun measurableSet_Ioi heq]
      have hi1 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi r) volume :=
        hi_exp.mono_set (Set.Ioi_subset_Ioi hr.le)
      have hi2 : IntegrableOn (fun s : ℝ => Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi r) volume := by
        have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) r
        exact (by simpa [neg_mul] using h : IntegrableOn (fun s : ℝ => Real.exp (-(k * s))) (Set.Ioi r) volume).const_mul _
      rw [integral_sub hi1 hi2, integral_const_mul]
      have h1 : ∫ s in Set.Ioi r, Real.exp (-s) = Real.exp (-r) := by
        have := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) r
        simpa using this
      rw [h1, integral_exp_neg_mul_Ioi hk r]
      have hexpr : Real.exp (-y / d) * Real.exp (-(k * r)) = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1
        simp only [k, r]; field_simp; ring
      rw [← mul_div_assoc, hexpr]
    have hR : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * uFn d (y + a * s) =
        Real.exp (-r) / k := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hi_u.mono_set (Set.Ioc_subset_Ioi_self)) (hi_u.mono_set (Set.Ioi_subset_Ioi hr.le)),
        hIoc_u, zero_add]
      have heq : Set.EqOn (fun s => Real.exp (-s) * uFn d (y + a * s))
          (fun s => Real.exp (-y / d) * Real.exp (-(k * s))) (Set.Ioi r) := by
        intro s hs
        simp only [uFn, hpos_r s hs, ↓reduceIte]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; simp only [k]; field_simp; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_exp_neg_mul_Ioi hk r]
      have hexpr : Real.exp (-y / d) * Real.exp (-(k * r)) = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1
        simp only [k, r]; field_simp; ring
      rw [← mul_div_assoc, hexpr]
    rw [hL, hR]
    simp only [alphaFn, not_le.mpr hy, ↓reduceIte, sub_zero, k]
    have hdk : d + a ≠ 0 := by linarith
    field_simp
    ring

/-- 1D Stein identity for alphaFn, negative shift:
    d * (alpha(y) - E[alpha(y - b E)]) = b * E[u(y - b E)]. -/
lemma stein_alpha_neg {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (y : ℝ) :
    d * (alphaFn d y - ∫ s, alphaFn d (y - b * s) ∂expLaw) =
      b * ∫ s, uFn d (y - b * s) ∂expLaw := by
  rw [integral_expLaw_Ioi, integral_expLaw_Ioi]
  by_cases hy : y ≤ 0
  · have hneg : ∀ s ∈ Set.Ioi (0 : ℝ), y - b * s < 0 := fun s hs => by
      nlinarith [Set.mem_Ioi.mp hs]
    have hL : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * alphaFn d (y - b * s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by simp [alphaFn, not_le.mpr (hneg s hs)]
    have hR : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * uFn d (y - b * s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by simp [uFn, not_le.mpr (hneg s hs)]
    have ha0 : alphaFn d y = 0 := by
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp [alphaFn, not_le.mpr hlt]
      · simp [alphaFn]
    rw [hL, hR, ha0]; ring
  · push Not at hy
    set r : ℝ := y / b
    have hr : 0 < r := div_pos hy hb
    have hbr : b * r = y := mul_div_cancel₀ y (ne_of_gt hb)
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r :=
      (Set.Ioc_union_Ioi_eq_Ioi hr.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, Set.mem_Ioi.mp hs2]
    have hpos : ∀ s ∈ Set.Ioc (0 : ℝ) r, 0 ≤ y - b * s := fun s hs => by
      have := mul_le_mul_of_nonneg_left hs.2 hb.le
      linarith
    have hneg : ∀ s ∈ Set.Ioi r, y - b * s < 0 := fun s hs => by
      have := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hs) hb
      linarith
    have hi_exp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hi_a : IntegrableOn (fun s => Real.exp (-s) * alphaFn d (y - b * s)) (Set.Ioi 0) volume := by
      refine Integrable.mono' hi_exp
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
          ((measurable_alphaFn d).comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_left (norm_alphaFn_le hd (y - b * s)) (Real.exp_pos (-s)).le
    have hi_u : IntegrableOn (fun s => Real.exp (-s) * uFn d (y - b * s)) (Set.Ioi 0) volume := by
      refine Integrable.mono' hi_exp
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
          ((measurable_uFn d).comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_left (norm_uFn_le hd (y - b * s)) (Real.exp_pos (-s)).le
    have hIoi_a : ∫ s in Set.Ioi r, Real.exp (-s) * alphaFn d (y - b * s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by simp [alphaFn, not_le.mpr (hneg s hs)]
    have hIoi_u : ∫ s in Set.Ioi r, Real.exp (-s) * uFn d (y - b * s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by simp [uFn, not_le.mpr (hneg s hs)]
    rw [hsplit,
      setIntegral_union hdisj measurableSet_Ioi (hi_a.mono_set Set.Ioc_subset_Ioi_self) (hi_a.mono_set (Set.Ioi_subset_Ioi hr.le)),
      setIntegral_union hdisj measurableSet_Ioi (hi_u.mono_set Set.Ioc_subset_Ioi_self) (hi_u.mono_set (Set.Ioi_subset_Ioi hr.le)),
      hIoi_a, hIoi_u, add_zero, add_zero]
    have hL_eq : ∫ s in Set.Ioc 0 r, Real.exp (-s) * alphaFn d (y - b * s) =
        ∫ s in (0 : ℝ)..r, Real.exp (-s) * (1 - Real.exp (-(y - b * s) / d)) := by
      rw [intervalIntegral.integral_of_le hr.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [alphaFn, hpos s hs]
    have hR_eq : ∫ s in Set.Ioc 0 r, Real.exp (-s) * uFn d (y - b * s) =
        ∫ s in (0 : ℝ)..r, Real.exp (-s) * Real.exp (-(y - b * s) / d) := by
      rw [intervalIntegral.integral_of_le hr.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [uFn, hpos s hs]
    rw [hL_eq, hR_eq]
    set F : ℝ → ℝ := fun s => -d * Real.exp (-s) * (1 - Real.exp (-(y - b * s) / d))
    set F' : ℝ → ℝ := fun s =>
      d * (Real.exp (-s) * (1 - Real.exp (-(y - b * s) / d))) +
      b * (Real.exp (-s) * Real.exp (-(y - b * s) / d))
    have hderiv : ∀ s ∈ Set.uIcc 0 r, HasDerivAt F (F' s) s := by
      intro s _
      have hneg1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
      have h1 : HasDerivAt (fun t : ℝ => -d * Real.exp (-t)) (d * Real.exp (-s)) s := by
        have := (hneg1.exp).const_mul (-d)
        refine this.congr_deriv ?_
        ring
      have hlin : HasDerivAt (fun t : ℝ => -(y - b * t) / d) (b / d) s := by
        have ht1 : HasDerivAt (fun t : ℝ => b * t - y) b s := by
          have := ((hasDerivAt_id s).const_mul b).sub_const y
          simpa using this
        have ht3 : HasDerivAt (fun t : ℝ => -(y - b * t)) b s := by
          have heq : (fun t : ℝ => -(y - b * t)) = fun t : ℝ => b * t - y := by ext t; ring
          rw [heq]; exact ht1
        exact ht3.div_const d
      have h2 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(y - b * t) / d))
          (-(Real.exp (-(y - b * s) / d) * (b / d))) s := by
        simpa using (hlin.exp).const_sub 1
      have hprod := h1.mul h2
      refine hprod.congr_deriv ?_
      have hd0 : d ≠ 0 := ne_of_gt hd
      simp only [F']
      field_simp [hd0]
    have hint1 : IntervalIntegrable (fun s => Real.exp (-s) * (1 - Real.exp (-(y - b * s) / d))) volume 0 r :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (continuous_const.sub (Real.continuous_exp.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).neg.div_const d)))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s => Real.exp (-s) * Real.exp (-(y - b * s) / d)) volume 0 r :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_exp.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).neg.div_const d))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hint1.const_mul d).add (hint2.const_mul b))
    rw [intervalIntegral.integral_add (hint1.const_mul d) (hint2.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hFr : F r = 0 := by simp [F, hbr]
    have hF0 : F 0 = -d * alphaFn d y := by
      simp [F, alphaFn, hy.le]
    rw [hFr, hF0] at hftc
    linarith

/-- 1D Stein identity for betaFn, positive shift:
    c * (E[beta(y + a E)] - beta(y)) = a * E[v(y + a E)]. -/
lemma stein_beta_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    c * ((∫ s, betaFn c (y + a * s) ∂expLaw) - betaFn c y) =
      a * ∫ s, vFn c (y + a * s) ∂expLaw := by
  have h1 : ∀ z, betaFn c z = 1 - alphaFn c (-z) := fun z => by
    unfold betaFn alphaFn
    by_cases hz : 0 ≤ z
    · rcases eq_or_lt_of_le hz with rfl | hlt
      · simp
      · have : ¬ (0 ≤ -z) := by linarith
        simp [hz, this]
    · have : 0 ≤ -z := by linarith
      simp [hz, this]
  have h2 : ∀ z, z ≠ 0 → vFn c z = uFn c (-z) := fun z hz => by
    unfold vFn uFn
    by_cases h : z < 0
    · have : 0 ≤ -z := by linarith
      simp [h, this]
    · have hge : 0 < z := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz)
      have : ¬ (0 ≤ -z) := by linarith
      simp [h, this]
  have hL : ∫ s, betaFn c (y + a * s) ∂expLaw = 1 - ∫ s, alphaFn c (-y - a * s) ∂expLaw := by
    have hint : Integrable (fun s => alphaFn c (-y - a * s)) expLaw := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_alphaFn c).comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun s => norm_alphaFn_le hc _)
    have heq : (fun s => betaFn c (y + a * s)) = fun s => 1 - alphaFn c (-y - a * s) := by
      ext s; rw [h1]; congr 2; ring
    rw [heq, integral_sub (integrable_const 1) hint]
    simp
  have hR : ∫ s, vFn c (y + a * s) ∂expLaw = ∫ s, uFn c (-y - a * s) ∂expLaw := by
    refine integral_congr_ae ?_
    have hne : ∀ᵐ s ∂expLaw, y + a * s ≠ 0 := by
      have hsing : expLaw {-y / a} = 0 := by
        rw [expLaw, withDensity_apply _ (measurableSet_singleton _)]
        simp
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) hsing
      simp only [Set.mem_ofPred_eq, not_not] at hs
      simp only [Set.mem_singleton_iff]
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp; linarith
    filter_upwards [hne] with s hs
    rw [h2 (y + a * s) hs]
    congr 1; ring
  rw [hL, hR, h1 y]
  have := stein_alpha_neg ha hc (-y)
  linarith

/-- 1D Stein identity for betaFn, negative shift:
    c * (beta(y) - E[beta(y - b E)]) = b * E[v(y - b E)]. -/
lemma stein_beta_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (y : ℝ) :
    c * (betaFn c y - ∫ s, betaFn c (y - b * s) ∂expLaw) =
      b * ∫ s, vFn c (y - b * s) ∂expLaw := by
  have h1 : ∀ z, betaFn c z = 1 - alphaFn c (-z) := fun z => by
    unfold betaFn alphaFn
    by_cases hz : 0 ≤ z
    · rcases eq_or_lt_of_le hz with rfl | hlt
      · simp
      · have : ¬ (0 ≤ -z) := by linarith
        simp [hz, this]
    · have : 0 ≤ -z := by linarith
      simp [hz, this]
  have h2 : ∀ z, z ≠ 0 → vFn c z = uFn c (-z) := fun z hz => by
    unfold vFn uFn
    by_cases h : z < 0
    · have : 0 ≤ -z := by linarith
      simp [h, this]
    · have hge : 0 < z := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz)
      have : ¬ (0 ≤ -z) := by linarith
      simp [h, this]
  have hL : ∫ s, betaFn c (y - b * s) ∂expLaw = 1 - ∫ s, alphaFn c (-y + b * s) ∂expLaw := by
    have hint : Integrable (fun s => alphaFn c (-y + b * s)) expLaw := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_alphaFn c).comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun s => norm_alphaFn_le hc _)
    have heq : (fun s => betaFn c (y - b * s)) = fun s => 1 - alphaFn c (-y + b * s) := by
      ext s; rw [h1]; congr 2; ring
    rw [heq, integral_sub (integrable_const 1) hint]
    simp
  have hR : ∫ s, vFn c (y - b * s) ∂expLaw = ∫ s, uFn c (-y + b * s) ∂expLaw := by
    refine integral_congr_ae ?_
    have hne : ∀ᵐ s ∂expLaw, y - b * s ≠ 0 := by
      have hsing : expLaw {y / b} = 0 := by
        rw [expLaw, withDensity_apply _ (measurableSet_singleton _)]
        simp
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) hsing
      simp only [Set.mem_ofPred_eq, not_not] at hs
      simp only [Set.mem_singleton_iff]
      have hb0 : b ≠ 0 := ne_of_gt hb
      field_simp; linarith
    filter_upwards [hne] with s hs
    rw [h2 (y - b * s) hs]
    congr 1; ring
  rw [hL, hR, h1 y]
  have := stein_alpha_pos hb hc (-y)
  linarith

/-! ### Lemma 3: Exponential Transfer (Vlassis-Thomas Lemma 3) -/

lemma exp_transfer_algebra {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    let fp := convPos a f
    let fm := convNeg b f
    let Fp := ∫ x in Set.Ici (0 : ℝ), fp x
    let Fm := ∫ x in Set.Ici (0 : ℝ), fm x
    let Ap := ∫ x, alphaFn d x * fp x
    let Am := ∫ x, alphaFn d x * fm x
    let Bp := ∫ x, betaFn c x * fp x
    let Bm := ∫ x, betaFn c x * fm x
    let up := ∫ x, uFn d x * fp x
    let um := ∫ x, uFn d x * fm x
    let vp := ∫ x, vFn c x * fp x
    let vm := ∫ x, vFn c x * fm x
    let wp := Bp - Ap
    let wm := Bm - Am
    let tp := up / wp
    let tm := um / wm
    0 < wp ∧ 0 < wm ∧ up = Fp - Ap ∧ um = Fm - Am ∧ vp = Bp - Fp ∧ vm = Bm - Fm ∧
    wp = up + vp ∧ wm = um + vm ∧
    (1 - tm) * (Ap - Am) - (c / (c + d)) * (Fp - Fm) =
      ((a - c) / (c + d)) * wp * (tp - tm) := by
  intro fp fm Fp Fm Ap Am Bp Bm up um vp vm wp wm tp tm
  have hfp_int : Integrable fp volume := integrable_convPos hf_int a
  have hfm_int : Integrable fm volume := integrable_convNeg hf_int b
  have hfp_nn : ∀ x, 0 ≤ fp x := convPos_nonneg a hf_nonneg
  have hfm_nn : ∀ x, 0 ≤ fm x := convNeg_nonneg b hf_nonneg
  have hfp_one : ∫ x, fp x = 1 := by rw [integral_convPos hf_int a, hf_one]
  have hfm_one : ∫ x, fm x = 1 := by rw [integral_convNeg hf_int b, hf_one]
  have hbd_int : ∀ {g φ : ℝ → ℝ}, Integrable g volume → Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      Integrable (fun x => φ x * g x) volume := fun {g φ} hg hφm hφb => by
    refine Integrable.mono' hg.norm (hφm.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hφb x) (norm_nonneg (g x))
  have hup_eq : up = Fp - Ap := by
    have h1 : Integrable (fun x => alphaFn d x * fp x) volume := hbd_int hfp_int (measurable_alphaFn d) (norm_alphaFn_le hd)
    have h2 : Integrable (fun x => uFn d x * fp x) volume := hbd_int hfp_int (measurable_uFn d) (norm_uFn_le hd)
    have hsum : (fun x => alphaFn d x * fp x + uFn d x * fp x) = Set.indicator (Set.Ici 0) fp := by
      ext x; by_cases hx : 0 ≤ x <;> simp [alphaFn, uFn, hx]; ring
    have hadd := integral_add h1 h2
    rw [hsum, integral_indicator measurableSet_Ici] at hadd
    linarith
  have hum_eq : um = Fm - Am := by
    have h1 : Integrable (fun x => alphaFn d x * fm x) volume := hbd_int hfm_int (measurable_alphaFn d) (norm_alphaFn_le hd)
    have h2 : Integrable (fun x => uFn d x * fm x) volume := hbd_int hfm_int (measurable_uFn d) (norm_uFn_le hd)
    have hsum : (fun x => alphaFn d x * fm x + uFn d x * fm x) = Set.indicator (Set.Ici 0) fm := by
      ext x; by_cases hx : 0 ≤ x <;> simp [alphaFn, uFn, hx]; ring
    have hadd := integral_add h1 h2
    rw [hsum, integral_indicator measurableSet_Ici] at hadd
    linarith
  have hvp_eq : vp = Bp - Fp := by
    have h1 : Integrable (Set.indicator (Set.Ici 0) fp) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hfp_int.integrableOn
    have h2 : Integrable (fun x => vFn c x * fp x) volume := hbd_int hfp_int (measurable_vFn c) (norm_vFn_le hc)
    have hsum : (fun x => Set.indicator (Set.Ici 0) fp x + vFn c x * fp x) = fun x => betaFn c x * fp x := by
      ext x; by_cases hx : 0 ≤ x
      · simp [betaFn, vFn, hx, not_lt.mpr hx]
      · simp [betaFn, vFn, hx, not_le.mp hx]
    have hadd := integral_add h1 h2
    rw [hsum, integral_indicator measurableSet_Ici] at hadd
    linarith
  have hvm_eq : vm = Bm - Fm := by
    have h1 : Integrable (Set.indicator (Set.Ici 0) fm) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hfm_int.integrableOn
    have h2 : Integrable (fun x => vFn c x * fm x) volume := hbd_int hfm_int (measurable_vFn c) (norm_vFn_le hc)
    have hsum : (fun x => Set.indicator (Set.Ici 0) fm x + vFn c x * fm x) = fun x => betaFn c x * fm x := by
      ext x; by_cases hx : 0 ≤ x
      · simp [betaFn, vFn, hx, not_lt.mpr hx]
      · simp [betaFn, vFn, hx, not_le.mp hx]
    have hadd := integral_add h1 h2
    rw [hsum, integral_indicator measurableSet_Ici] at hadd
    linarith
  have hwp_sum : wp = up + vp := by linarith
  have hwm_sum : wm = um + vm := by linarith
  have hw_pos : ∀ {g : ℝ → ℝ}, (∀ x, 0 ≤ g x) → Integrable g volume → (∫ x, g x = 1) →
      0 < (∫ x, uFn d x * g x) + (∫ x, vFn c x * g x) := by
    intro g hg_nn hg_int hg_one
    have h1 : Integrable (fun x => uFn d x * g x) volume := hbd_int hg_int (measurable_uFn d) (norm_uFn_le hd)
    have h2 : Integrable (fun x => vFn c x * g x) volume := hbd_int hg_int (measurable_vFn c) (norm_vFn_le hc)
    rw [← integral_add h1 h2]
    set ψ : ℝ → ℝ := fun x => uFn d x + vFn c x
    have hψ_pos : ∀ x, 0 < ψ x := fun x => by
      simp only [ψ, uFn, vFn]
      by_cases hx : 0 ≤ x
      · simp [hx, not_lt.mpr hx, Real.exp_pos]
      · simp [hx, not_le.mp hx, Real.exp_pos]
    have hsum_eq : (fun x => uFn d x * g x + vFn c x * g x) = fun x => ψ x * g x := by
      ext x; simp [ψ]; ring
    rw [hsum_eq]
    have hnn : ∀ x, 0 ≤ ψ x * g x := fun x => mul_nonneg (hψ_pos x).le (hg_nn x)
    have hint_ψ : Integrable (fun x => ψ x * g x) volume := by rw [← hsum_eq]; exact h1.add h2
    by_contra hle
    push Not at hle
    have hzero : ∫ x, ψ x * g x = 0 := le_antisymm hle (integral_nonneg hnn)
    have hae : (fun x => ψ x * g x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint_ψ).mp hzero
    have hg0 : g =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply, mul_eq_zero] at hx ⊢
      exact hx.resolve_left (ne_of_gt (hψ_pos x))
    have : ∫ x, g x = 0 := by rw [integral_congr_ae hg0]; simp
    linarith
  have hwp_pos : 0 < wp := by rw [hwp_sum]; exact hw_pos hfp_nn hfp_int hfp_one
  have hwm_pos : 0 < wm := by rw [hwm_sum]; exact hw_pos hfm_nn hfm_int hfm_one
  have hi_fun : ∀ {φ : ℝ → ℝ} (c0 : ℝ), Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      Integrable (fun y => f y * ∫ s, φ (y + c0 * s) ∂expLaw) volume := fun {φ} c0 hφm hφb => by
    have hp : Integrable (fun p : ℝ × ℝ => f p.1 * φ (p.1 + c0 * p.2)) (volume.prod expLaw) := by
      refine Integrable.mono' (hf_int.norm.comp_fst (μ := volume) (ν := expLaw)) ?_ ?_
      · exact hf_int.aestronglyMeasurable.comp_fst.mul
          (hφm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg (f p.1))
    simpa [integral_const_mul] using hp.integral_prod_left
  have hflux_A : d * (Ap - Am) = a * up + b * um := by
    have hAp : Ap = ∫ y, f y * ∫ s, alphaFn d (y + a * s) ∂expLaw :=
      integral_mul_convPos hf_int (measurable_alphaFn d) (norm_alphaFn_le hd) a
    have hAm : Am = ∫ y, f y * ∫ s, alphaFn d (y - b * s) ∂expLaw :=
      integral_mul_convNeg hf_int (measurable_alphaFn d) (norm_alphaFn_le hd) b
    have hup : up = ∫ y, f y * ∫ s, uFn d (y + a * s) ∂expLaw :=
      integral_mul_convPos hf_int (measurable_uFn d) (norm_uFn_le hd) a
    have hum : um = ∫ y, f y * ∫ s, uFn d (y - b * s) ∂expLaw :=
      integral_mul_convNeg hf_int (measurable_uFn d) (norm_uFn_le hd) b
    rw [hAp, hAm, hup, hum]
    have h1 := hi_fun a (measurable_alphaFn d) (norm_alphaFn_le hd)
    have h2 : Integrable (fun y => f y * ∫ s, alphaFn d (y - b * s) ∂expLaw) volume := by
      simpa [sub_eq_add_neg, neg_mul] using hi_fun (-b) (measurable_alphaFn d) (norm_alphaFn_le hd)
    have h3 := hi_fun a (measurable_uFn d) (norm_uFn_le hd)
    have h4 : Integrable (fun y => f y * ∫ s, uFn d (y - b * s) ∂expLaw) volume := by
      simpa [sub_eq_add_neg, neg_mul] using hi_fun (-b) (measurable_uFn d) (norm_uFn_le hd)
    rw [← integral_sub h1 h2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h3.const_mul a) (h4.const_mul b)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hs1 := stein_alpha_pos ha hd y
    have hs2 := stein_alpha_neg hb hd y
    have hsum : d * ((∫ s, alphaFn d (y + a * s) ∂expLaw) - ∫ s, alphaFn d (y - b * s) ∂expLaw) =
        a * (∫ s, uFn d (y + a * s) ∂expLaw) + b * (∫ s, uFn d (y - b * s) ∂expLaw) := by
      linarith
    linear_combination f y * hsum
  have hflux_B : c * (Bp - Bm) = a * vp + b * vm := by
    have hBp : Bp = ∫ y, f y * ∫ s, betaFn c (y + a * s) ∂expLaw :=
      integral_mul_convPos hf_int (measurable_betaFn c) (norm_betaFn_le hc) a
    have hBm : Bm = ∫ y, f y * ∫ s, betaFn c (y - b * s) ∂expLaw :=
      integral_mul_convNeg hf_int (measurable_betaFn c) (norm_betaFn_le hc) b
    have hvp : vp = ∫ y, f y * ∫ s, vFn c (y + a * s) ∂expLaw :=
      integral_mul_convPos hf_int (measurable_vFn c) (norm_vFn_le hc) a
    have hvm : vm = ∫ y, f y * ∫ s, vFn c (y - b * s) ∂expLaw :=
      integral_mul_convNeg hf_int (measurable_vFn c) (norm_vFn_le hc) b
    rw [hBp, hBm, hvp, hvm]
    have h1 := hi_fun a (measurable_betaFn c) (norm_betaFn_le hc)
    have h2 : Integrable (fun y => f y * ∫ s, betaFn c (y - b * s) ∂expLaw) volume := by
      simpa [sub_eq_add_neg, neg_mul] using hi_fun (-b) (measurable_betaFn c) (norm_betaFn_le hc)
    have h3 := hi_fun a (measurable_vFn c) (norm_vFn_le hc)
    have h4 : Integrable (fun y => f y * ∫ s, vFn c (y - b * s) ∂expLaw) volume := by
      simpa [sub_eq_add_neg, neg_mul] using hi_fun (-b) (measurable_vFn c) (norm_vFn_le hc)
    rw [← integral_sub h1 h2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h3.const_mul a) (h4.const_mul b)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hs1 := stein_beta_pos ha hc y
    have hs2 := stein_beta_neg hb hc y
    have hsum : c * ((∫ s, betaFn c (y + a * s) ∂expLaw) - ∫ s, betaFn c (y - b * s) ∂expLaw) =
        a * (∫ s, vFn c (y + a * s) ∂expLaw) + b * (∫ s, vFn c (y - b * s) ∂expLaw) := by
      linarith
    linear_combination f y * hsum
  refine ⟨hwp_pos, hwm_pos, hup_eq, hum_eq, hvp_eq, hvm_eq, hwp_sum, hwm_sum, ?_⟩
  have hcd : c + d ≠ 0 := by linarith
  have hwp0 : wp ≠ 0 := ne_of_gt hwp_pos
  have hwm0 : wm ≠ 0 := ne_of_gt hwm_pos
  have hcomb1 : (c + d) * (Ap - Am) = (a - c) * wp + (b + c) * wm := by
    linear_combination hflux_A + hflux_B - a * hwp_sum - b * hwm_sum
  have hcomb2 : c * (Fp - Fm) = (a - c) * vp + (b + c) * vm := by
    linear_combination hflux_B + c * hvp_eq - c * hvm_eq
  simp only [tp, tm]
  field_simp [hcd, hwp0, hwm0]
  linear_combination (wm - um) * hcomb1 - wm * hcomb2 +
    (a - c) * wm * hwp_sum + (b + c) * wm * hwm_sum

lemma exp_transfer_monge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {f : ℝ → ℝ} (hf_tp2 : IsTP2 f) (hf_int : Integrable f volume) :
    let fp := convPos a f
    let fm := convNeg b f
    let up := ∫ x, uFn d x * fp x
    let um := ∫ x, uFn d x * fm x
    let vp := ∫ x, vFn c x * fp x
    let vm := ∫ x, vFn c x * fm x
    um * vp ≤ up * vm := by
  intro fp fm up um vp vm
  have hfp_int : Integrable fp volume := integrable_convPos hf_int a
  have hfm_int : Integrable fm volume := integrable_convNeg hf_int b
  have hbd_int : ∀ {g φ : ℝ → ℝ}, Integrable g volume → Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      Integrable (fun x => φ x * g x) volume := fun {g φ} hg hφm hφb => by
    refine Integrable.mono' hg.norm (hφm.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hφb x) (norm_nonneg (g x))
  have hup_i : Integrable (fun x => uFn d x * fp x) volume := hbd_int hfp_int (measurable_uFn d) (norm_uFn_le hd)
  have hum_i : Integrable (fun x => uFn d x * fm x) volume := hbd_int hfm_int (measurable_uFn d) (norm_uFn_le hd)
  have hvp_i : Integrable (fun y => vFn c y * fp y) volume := hbd_int hfp_int (measurable_vFn c) (norm_vFn_le hc)
  have hvm_i : Integrable (fun y => vFn c y * fm y) volume := hbd_int hfm_int (measurable_vFn c) (norm_vFn_le hc)
  change (∫ x, uFn d x * fm x) * (∫ y, vFn c y * fp y) ≤
    (∫ x, uFn d x * fp x) * (∫ y, vFn c y * fm y)
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_mono (hum_i.mul_const _) (hup_i.mul_const _) fun x => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hvp_i.const_mul _) (hvm_i.const_mul _) fun y => ?_
  by_cases hx : 0 ≤ x
  · by_cases hy : y < 0
    · have hlr := lr_ineq ha hb hf_tp2 hf_int (by linarith : y ≤ x)
      have hpos : 0 ≤ uFn d x * vFn c y := by
        simp only [uFn, vFn, hx, hy, ↓reduceIte]
        positivity
      calc uFn d x * fm x * (vFn c y * fp y)
          = (uFn d x * vFn c y) * (fm x * fp y) := by ring
        _ ≤ (uFn d x * vFn c y) * (fp x * fm y) := mul_le_mul_of_nonneg_left hlr hpos
        _ = uFn d x * fp x * (vFn c y * fm y) := by ring
    · simp [vFn, hy]
  · simp [uFn, hx]

/-! ### Linear Combinations of i.i.d. Exponentials (`linProb` and `HasExpDensity`) -/

noncomputable def linProb {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  (expProd m {e : Fin m → ℝ | 0 ≤ ∑ j : Fin m, w j * e j}).toReal

def HasExpDensity {m : ℕ} (w : Fin m → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
  ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
    ∫ e, φ (∑ j : Fin m, w j * e j) ∂expProd m = ∫ x, φ x * f x

lemma measurable_linSum {m : ℕ} (w : Fin m → ℝ) :
    Measurable (fun e : Fin m → ℝ => ∑ j : Fin m, w j * e j) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

lemma linProb_eq_integral {m : ℕ} (w : Fin m → ℝ) :
    linProb w = ∫ e, Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) (∑ j : Fin m, w j * e j) ∂expProd m := by
  unfold linProb
  have hset : {e : Fin m → ℝ | 0 ≤ ∑ j : Fin m, w j * e j} =
      (fun e : Fin m → ℝ => ∑ j : Fin m, w j * e j) ⁻¹' Set.Ici 0 := rfl
  have hms : MeasurableSet {e : Fin m → ℝ | 0 ≤ ∑ j : Fin m, w j * e j} :=
    measurableSet_Ici.preimage (measurable_linSum w)
  have hind : (fun e : Fin m → ℝ => Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) (∑ j : Fin m, w j * e j)) =
      Set.indicator {e : Fin m → ℝ | 0 ≤ ∑ j : Fin m, w j * e j} (fun _ => (1 : ℝ)) := by
    ext e; by_cases h : 0 ≤ ∑ j : Fin m, w j * e j <;> simp [Set.indicator, h]
  rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one, Measure.real]

def insNth {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (e' : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i s e'

lemma expProd_integral_peel {m : ℕ} (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → ℝ) :
    ∫ e, F e ∂expProd (m + 1) =
      ∫ p : ℝ × (Fin m → ℝ), F (insNth i p.1 p.2) ∂(expLaw.prod (expProd m)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
      (expProd (m + 1)) (expLaw.prod (expProd m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expLaw) i
  have hinv := hmp.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
  rw [← hinv.integral_comp']
  rfl

lemma expProd_integral_peel_swap {m : ℕ} (i : Fin (m + 1)) {F : (Fin (m + 1) → ℝ) → ℝ}
    (hFm : Measurable F) {C : ℝ} (hFb : ∀ e, ‖F e‖ ≤ C) :
    ∫ e, F e ∂expProd (m + 1) =
      ∫ e' : Fin m → ℝ, (∫ s : ℝ, F (insNth i s e') ∂expLaw) ∂expProd m := by
  rw [expProd_integral_peel i F]
  have hint : Integrable (Function.uncurry fun s (e' : Fin m → ℝ) => F (insNth i s e'))
      (expLaw.prod (expProd m)) := by
    have hcomp : Measurable (fun p : ℝ × (Fin m → ℝ) => insNth i p.1 p.2) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurable
    refine Integrable.mono' (integrable_const (max C 0))
      (hFm.comp hcomp).aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    exact le_trans (hFb _) (le_max_left _ _)
  exact integral_prod_symm _ hint

lemma linProb_update_neg {m : ℕ} {w : Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hf : HasExpDensity w f) {k : Fin (m + 1)} (hwk : w k = 0) {d : ℝ} (hd : 0 < d) :
    linProb (Function.update w k (-d)) = ∫ x, alphaFn d x * f x := by
  rw [linProb_eq_integral]
  set φ0 : ℝ → ℝ := Set.indicator (Set.Ici 0) (fun _ => (1 : ℝ))
  have hφ0m : Measurable φ0 := measurable_const.indicator measurableSet_Ici
  have hφ0b : ∀ x, ‖φ0 x‖ ≤ 1 := fun x => by
    by_cases h : 0 ≤ x <;> simp [φ0, h]
  have hFm : Measurable (fun e : Fin (m + 1) → ℝ => φ0 (∑ j, Function.update w k (-d) j * e j)) :=
    hφ0m.comp (measurable_linSum _)
  rw [expProd_integral_peel_swap k hFm (fun e => hφ0b _)]
  have hinner : ∀ e' : Fin m → ℝ,
      (∫ s : ℝ, φ0 (∑ j, Function.update w k (-d) j * insNth k s e' j) ∂expLaw) =
        alphaFn d (∑ j : Fin m, w (k.succAbove j) * e' j) := by
    intro e'
    set y : ℝ := ∑ j : Fin m, w (k.succAbove j) * e' j
    have hsum : ∀ s : ℝ, ∑ j, Function.update w k (-d) j * insNth k s e' j = y - d * s := by
      intro s
      rw [Fin.sum_univ_succAbove _ k]
      simp only [insNth, Function.update_self, Fin.insertNth_apply_same, neg_mul]
      have hrest : ∑ j : Fin m, Function.update w k (-d) (k.succAbove j) *
          Fin.insertNth (α := fun _ => ℝ) k s e' (k.succAbove j) = y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.update_of_ne (Fin.succAbove_ne k j), Fin.insertNth_apply_succAbove]
      rw [hrest]; ring
    simp_rw [hsum]
    have hind : (fun s : ℝ => φ0 (y - d * s)) = Set.indicator {s : ℝ | 0 ≤ y - d * s} (fun _ => (1 : ℝ)) := by
      ext s
      by_cases h : 0 ≤ y - d * s
      · simp only [φ0, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, h, ↓reduceIte]
      · simp only [φ0, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, h, ↓reduceIte]
    have hms : MeasurableSet {s : ℝ | 0 ≤ y - d * s} :=
      measurableSet_Ici.preimage (measurable_const.sub (measurable_const.mul measurable_id))
    rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one, Measure.real]
    by_cases hy : 0 ≤ y
    · have hset : {s : ℝ | 0 ≤ y - d * s} = Set.Iic (y / d) := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
        rw [le_div_iff₀ hd]; constructor <;> intro h <;> linarith
      rw [hset]
      have hmeas := prob_compl_eq_one_sub (μ := expLaw) (s := Set.Ioi (y / d)) measurableSet_Ioi
      have hset2 : (Set.Ioi (y / d))ᶜ = Set.Iic (y / d) := Set.compl_Ioi
      rw [hset2, expLaw_Ioi_of_nonneg (div_nonneg hy hd.le)] at hmeas
      rw [hmeas, ENNReal.toReal_sub_of_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
          have := div_nonneg hy hd.le; linarith))) ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le, alphaFn, hy, ↓reduceIte]
      have : -(y / d) = -y / d := by ring
      rw [this]
    · have hsub : {s : ℝ | 0 ≤ y - d * s} ⊆ Set.Iic 0 := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs
        simp only [Set.mem_Iic]
        by_contra hpos
        push Not at hpos
        nlinarith
      have h0 : expLaw {s : ℝ | 0 ≤ y - d * s} = 0 :=
        measure_mono_null hsub expLaw_Iic_zero
      rw [h0]
      simp [alphaFn, hy]
  simp_rw [hinner]
  have hpeel := expProd_integral_peel_swap k ((measurable_alphaFn d).comp (measurable_linSum w))
    (fun e => norm_alphaFn_le hd _)
  dsimp only [Function.comp_apply] at hpeel
  have hEq : ∫ e, alphaFn d (∑ j : Fin (m + 1), w j * e j) ∂expProd (m + 1) =
      ∫ e' : Fin m → ℝ, alphaFn d (∑ j : Fin m, w (k.succAbove j) * e' j) ∂expProd m := by
    rw [hpeel]
    refine integral_congr_ae (ae_of_all _ fun e' => ?_)
    have hconst : ∀ s : ℝ, ∑ j : Fin (m + 1), w j * insNth k s e' j =
        ∑ j : Fin m, w (k.succAbove j) * e' j := fun s => by
      rw [Fin.sum_univ_succAbove _ k, hwk, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold insNth; rw [Fin.insertNth_apply_succAbove]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [← hEq]
  exact hf.2.2.2 (alphaFn d) (measurable_alphaFn d) ⟨1, norm_alphaFn_le hd⟩

lemma linProb_update_pos {m : ℕ} {w : Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hf : HasExpDensity w f) {k : Fin (m + 1)} (hwk : w k = 0) {c : ℝ} (hc : 0 < c) :
    linProb (Function.update w k c) = ∫ x, betaFn c x * f x := by
  rw [linProb_eq_integral]
  set φ0 : ℝ → ℝ := Set.indicator (Set.Ici 0) (fun _ => (1 : ℝ))
  have hφ0m : Measurable φ0 := measurable_const.indicator measurableSet_Ici
  have hφ0b : ∀ x, ‖φ0 x‖ ≤ 1 := fun x => by
    by_cases h : 0 ≤ x <;> simp [φ0, h]
  have hFm : Measurable (fun e : Fin (m + 1) → ℝ => φ0 (∑ j, Function.update w k c j * e j)) :=
    hφ0m.comp (measurable_linSum _)
  rw [expProd_integral_peel_swap k hFm (fun e => hφ0b _)]
  have hinner : ∀ e' : Fin m → ℝ,
      (∫ s : ℝ, φ0 (∑ j, Function.update w k c j * insNth k s e' j) ∂expLaw) =
        betaFn c (∑ j : Fin m, w (k.succAbove j) * e' j) := by
    intro e'
    set y : ℝ := ∑ j : Fin m, w (k.succAbove j) * e' j
    have hsum : ∀ s : ℝ, ∑ j, Function.update w k c j * insNth k s e' j = y + c * s := by
      intro s
      rw [Fin.sum_univ_succAbove _ k]
      simp only [insNth, Function.update_self, Fin.insertNth_apply_same]
      have hrest : ∑ j : Fin m, Function.update w k c (k.succAbove j) *
          Fin.insertNth (α := fun _ => ℝ) k s e' (k.succAbove j) = y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.update_of_ne (Fin.succAbove_ne k j), Fin.insertNth_apply_succAbove]
      rw [hrest]; ring
    simp_rw [hsum]
    have hind : (fun s : ℝ => φ0 (y + c * s)) = Set.indicator {s : ℝ | 0 ≤ y + c * s} (fun _ => (1 : ℝ)) := by
      ext s; by_cases h : 0 ≤ y + c * s <;> simp [φ0, Set.indicator, h]
    have hms : MeasurableSet {s : ℝ | 0 ≤ y + c * s} :=
      measurableSet_Ici.preimage (measurable_const.add (measurable_const.mul measurable_id))
    rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one, Measure.real]
    by_cases hy : 0 ≤ y
    · have hsup : Set.Ioi (0 : ℝ) ⊆ {s : ℝ | 0 ≤ y + c * s} := fun s hs => by
        simp only [Set.mem_ofPred_eq]
        nlinarith [Set.mem_Ioi.mp hs]
      have h1 : expLaw (Set.Ioi 0) = 1 := by
        rw [expLaw_Ioi_of_nonneg le_rfl]; simp
      have hge : 1 ≤ expLaw {s : ℝ | 0 ≤ y + c * s} := by
        rw [← h1]; exact measure_mono hsup
      have hle : expLaw {s : ℝ | 0 ≤ y + c * s} ≤ 1 := prob_le_one
      have heq1 : expLaw {s : ℝ | 0 ≤ y + c * s} = 1 := le_antisymm hle hge
      simp [heq1, betaFn, hy]
    · push Not at hy
      have hset : {s : ℝ | 0 ≤ y + c * s} = Set.Ici (-y / c) := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
        rw [div_le_iff₀ hc]; constructor <;> intro h <;> linarith
      rw [hset, expLaw_Ici_of_nonneg (div_nonneg (by linarith) hc.le)]
      simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, betaFn, not_le.mpr hy, ↓reduceIte]
      congr 1; ring
  simp_rw [hinner]
  have hpeel := expProd_integral_peel_swap k ((measurable_betaFn c).comp (measurable_linSum w))
    (fun e => norm_betaFn_le hc _)
  dsimp only [Function.comp_apply] at hpeel
  have hEq : ∫ e, betaFn c (∑ j : Fin (m + 1), w j * e j) ∂expProd (m + 1) =
      ∫ e' : Fin m → ℝ, betaFn c (∑ j : Fin m, w (k.succAbove j) * e' j) ∂expProd m := by
    rw [hpeel]
    refine integral_congr_ae (ae_of_all _ fun e' => ?_)
    have hconst : ∀ s : ℝ, ∑ j : Fin (m + 1), w j * insNth k s e' j =
        ∑ j : Fin m, w (k.succAbove j) * e' j := fun s => by
      rw [Fin.sum_univ_succAbove _ k, hwk, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold insNth; rw [Fin.insertNth_apply_succAbove]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [← hEq]
  exact hf.2.2.2 (betaFn c) (measurable_betaFn c) ⟨1, norm_betaFn_le hc⟩

lemma linProb_eq_Ici {m : ℕ} {w : Fin m → ℝ} {f : ℝ → ℝ} (hf : HasExpDensity w f) :
    linProb w = ∫ x in Set.Ici (0 : ℝ), f x := by
  rw [linProb_eq_integral]
  set φ0 : ℝ → ℝ := Set.indicator (Set.Ici 0) (fun _ => (1 : ℝ))
  have hφ0m : Measurable φ0 := measurable_const.indicator measurableSet_Ici
  have hφ0b : ∀ x, ‖φ0 x‖ ≤ 1 := fun x => by
    by_cases h : 0 ≤ x <;> simp [φ0, h]
  rw [hf.2.2.2 φ0 hφ0m ⟨1, hφ0b⟩, ← integral_indicator measurableSet_Ici]
  congr 1; ext x
  by_cases h : 0 ≤ x <;> simp [φ0, Set.indicator, h]

lemma hasExpDensity_update_pos {m : ℕ} {w : Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hf : HasExpDensity w f) {i : Fin (m + 1)} (hwi : w i = 0) {a : ℝ} (_ha : 0 < a) :
    HasExpDensity (Function.update w i a) (convPos a f) := by
  refine ⟨convPos_nonneg a hf.1, integrable_convPos hf.2.1 a, by rw [integral_convPos hf.2.1 a, hf.2.2.1], ?_⟩
  intro φ hφm ⟨C, hφb⟩
  have hFm : Measurable (fun e : Fin (m + 1) → ℝ => φ (∑ j, Function.update w i a j * e j)) :=
    hφm.comp (measurable_linSum _)
  rw [expProd_integral_peel_swap i hFm (fun e => hφb _)]
  have hsum : ∀ (e' : Fin m → ℝ) (s : ℝ),
      ∑ j, Function.update w i a j * insNth i s e' j =
        (∑ j : Fin m, w (i.succAbove j) * e' j) + a * s := fun e' s => by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [insNth, Function.update_self, Fin.insertNth_apply_same]
    have hrest : ∑ j : Fin m, Function.update w i a (i.succAbove j) *
        Fin.insertNth (α := fun _ => ℝ) i s e' (i.succAbove j) =
        ∑ j : Fin m, w (i.succAbove j) * e' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.update_of_ne (Fin.succAbove_ne i j), Fin.insertNth_apply_succAbove]
    rw [hrest]; ring
  simp_rw [hsum]
  set ψ : ℝ → ℝ := fun y => ∫ s, φ (y + a * s) ∂expLaw
  have hψm : Measurable ψ := by
    have h2 : Measurable (Function.uncurry fun y s => φ (y + a * s)) :=
      hφm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right.measurable
  have hψb : ∀ y, ‖ψ y‖ ≤ max C 0 := fun y => by
    calc ‖∫ s, φ (y + a * s) ∂expLaw‖
        ≤ ∫ s, ‖φ (y + a * s)‖ ∂expLaw := norm_integral_le_integral_norm _
      _ ≤ ∫ _s, max C 0 ∂expLaw := by
          refine integral_mono ?_ (integrable_const _) (fun s => le_trans (hφb _) (le_max_left _ _))
          exact Integrable.mono' (integrable_const (max C 0))
            (hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).norm.aestronglyMeasurable
            (ae_of_all _ fun s => by rw [norm_norm]; exact le_trans (hφb _) (le_max_left _ _))
      _ = max C 0 := by simp
  have hpeel := expProd_integral_peel_swap i (hψm.comp (measurable_linSum w)) (fun e => hψb _)
  dsimp only [Function.comp_apply] at hpeel
  have hEq : ∫ e, ψ (∑ j : Fin (m + 1), w j * e j) ∂expProd (m + 1) =
      ∫ e' : Fin m → ℝ, ψ (∑ j : Fin m, w (i.succAbove j) * e' j) ∂expProd m := by
    rw [hpeel]
    refine integral_congr_ae (ae_of_all _ fun e' => ?_)
    have hconst : ∀ s : ℝ, ∑ j : Fin (m + 1), w j * insNth i s e' j =
        ∑ j : Fin m, w (i.succAbove j) * e' j := fun s => by
      rw [Fin.sum_univ_succAbove _ i, hwi, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold insNth; rw [Fin.insertNth_apply_succAbove]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [← hEq, hf.2.2.2 ψ hψm ⟨max C 0, hψb⟩]
  have hswap := integral_mul_convPos hf.2.1 hφm hφb a
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ψ, mul_comm]

lemma hasExpDensity_update_neg {m : ℕ} {w : Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hf : HasExpDensity w f) {i : Fin (m + 1)} (hwi : w i = 0) {b : ℝ} (_hb : 0 < b) :
    HasExpDensity (Function.update w i (-b)) (convNeg b f) := by
  refine ⟨convNeg_nonneg b hf.1, integrable_convNeg hf.2.1 b, by rw [integral_convNeg hf.2.1 b, hf.2.2.1], ?_⟩
  intro φ hφm ⟨C, hφb⟩
  have hFm : Measurable (fun e : Fin (m + 1) → ℝ => φ (∑ j, Function.update w i (-b) j * e j)) :=
    hφm.comp (measurable_linSum _)
  rw [expProd_integral_peel_swap i hFm (fun e => hφb _)]
  have hsum : ∀ (e' : Fin m → ℝ) (s : ℝ),
      ∑ j, Function.update w i (-b) j * insNth i s e' j =
        (∑ j : Fin m, w (i.succAbove j) * e' j) - b * s := fun e' s => by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [insNth, Function.update_self, Fin.insertNth_apply_same]
    have hrest : ∑ j : Fin m, Function.update w i (-b) (i.succAbove j) *
        Fin.insertNth (α := fun _ => ℝ) i s e' (i.succAbove j) =
        ∑ j : Fin m, w (i.succAbove j) * e' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.update_of_ne (Fin.succAbove_ne i j), Fin.insertNth_apply_succAbove]
    rw [hrest]; ring
  simp_rw [hsum]
  set ψ : ℝ → ℝ := fun y => ∫ s, φ (y - b * s) ∂expLaw
  have hψm : Measurable ψ := by
    have h2 : Measurable (Function.uncurry fun y s => φ (y - b * s)) :=
      hφm.comp (measurable_fst.sub (measurable_const.mul measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right.measurable
  have hψb : ∀ y, ‖ψ y‖ ≤ max C 0 := fun y => by
    calc ‖∫ s, φ (y - b * s) ∂expLaw‖
        ≤ ∫ s, ‖φ (y - b * s)‖ ∂expLaw := norm_integral_le_integral_norm _
      _ ≤ ∫ _s, max C 0 ∂expLaw := by
          refine integral_mono ?_ (integrable_const _) (fun s => le_trans (hφb _) (le_max_left _ _))
          exact Integrable.mono' (integrable_const (max C 0))
            (hφm.comp (measurable_const.sub (measurable_const.mul measurable_id))).norm.aestronglyMeasurable
            (ae_of_all _ fun s => by rw [norm_norm]; exact le_trans (hφb _) (le_max_left _ _))
      _ = max C 0 := by simp
  have hpeel := expProd_integral_peel_swap i (hψm.comp (measurable_linSum w)) (fun e => hψb _)
  dsimp only [Function.comp_apply] at hpeel
  have hEq : ∫ e, ψ (∑ j : Fin (m + 1), w j * e j) ∂expProd (m + 1) =
      ∫ e' : Fin m → ℝ, ψ (∑ j : Fin m, w (i.succAbove j) * e' j) ∂expProd m := by
    rw [hpeel]
    refine integral_congr_ae (ae_of_all _ fun e' => ?_)
    have hconst : ∀ s : ℝ, ∑ j : Fin (m + 1), w j * insNth i s e' j =
        ∑ j : Fin m, w (i.succAbove j) * e' j := fun s => by
      rw [Fin.sum_univ_succAbove _ i, hwi, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold insNth; rw [Fin.insertNth_apply_succAbove]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [← hEq, hf.2.2.2 ψ hψm ⟨max C 0, hψb⟩]
  have hswap := integral_mul_convNeg hf.2.1 hφm hφb b
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ψ, mul_comm]

lemma hasExpDensity_single {m : ℕ} (i : Fin (m + 1)) {c : ℝ} (hc : c ≠ 0) :
    ∃ f : ℝ → ℝ, IsTP2 f ∧ HasExpDensity (Function.update (0 : Fin (m + 1) → ℝ) i c) f := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · set b : ℝ := -c
    have hb : 0 < b := by linarith
    set f : ℝ → ℝ := fun x => b⁻¹ * expDensity (-x / b)
    refine ⟨f, ?_, ?_⟩
    · have hf1 : IsTP2 (fun x => expDensity (-x / b)) := by
        refine ⟨fun _ => expDensity_nonneg _, fun x y Δ hxy hΔ => ?_⟩
        have h1 := isTP2_expDensity.2 (-y / b) (-x / b) (Δ / b)
          (div_le_div_of_nonneg_right (by linarith) hb.le) (div_nonneg hΔ hb.le)
        have e1 : -y / b - Δ / b = -(y + Δ) / b := by ring
        have e2 : -x / b + Δ / b = -(x - Δ) / b := by ring
        rw [e1, e2] at h1
        linarith [mul_comm (expDensity (-(x - Δ) / b)) (expDensity (-(y + Δ) / b)),
          mul_comm (expDensity (-x / b)) (expDensity (-y / b))]
      exact hf1.const_mul (inv_nonneg.mpr hb.le)
    · have hint : Integrable f volume := by
        have h1 : Integrable (fun x => expDensity (x / (-b))) volume :=
          integrable_expDensity.comp_div (by linarith)
        have heq : f = fun x => b⁻¹ * expDensity (x / (-b)) := by
          ext x; simp only [f, div_neg, neg_div]
        rw [heq]; exact h1.const_mul _
      have hone : ∫ x, f x = 1 := by
        have heq : f = fun x => b⁻¹ * expDensity ((-b⁻¹) * x) := by
          ext x; simp only [f]; congr 2; ring
        rw [heq, integral_const_mul, Measure.integral_comp_mul_left expDensity (-b⁻¹)]
        simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos hb, inv_inv, integral_expDensity]
        have hb0 : b ≠ 0 := ne_of_gt hb
        field_simp [hb0]
      refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hb.le) (expDensity_nonneg _), hint, hone, ?_⟩
      intro φ hφm ⟨C, hφb⟩
      rw [expProd_integral_peel i]
      have hsum : ∀ p : ℝ × (Fin m → ℝ),
          ∑ j, Function.update (0 : Fin (m + 1) → ℝ) i c j * insNth i p.1 p.2 j = c * p.1 := fun p => by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [insNth, Function.update_self, Fin.insertNth_apply_same]
        have hzero : ∑ j : Fin m, Function.update (0 : Fin (m + 1) → ℝ) i c (i.succAbove j) *
            Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 (i.succAbove j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Function.update_of_ne (Fin.succAbove_ne i j)]; simp
        rw [hzero, add_zero]
      rw [show (∫ p : ℝ × (Fin m → ℝ), φ (∑ j, Function.update (0 : Fin (m + 1) → ℝ) i c j * insNth i p.1 p.2 j) ∂expLaw.prod (expProd m)) =
          ∫ p : ℝ × (Fin m → ℝ), φ (c * p.1) ∂expLaw.prod (expProd m) from
        integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [hsum p])]
      have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => φ (c * p.1))
          (expLaw.prod (expProd m)) := by
        refine Integrable.mono' (integrable_const (max C 0))
          (hφm.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable ?_
        exact ae_of_all _ fun p => le_trans (hφb _) (le_max_left _ _)
      rw [integral_prod (fun p : ℝ × (Fin m → ℝ) => φ (c * p.1)) hprod_int]
      simp only [integral_const, probReal_univ, one_smul, integral_expLaw]
      have hcomp := Measure.integral_comp_mul_left (fun x => φ x * f x) c
      have hscale : ∀ s : ℝ, expDensity s * φ (c * s) = |c| * (φ (c * s) * f (c * s)) := fun s => by
        have hc0 : c ≠ 0 := hc
        have habs : |c| = b := by simp [b, abs_of_neg hneg]
        have harg : -(c * s) / b = s := by simp only [b]; field_simp [hc0]
        rw [habs]
        dsimp only [f]
        rw [harg]
        have hb0 : b ≠ 0 := ne_of_gt hb
        field_simp [hb0]
      simp_rw [hscale, integral_const_mul]
      rw [hcomp, smul_eq_mul, abs_inv]
      have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hc
      field_simp [hc0]
  · set a : ℝ := c
    have ha : 0 < a := hpos
    set f : ℝ → ℝ := fun x => a⁻¹ * expDensity (x / a)
    refine ⟨f, ?_, ?_⟩
    · have hf1 : IsTP2 (fun x => expDensity (x / a)) := by
        refine ⟨fun _ => expDensity_nonneg _, fun x y Δ hxy hΔ => ?_⟩
        have h1 := isTP2_expDensity.2 (x / a) (y / a) (Δ / a)
          (div_le_div_of_nonneg_right hxy ha.le) (div_nonneg hΔ ha.le)
        have e1 : x / a - Δ / a = (x - Δ) / a := by ring
        have e2 : y / a + Δ / a = (y + Δ) / a := by ring
        rw [e1, e2] at h1
        exact h1
      exact hf1.const_mul (inv_nonneg.mpr ha.le)
    · have hint : Integrable f volume :=
        (integrable_expDensity.comp_div (ne_of_gt ha)).const_mul _
      have hone : ∫ x, f x = 1 := by
        have heq : f = fun x => a⁻¹ * expDensity (a⁻¹ * x) := by
          ext x; simp only [f]; congr 2; ring
        rw [heq, integral_const_mul, Measure.integral_comp_mul_left expDensity a⁻¹]
        simp only [smul_eq_mul, abs_inv, abs_of_pos ha, inv_inv, integral_expDensity]
        have ha0 : a ≠ 0 := ne_of_gt ha
        field_simp [ha0]
      refine ⟨fun x => mul_nonneg (inv_nonneg.mpr ha.le) (expDensity_nonneg _), hint, hone, ?_⟩
      intro φ hφm ⟨C, hφb⟩
      rw [expProd_integral_peel i]
      have hsum : ∀ p : ℝ × (Fin m → ℝ),
          ∑ j, Function.update (0 : Fin (m + 1) → ℝ) i c j * insNth i p.1 p.2 j = c * p.1 := fun p => by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [insNth, Function.update_self, Fin.insertNth_apply_same]
        have hzero : ∑ j : Fin m, Function.update (0 : Fin (m + 1) → ℝ) i c (i.succAbove j) *
            Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 (i.succAbove j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Function.update_of_ne (Fin.succAbove_ne i j)]; simp
        rw [hzero, add_zero]
      rw [show (∫ p : ℝ × (Fin m → ℝ), φ (∑ j, Function.update (0 : Fin (m + 1) → ℝ) i c j * insNth i p.1 p.2 j) ∂expLaw.prod (expProd m)) =
          ∫ p : ℝ × (Fin m → ℝ), φ (c * p.1) ∂expLaw.prod (expProd m) from
        integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [hsum p])]
      have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => φ (c * p.1))
          (expLaw.prod (expProd m)) := by
        refine Integrable.mono' (integrable_const (max C 0))
          (hφm.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable ?_
        exact ae_of_all _ fun p => le_trans (hφb _) (le_max_left _ _)
      rw [integral_prod (fun p : ℝ × (Fin m → ℝ) => φ (c * p.1)) hprod_int]
      simp only [integral_const, probReal_univ, one_smul, integral_expLaw]
      have hcomp := Measure.integral_comp_mul_left (fun x => φ x * f x) c
      have hscale : ∀ s : ℝ, expDensity s * φ (c * s) = |c| * (φ (c * s) * f (c * s)) := fun s => by
        have hc0 : c ≠ 0 := hc
        have habs : |c| = a := abs_of_pos ha
        have harg : (c * s) / a = s := by simp only [a]; field_simp [hc0]
        rw [habs]
        dsimp only [f]
        rw [harg]
        have ha0 : a ≠ 0 := ne_of_gt ha
        field_simp [ha0]
      simp_rw [hscale, integral_const_mul]
      rw [hcomp, smul_eq_mul, abs_inv]
      have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hc
      field_simp [hc0]

lemma exists_isTP2_hasExpDensity {m : ℕ} (w : Fin (m + 1) → ℝ) (hne : ∃ j, w j ≠ 0) :
    ∃ f : ℝ → ℝ, IsTP2 f ∧ HasExpDensity w f := by
  suffices ∀ r : ℕ, ∀ w : Fin (m + 1) → ℝ,
      (Finset.univ.filter (fun j => w j ≠ 0)).card = r + 1 →
      ∃ f : ℝ → ℝ, IsTP2 f ∧ HasExpDensity w f by
    obtain ⟨j, hj⟩ := hne
    have hpos : 0 < (Finset.univ.filter (fun j => w j ≠ 0)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    exact this r w hr
  intro r
  induction r with
  | zero =>
    intro w hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hwi : w i ≠ 0 := by
      have : i ∈ Finset.univ.filter (fun j => w j ≠ 0) := by rw [hi]; simp
      exact (Finset.mem_filter.mp this).2
    have hweq : w = Function.update (0 : Fin (m + 1) → ℝ) i (w i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp only [Pi.zero_apply]
        by_contra hnz
        have hmem : j ∈ Finset.univ.filter (fun k => w k ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
        rw [hi, Finset.mem_singleton] at hmem
        exact hj hmem
    rw [hweq]
    exact hasExpDensity_single i hwi
  | succ r ih =>
    intro w hcard
    have hne' : (Finset.univ.filter (fun j => w j ≠ 0)).Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    obtain ⟨i, hi⟩ := hne'
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    set w0 : Fin (m + 1) → ℝ := Function.update w i 0
    have hfilter : Finset.univ.filter (fun j => w0 j ≠ 0) =
        (Finset.univ.filter (fun j => w j ≠ 0)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, w0]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hcard0 : (Finset.univ.filter (fun j => w0 j ≠ 0)).card = r + 1 := by
      rw [hfilter, Finset.card_erase_of_mem hi, hcard]; omega
    obtain ⟨f0, hf0_tp2, hf0_dens⟩ := ih w0 hcard0
    have hw0i : w0 i = 0 := Function.update_self i 0 w
    have hweq : w = Function.update w0 i (w i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [w0, Function.update_of_ne hj]
    rw [hweq]
    rcases lt_or_gt_of_ne hwi with hneg | hpos
    · have hneg' : -w i > 0 := by linarith
      have heq : Function.update w0 i (w i) = Function.update w0 i (-(-w i)) := by simp
      rw [heq]
      exact ⟨convNeg (-w i) f0, isTP2_convNeg hneg' hf0_tp2 hf0_dens.2.1,
        hasExpDensity_update_neg hf0_dens hw0i hneg'⟩
    · exact ⟨convPos (w i) f0, isTP2_convPos hpos hf0_tp2 hf0_dens.2.1,
        hasExpDensity_update_pos hf0_dens hw0i hpos⟩

/-! ### Part 2: Two-Point Systems, Chain Domination, and Two-Point Validity (Vlassis-Thomas Sections 2-3) -/

section TwoPoint

def weightVec {n : ℕ} (γ β : Fin n → ℝ) (I S : Finset (Fin n)) (s0 : ℝ) : Fin (n + 1) → ℝ :=
  fun j => Fin.cases s0 (fun i => if i ∈ I then (if i ∈ S then -β i else γ i) else 0) j

noncomputable def K_at {n : ℕ} (γ β : Fin n → ℝ) (I S : Finset (Fin n)) : ℝ :=
  linProb (weightVec γ β I S 1)

lemma ae_pos_expProd (m : ℕ) : ∀ᵐ e : Fin m → ℝ ∂expProd m, ∀ j : Fin m, 0 < e j := by
  rw [ae_all_iff]
  intro j
  have hmp : MeasurePreserving (Function.eval j) (expProd m) expLaw :=
    measurePreserving_eval (fun _ : Fin m => expLaw) j
  have h0 : expProd m {e : Fin m → ℝ | ¬ 0 < e j} = 0 := by
    have hpre : {e : Fin m → ℝ | ¬ 0 < e j} = (Function.eval j) ⁻¹' Set.Iic 0 := by
      ext e; simp
    rw [hpre, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
    exact expLaw_Iic_zero
  rw [ae_iff]
  exact h0

lemma expProd_pos_compl_zero (m : ℕ) :
    expProd m ({e : Fin m → ℝ | ∀ j : Fin m, 0 < e j}ᶜ) = 0 := by
  have h := ae_iff.mp (ae_pos_expProd m)
  exact h

lemma linProb_mono {m : ℕ} {w₁ w₂ : Fin m → ℝ} (hle : ∀ j, w₁ j ≤ w₂ j) :
    linProb w₁ ≤ linProb w₂ := by
  unfold linProb
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hsub : {e : Fin m → ℝ | 0 ≤ ∑ j, w₁ j * e j} ∩ {e : Fin m → ℝ | ∀ j, 0 < e j} ⊆
      {e : Fin m → ℝ | 0 ≤ ∑ j, w₂ j * e j} := by
    intro e ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    refine le_trans h1 (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (hle j) (h2 j).le
  have hcompl := expProd_pos_compl_zero m
  have heq : expProd m {e : Fin m → ℝ | 0 ≤ ∑ j, w₁ j * e j} =
      expProd m ({e : Fin m → ℝ | 0 ≤ ∑ j, w₁ j * e j} ∩ {e : Fin m → ℝ | ∀ j, 0 < e j}) := by
    symm
    refine measure_eq_measure_of_null_sdiff Set.inter_subset_left ?_
    refine measure_mono_null (fun e he => ?_) hcompl
    exact fun hpos => he.2 ⟨he.1, hpos⟩
  rw [heq]
  exact measure_mono hsub

lemma linProb_nonneg {m : ℕ} (w : Fin m → ℝ) : 0 ≤ linProb w :=
  ENNReal.toReal_nonneg

lemma linProb_le_one {m : ℕ} (w : Fin m → ℝ) : linProb w ≤ 1 := by
  unfold linProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma linProb_eq_one_of_nonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    linProb w = 1 := by
  unfold linProb
  have hsub : {e : Fin m → ℝ | ∀ j, 0 < e j} ⊆ {e : Fin m → ℝ | 0 ≤ ∑ j, w j * e j} := by
    intro e he
    simp only [Set.mem_ofPred_eq] at he ⊢
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (he j).le
  have h1 : expProd m {e : Fin m → ℝ | ∀ j, 0 < e j} = 1 := by
    have hcompl := expProd_pos_compl_zero m
    have hm : MeasurableSet {e : Fin m → ℝ | ∀ j, 0 < e j} := by
      have : {e : Fin m → ℝ | ∀ j, 0 < e j} = ⋂ j : Fin m, (Function.eval j) ⁻¹' Set.Ioi 0 := by
        ext e; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
    have hpc := prob_compl_eq_one_sub (μ := expProd m) hm
    rw [hcompl] at hpc
    have hle : expProd m {e : Fin m → ℝ | ∀ j, 0 < e j} ≤ 1 := prob_le_one
    have hge : 1 ≤ expProd m {e : Fin m → ℝ | ∀ j, 0 < e j} := tsub_eq_zero_iff_le.mp hpc.symm
    exact le_antisymm hle hge
  have hge : 1 ≤ expProd m {e : Fin m → ℝ | 0 ≤ ∑ j, w j * e j} := by
    rw [← h1]; exact measure_mono hsub
  have heq : expProd m {e : Fin m → ℝ | 0 ≤ ∑ j, w j * e j} = 1 :=
    le_antisymm prob_le_one hge
  simp [heq]

lemma linProb_eq_zero_of_neg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, w j ≤ 0)
    {j₀ : Fin m} (hj₀ : w j₀ < 0) :
    linProb w = 0 := by
  unfold linProb
  have hsub : {e : Fin m → ℝ | 0 ≤ ∑ j, w j * e j} ⊆ ({e : Fin m → ℝ | ∀ j, 0 < e j}ᶜ) := by
    intro e he hgt
    simp only [Set.mem_ofPred_eq] at he hgt
    have hsum_neg : ∑ j, w j * e j < 0 := by
      have hlt : w j₀ * e j₀ < 0 := mul_neg_of_neg_of_pos hj₀ (hgt j₀)
      have hrest : ∑ j ∈ Finset.univ.erase j₀, w j * e j ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hw j) (hgt j).le
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => w j * e j) (Finset.mem_univ j₀)
      linarith
    linarith
  have hcompl := expProd_pos_compl_zero m
  have h0 : expProd m {e : Fin m → ℝ | 0 ≤ ∑ j, w j * e j} = 0 :=
    measure_mono_null hsub hcompl
  simp [h0]

lemma K_at_anti {n : ℕ} {γ β : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hβ : ∀ i, 0 ≤ β i)
    {I S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    K_at γ β I S₂ ≤ K_at γ β I S₁ := by
  refine linProb_mono fun j => ?_
  refine Fin.cases (by simp [weightVec]) (fun i => ?_) j
  simp only [weightVec, Fin.cases_succ]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    by_cases h1 : i ∈ S₁
    · simp [h1, hsub h1]
    · by_cases h2 : i ∈ S₂
      · simp only [h1, h2, ↓reduceIte]; linarith [hγ i, hβ i]
      · simp [h1, h2]
  · simp [hi]

lemma K_at_empty {n : ℕ} {γ β : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) (I : Finset (Fin n)) :
    K_at γ β I ∅ = 1 := by
  refine linProb_eq_one_of_nonneg fun j => ?_
  refine Fin.cases (by simp [weightVec]) (fun i => ?_) j
  simp only [weightVec, Fin.cases_succ, Finset.notMem_empty, ↓reduceIte]
  split_ifs
  · exact hγ i
  · exact le_rfl

lemma K_at_singleton {n : ℕ} {γ β : Fin n → ℝ} {k : Fin n} (hd : 0 < β k) :
    K_at γ β {k} {k} = 1 / (1 + β k) := by
  set d := β k
  have hbase : weightVec γ β ∅ ∅ 1 = Function.update (0 : Fin (n + 1) → ℝ) 0 1 := by
    ext j
    refine Fin.cases (by simp [weightVec]) (fun i => ?_) j
    simp [weightVec]
  have hupd : weightVec γ β {k} {k} 1 = Function.update (weightVec γ β ∅ ∅ 1) k.succ (-d) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [weightVec, Function.update_of_ne (Fin.succ_ne_zero k).symm]
    · by_cases hi : i = k
      · subst hi; simp [weightVec, d]
      · simp [weightVec, hi]
  have hdens : HasExpDensity (weightVec γ β ∅ ∅ 1) expDensity := by
    rw [hbase]
    refine ⟨expDensity_nonneg, integrable_expDensity, integral_expDensity, ?_⟩
    intro φ hφm ⟨C, hφb⟩
    rw [expProd_integral_peel 0]
    have hsum : ∀ p : ℝ × (Fin n → ℝ),
        ∑ j, Function.update (0 : Fin (n + 1) → ℝ) 0 1 j * insNth 0 p.1 p.2 j = p.1 := fun p => by
      rw [Fin.sum_univ_succAbove _ 0]
      simp only [insNth, Function.update_self, Fin.insertNth_apply_same, one_mul]
      have hzero : ∑ j : Fin n, Function.update (0 : Fin (n + 1) → ℝ) 0 1 ((0 : Fin (n + 1)).succAbove j) *
          Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 ((0 : Fin (n + 1)).succAbove j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Function.update_of_ne (Fin.succAbove_ne 0 j)]; simp
      rw [hzero, add_zero]
    simp_rw [hsum]
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => φ p.1) (expLaw.prod (expProd n)) := by
      refine Integrable.mono' (integrable_const (max C 0))
        (hφm.comp measurable_fst).aestronglyMeasurable ?_
      exact ae_of_all _ fun p => le_trans (hφb _) (le_max_left _ _)
    rw [integral_prod (fun p : ℝ × (Fin n → ℝ) => φ p.1) hprod_int]
    simp only [integral_const, probReal_univ, one_smul, integral_expLaw]
    refine integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hwk : weightVec γ β ∅ ∅ 1 k.succ = 0 := by simp [weightVec]
  rw [K_at, hupd, linProb_update_neg hdens hwk hd]
  have heq : (fun x : ℝ => alphaFn d x * expDensity x) =
      Set.indicator (Set.Ici 0) (fun x => Real.exp (-x) - Real.exp (-((1 + d⁻¹) * x))) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [alphaFn, expDensity, Set.indicator, Set.mem_Ici, hx, ↓reduceIte]
      have h1 : Real.exp (-x / d) * Real.exp (-x) = Real.exp (-((1 + d⁻¹) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [sub_mul 1 (Real.exp (-x / d)) (Real.exp (-x)), h1]
    · simp [alphaFn, expDensity, hx]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hk : 0 < 1 + d⁻¹ := by positivity
  have hi1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hi2 : IntegrableOn (fun x : ℝ => Real.exp (-((1 + d⁻¹) * x))) (Set.Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; congr 1; ring
  rw [integral_sub hi1 hi2]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  rw [h1, integral_exp_neg_mul_Ioi hk 0]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hd1 : 1 + d ≠ 0 := by linarith
  field_simp [hd0, hd1]
  ring

/-! ### Chains and Local Insertion (Lemma 4) -/

def chainState {n : ℕ} (L : List (Fin n)) (j : ℕ) : Finset (Fin n) :=
  (L.take j).toFinset

noncomputable def chainK {n : ℕ} (γ β : Fin n → ℝ) (L : List (Fin n)) (j : ℕ) : ℝ :=
  if j ≤ L.length then K_at γ β L.toFinset (chainState L j) else 0

noncomputable def chainMass {n : ℕ} (γ β : Fin n → ℝ) (L : List (Fin n)) (j : ℕ) : ℝ :=
  chainK γ β L j - chainK γ β L (j + 1)

noncomputable def chainExp {n : ℕ} (γ β : Fin n → ℝ) (L : List (Fin n))
    (g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (L.length + 1), chainMass γ β L j * g (chainState L j)

def insList {n : ℕ} (L : List (Fin n)) (J : ℕ) (k : Fin n) : List (Fin n) :=
  L.take J ++ k :: L.drop J

lemma insList_length {n : ℕ} (L : List (Fin n)) {J : ℕ} (hJ : J ≤ L.length) (k : Fin n) :
    (insList L J k).length = L.length + 1 := by
  simp [insList, Nat.min_eq_left hJ]
  omega

lemma insList_toFinset {n : ℕ} (L : List (Fin n)) (J : ℕ) (k : Fin n) :
    (insList L J k).toFinset = insert k L.toFinset := by
  ext x
  simp only [insList, List.toFinset_append, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert, List.mem_toFinset]
  have hsplit : x ∈ L ↔ x ∈ L.take J ∨ x ∈ L.drop J := by
    rw [← List.mem_append, List.take_append_drop]
  tauto

lemma insList_nodup {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) (J : ℕ) {k : Fin n} (hk : k ∉ L) :
    (insList L J k).Nodup := by
  have hsplit : L = L.take J ++ L.drop J := (List.take_append_drop J L).symm
  rw [hsplit] at hnd hk
  rw [List.nodup_append] at hnd
  rw [List.mem_append, not_or] at hk
  rw [insList, List.nodup_append]
  refine ⟨hnd.1, List.nodup_cons.mpr ⟨hk.2, hnd.2.1⟩, fun a ha b hb => ?_⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact fun h => hk.1 (h ▸ ha)
  · exact hnd.2.2 a ha b hb

lemma chainState_insList_le {n : ℕ} (L : List (Fin n)) {J j : ℕ}
    (hJ : J ≤ L.length) (hj : j ≤ J) (k : Fin n) :
    chainState (insList L J k) j = chainState L j := by
  unfold chainState insList
  rw [List.take_append_of_le_length]
  · rw [List.take_take, Nat.min_eq_left hj]
  · simp [Nat.min_eq_left hJ]; omega

lemma chainState_insList_gt {n : ℕ} (L : List (Fin n)) {J j : ℕ}
    (hJ : J ≤ L.length) (hj : J ≤ j) (k : Fin n) :
    chainState (insList L J k) (j + 1) = insert k (chainState L j) := by
  unfold chainState insList
  have hlen : (L.take J).length = J := by simp [Nat.min_eq_left hJ]
  have htake : (L.take J ++ k :: L.drop J).take (j + 1) =
      L.take J ++ k :: (L.drop J).take (j - J) := by
    rw [List.take_append, hlen]
    have h1 : (L.take J).take (j + 1) = L.take J := List.take_of_length_le (by rw [hlen]; omega)
    rw [h1]
    have hsub : j + 1 - J = (j - J) + 1 := by omega
    rw [hsub, List.take_succ_cons]
  rw [htake]
  ext x
  simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
    List.mem_toFinset]
  have heq : L.take J ++ (L.drop J).take (j - J) = L.take j := by
    have h1 : (L.take j).take J = L.take J := by rw [List.take_take, Nat.min_eq_left hj]
    have h2 : (L.take j).drop J = (L.drop J).take (j - J) := by rw [List.drop_take]
    rw [← h1, ← h2, List.take_append_drop]
  have hmem : x ∈ L.take j ↔ x ∈ L.take J ∨ x ∈ (L.drop J).take (j - J) := by
    rw [← heq, List.mem_append]
  tauto

lemma chainState_take_succ {n : ℕ} (L : List (Fin n)) {j : ℕ} (hj : j < L.length) :
    chainState L (j + 1) = insert (L[j]'hj) (chainState L j) := by
  unfold chainState
  ext x
  simp only [List.mem_toFinset, Finset.mem_insert]
  rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton, or_comm]

lemma chainState_mem_take_lt {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) {j : ℕ} (hj : j < L.length) :
    L[j]'hj ∉ chainState L j := by
  unfold chainState
  simp only [List.mem_toFinset]
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  have hiL : i < L.length := lt_of_lt_of_le (by simp at hi; exact hi.1) (by omega)
  have hlt : i < j := by simp at hi; exact hi.1
  have hget : L[i]'hiL = L[j]'hj := by
    rw [List.getElem_take] at heq; exact heq
  have := (List.Nodup.getElem_inj_iff hnd).mp hget
  omega

/-- Local insertion lemma (Vlassis-Thomas Lemma 4): inserting variable k into chain L
    at some position J ≤ L.length does not decrease the expectation of an increasing payoff g. -/
lemma local_insertion {n : ℕ} {γ β : Fin n → ℝ} {L : List (Fin n)} (hnd : L.Nodup)
    {k : Fin n} (hk : k ∉ L) (hγk_pos : 0 < γ k) (hγk_le : γ k ≤ 1) (hβk_pos : 0 < β k)
    (hγL : ∀ i ∈ L, γ k ≤ γ i) (hβL : ∀ i ∈ L, 0 < β i)
    {g : Finset (Fin n) → ℝ} (hg : ∀ A B, A ⊆ B → g A ≤ g B) :
    let m := L.length
    let c := γ k
    let d := β k
    let p := c / (c + d)
    ∃ J ≤ m,
      ∑ j ∈ Finset.range (m + 1),
        chainMass γ β L j * ((1 - p) * g (chainState L j) + p * g (insert k (chainState L j))) ≤
      chainExp γ β (insList L J k) g := by
  intro m c d p
  have hcd_pos : 0 < c + d := by positivity
  have hγL_nn : ∀ i ∈ L, 0 ≤ γ i := fun i hi => le_trans hγk_pos.le (hγL i hi)
  have hβL_nn : ∀ i ∈ L, 0 ≤ β i := fun i hi => (hβL i hi).le
  -- Base case m = 0 (L = [])
  by_cases hm0 : m = 0
  · have hLnil : L = [] := List.eq_nil_of_length_eq_zero hm0
    subst hLnil
    refine ⟨0, le_rfl, ?_⟩
    have hK0 : K_at γ β ∅ ∅ = 1 := by
      refine linProb_eq_one_of_nonneg fun j => ?_
      refine Fin.cases (by simp [weightVec]) (fun i => by simp [weightVec]) j
    have hK1 : K_at γ β {k} ∅ = 1 := by
      refine linProb_eq_one_of_nonneg fun j => ?_
      refine Fin.cases (by simp [weightVec]) (fun i => ?_) j
      simp only [weightVec, Fin.cases_succ, Finset.mem_singleton, Finset.notMem_empty, ↓reduceIte]
      split_ifs with h
      · subst h; exact hγk_pos.le
      · exact le_rfl
    have hKk : K_at γ β {k} {k} = 1 / (1 + d) := K_at_singleton hβk_pos
    simp only [m, List.length_nil, Nat.zero_add, Finset.sum_range_one, chainExp, insList,
      List.take_nil, List.drop_nil, List.nil_append, List.length_singleton,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chainMass, chainK, chainState,
      List.take_zero, List.take_succ_cons, List.toFinset_nil, List.toFinset_cons, insert_empty_eq]
    simp only [le_refl, ↓reduceIte, show ¬ (1 ≤ 0) by omega, show (0 : ℕ) ≤ 1 by omega,
      Nat.one_le_ofNat, show ¬ (2 ≤ 1) by omega, sub_zero, hK0, hK1, hKk]
    have hg01 : g ∅ ≤ g {k} := hg ∅ {k} (Finset.empty_subset _)
    have hdiff : 1 / (1 + d) - p = d * (1 - c) / ((1 + d) * (c + d)) := by
      simp only [p]
      have h1d : 1 + d ≠ 0 := by linarith
      have hcd : c + d ≠ 0 := ne_of_gt hcd_pos
      field_simp [h1d, hcd]; ring
    have hge : 0 ≤ 1 / (1 + d) - p := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg hβk_pos.le (by linarith)) (by positivity)
    nlinarith
  · -- Inductive case m ≥ 1 (L ≠ [])
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    set I : Finset (Fin n) := L.toFinset
    have hkI : k ∉ I := by simpa [I] using hk
    -- Weight vector w j for 0 ≤ j ≤ m + 1 (j = m + 1 is the sentinel)
    let w : ℕ → Fin (n + 1) → ℝ := fun j =>
      if j ≤ m then weightVec γ β I (chainState L j) 1
      else weightVec γ β I I (-1)
    let F : ℕ → ℝ := fun j => linProb (w j)
    let A : ℕ → ℝ := fun j => linProb (Function.update (w j) k.succ (-d))
    let B : ℕ → ℝ := fun j => linProb (Function.update (w j) k.succ c)
    let u : ℕ → ℝ := fun j => F j - A j
    let wv : ℕ → ℝ := fun j => B j - A j
    let θ : ℕ → ℝ := fun j => u j / wv j
    -- Basic identifications for j ≤ m
    have hwk_zero : ∀ j, w j k.succ = 0 := fun j => by
      simp only [w]
      split_ifs <;> simp [weightVec, hkI]
    have hF_eq : ∀ j, F j = chainK γ β L j := fun j => by
      simp only [F, w, chainK, K_at, I, m]
      by_cases hj : j ≤ L.length
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        refine linProb_eq_zero_of_neg (j₀ := 0) (fun r => ?_) (by simp [weightVec])
        refine Fin.cases (by simp [weightVec]) (fun i => ?_) r
        simp only [weightVec, Fin.cases_succ]
        split_ifs with hi
        · exact neg_nonpos.mpr (hβL_nn i (List.mem_toFinset.mp hi))
        · exact le_rfl
    have hA_eq : ∀ j, j ≤ m → A j = K_at γ β (insert k I) (insert k (chainState L j)) := fun j hj => by
      simp only [A, K_at, w, hj, ↓reduceIte]
      congr 1; ext r
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [weightVec, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      · by_cases hik : i = k
        · subst hik; simp [weightVec, d]
        · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_injective _ h)
          simp [weightVec, Function.update_of_ne hne, hik]
    have hB_eq : ∀ j, j ≤ m → B j = K_at γ β (insert k I) (chainState L j) := fun j hj => by
      simp only [B, K_at, w, hj, ↓reduceIte]
      congr 1; ext r
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [weightVec, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      · by_cases hik : i = k
        · subst i
          have hkC : k ∉ chainState L j := fun h => hk (List.mem_of_mem_take (List.mem_toFinset.mp h))
          simp [weightVec, hkC, c]
        · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_injective _ h)
          simp [weightVec, Function.update_of_ne hne, hik]
    have hF_sent : F (m + 1) = 0 := by
      rw [hF_eq]; simp [chainK, m]
    have hA_sent : A (m + 1) = 0 := by
      simp only [A, w, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
      refine linProb_eq_zero_of_neg (j₀ := 0) (fun r => ?_) ?_
      · refine Fin.cases ?_ (fun i => ?_) r
        · simp [weightVec, Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · by_cases hik : i = k
          · subst hik; simp [d]; linarith
          · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_injective _ h)
            simp only [Function.update_of_ne hne, weightVec, Fin.cases_succ]
            split_ifs with hi
            · exact neg_nonpos.mpr (hβL_nn i (List.mem_toFinset.mp hi))
            · exact le_rfl
      · simp [weightVec, Function.update_of_ne (Fin.succ_ne_zero k).symm]
    -- Key edge properties for every j ∈ {0, ..., m}
    have hedge : ∀ j ≤ m,
        0 < wv j ∧ 0 < wv (j + 1) ∧ θ (j + 1) ≤ θ j ∧
        0 ≤ (1 - θ (j + 1)) * (A j - A (j + 1)) - p * (F j - F (j + 1)) := by
      intro j hj
      by_cases hjm : j < m
      · -- Interior edge j < m: flips variable i = L[j] from +γ i to -β i
        set i : Fin n := L[j]'hjm
        have hiL : i ∈ L := List.getElem_mem hjm
        have hiI : i ∈ I := List.mem_toFinset.mpr hiL
        have hik : i ≠ k := fun h => hk (h ▸ hiL)
        have ha : 0 < γ i := lt_of_lt_of_le hγk_pos (hγL i hiL)
        have hb : 0 < β i := hβL i hiL
        have hac : c ≤ γ i := hγL i hiL
        have hi_not : i ∉ chainState L j := chainState_mem_take_lt hnd hjm
        set w0 : Fin (n + 1) → ℝ := Function.update (w j) i.succ 0
        have hw0_nz : ∃ r, w0 r ≠ 0 := ⟨0, by
          simp [w0, Function.update_of_ne (Fin.succ_ne_zero i).symm, w, hj, weightVec]⟩
        obtain ⟨f, hf_tp2, hf_dens⟩ := exists_isTP2_hasExpDensity w0 hw0_nz
        have hw0i : w0 i.succ = 0 := Function.update_self _ _ _
        have hwj_eq : w j = Function.update w0 i.succ (γ i) := by
          ext r
          by_cases hr : r = i.succ
          · subst hr; simp [w, hj, weightVec, hiI, hi_not]
          · simp [w0, Function.update_of_ne hr]
        have hwj1_eq : w (j + 1) = Function.update w0 i.succ (-β i) := by
          ext r
          by_cases hr : r = i.succ
          · subst hr
            have hi_in : i ∈ chainState L (j + 1) := by
              rw [chainState_take_succ L hjm]; exact Finset.mem_insert_self _ _
            simp [w, show j + 1 ≤ m by omega, weightVec, hiI, hi_in]
          · simp only [w0, Function.update_of_ne hr, w, hj, show j + 1 ≤ m by omega, ↓reduceIte]
            cases r using Fin.cases with
            | zero => simp [weightVec]
            | succ s =>
              have hsi : s ≠ L[j]'hjm := fun h => hr (by simp [i, h])
              simp only [weightVec, Fin.cases_succ, chainState_take_succ L hjm,
                Finset.mem_insert, hsi, false_or]
        have hdp : HasExpDensity (w j) (convPos (γ i) f) := by
          rw [hwj_eq]; exact hasExpDensity_update_pos hf_dens hw0i ha
        have hdm : HasExpDensity (w (j + 1)) (convNeg (β i) f) := by
          rw [hwj1_eq]; exact hasExpDensity_update_neg hf_dens hw0i hb
        have hFj : F j = ∫ x in Set.Ici (0 : ℝ), convPos (γ i) f x := linProb_eq_Ici hdp
        have hFj1 : F (j + 1) = ∫ x in Set.Ici (0 : ℝ), convNeg (β i) f x := linProb_eq_Ici hdm
        have hAj : A j = ∫ x, alphaFn d x * convPos (γ i) f x :=
          linProb_update_neg hdp (hwk_zero j) hβk_pos
        have hAj1 : A (j + 1) = ∫ x, alphaFn d x * convNeg (β i) f x :=
          linProb_update_neg hdm (hwk_zero (j + 1)) hβk_pos
        have hBj : B j = ∫ x, betaFn c x * convPos (γ i) f x :=
          linProb_update_pos hdp (hwk_zero j) hγk_pos
        have hBj1 : B (j + 1) = ∫ x, betaFn c x * convNeg (β i) f x :=
          linProb_update_pos hdm (hwk_zero (j + 1)) hγk_pos
        have halg := exp_transfer_algebra ha hb hγk_pos hβk_pos hf_dens.1 hf_dens.2.1 hf_dens.2.2.1
        have hmon := exp_transfer_monge ha hb hγk_pos hβk_pos hf_tp2 hf_dens.2.1
        dsimp only at halg hmon
        rcases halg with ⟨hwp_pos, hwm_pos, hup_eq, hum_eq, hvp_eq, hvm_eq, hwp_sum, hwm_sum, hident⟩
        have hwvj : wv j = (∫ x, betaFn c x * convPos (γ i) f x) - (∫ x, alphaFn d x * convPos (γ i) f x) := by
          simp only [wv, hBj, hAj]
        have hwvj1 : wv (j + 1) = (∫ x, betaFn c x * convNeg (β i) f x) - (∫ x, alphaFn d x * convNeg (β i) f x) := by
          simp only [wv, hBj1, hAj1]
        have huj : u j = ∫ x, uFn d x * convPos (γ i) f x := by
          simp only [u, hFj, hAj]; exact hup_eq.symm
        have huj1 : u (j + 1) = ∫ x, uFn d x * convNeg (β i) f x := by
          simp only [u, hFj1, hAj1]; exact hum_eq.symm
        have hθ_le : θ (j + 1) ≤ θ j := by
          simp only [θ, huj, huj1, hwvj, hwvj1]
          rw [div_le_div_iff₀ hwm_pos hwp_pos]
          rw [hwp_sum, hwm_sum]
          nlinarith [hmon]
        have hη_eq : (1 - θ (j + 1)) * (A j - A (j + 1)) - p * (F j - F (j + 1)) =
            ((γ i - c) / (c + d)) * wv j * (θ j - θ (j + 1)) := by
          simp only [θ, huj, huj1, hwvj, hwvj1, hAj, hAj1, hFj, hFj1, p]
          exact hident
        refine ⟨by rw [hwvj]; exact hwp_pos, by rw [hwvj1]; exact hwm_pos, hθ_le, ?_⟩
        rw [hη_eq]
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hcd_pos.le)
          (by rw [hwvj]; exact hwp_pos.le)) (by linarith)
      · -- Terminal edge j = m: flips E_0 from +1 to -1
        have hjm_eq : j = m := le_antisymm hj (not_lt.mp hjm)
        subst hjm_eq
        have hCm : chainState L m = I := by simp [chainState, m, I]
        set w0 : Fin (n + 1) → ℝ := Function.update (w m) 0 0
        have hw0_nz : ∃ r, w0 r ≠ 0 := by
          set i0 : Fin n := L[0]'hm_pos
          have hi0I : i0 ∈ I := List.mem_toFinset.mpr (List.getElem_mem hm_pos)
          refine ⟨i0.succ, ?_⟩
          simp only [w0, Function.update_of_ne (Fin.succ_ne_zero i0), w, le_refl, ↓reduceIte,
            weightVec, Fin.cases_succ, hCm, hi0I]
          linarith [hβL i0 (List.getElem_mem hm_pos)]
        obtain ⟨f, _hf_tp2, hf_dens⟩ := exists_isTP2_hasExpDensity w0 hw0_nz
        have hw00 : w0 0 = 0 := Function.update_self _ _ _
        have hwm_eq : w m = Function.update w0 0 1 := by
          ext r
          by_cases hr : r = 0
          · subst hr; simp [w, weightVec]
          · simp [w0, Function.update_of_ne hr]
        have hwm1_eq : w (m + 1) = Function.update w0 0 (-1) := by
          ext r
          by_cases hr : r = 0
          · subst hr; simp [w, weightVec]
          · simp only [w0, Function.update_of_ne hr, w, le_refl, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
            cases r using Fin.cases with
            | zero => exact absurd rfl hr
            | succ s => simp [weightVec, hCm]
        have hdp : HasExpDensity (w m) (convPos 1 f) := by
          rw [hwm_eq]; exact hasExpDensity_update_pos hf_dens hw00 zero_lt_one
        have hdm : HasExpDensity (w (m + 1)) (convNeg 1 f) := by
          rw [hwm1_eq]; exact hasExpDensity_update_neg hf_dens hw00 zero_lt_one
        have hFm : F m = ∫ x in Set.Ici (0 : ℝ), convPos 1 f x := linProb_eq_Ici hdp
        have hFm1 : F (m + 1) = ∫ x in Set.Ici (0 : ℝ), convNeg 1 f x := linProb_eq_Ici hdm
        have hAm : A m = ∫ x, alphaFn d x * convPos 1 f x :=
          linProb_update_neg hdp (hwk_zero m) hβk_pos
        have hAm1 : A (m + 1) = ∫ x, alphaFn d x * convNeg 1 f x :=
          linProb_update_neg hdm (hwk_zero (m + 1)) hβk_pos
        have hBm : B m = ∫ x, betaFn c x * convPos 1 f x :=
          linProb_update_pos hdp (hwk_zero m) hγk_pos
        have hBm1 : B (m + 1) = ∫ x, betaFn c x * convNeg 1 f x :=
          linProb_update_pos hdm (hwk_zero (m + 1)) hγk_pos
        have halg := exp_transfer_algebra zero_lt_one zero_lt_one hγk_pos hβk_pos
          hf_dens.1 hf_dens.2.1 hf_dens.2.2.1
        dsimp only at halg
        rcases halg with ⟨hwp_pos, hwm_pos, hup_eq, hum_eq, _hvp_eq, _hvm_eq, _hwp_sum, _hwm_sum, hident⟩
        have hwvm : wv m = (∫ x, betaFn c x * convPos 1 f x) - (∫ x, alphaFn d x * convPos 1 f x) := by
          simp only [wv, hBm, hAm]
        have hwvm1 : wv (m + 1) = (∫ x, betaFn c x * convNeg 1 f x) - (∫ x, alphaFn d x * convNeg 1 f x) := by
          simp only [wv, hBm1, hAm1]
        have hum : u m = ∫ x, uFn d x * convPos 1 f x := by
          simp only [u, hFm, hAm]; linarith
        have hum1 : u (m + 1) = ∫ x, uFn d x * convNeg 1 f x := by
          simp only [u, hFm1, hAm1]; linarith
        have hθ_sent : θ (m + 1) = 0 := by
          simp [θ, u, hF_sent, hA_sent]
        have hum_nn : 0 ≤ u m := by
          rw [hum]
          refine integral_nonneg fun x => mul_nonneg ?_ (convPos_nonneg 1 hf_dens.1 x)
          unfold uFn; split_ifs <;> positivity
        have hθ_le : θ (m + 1) ≤ θ m := by
          rw [hθ_sent]
          exact div_nonneg hum_nn (by rw [hwvm]; exact hwp_pos.le)
        have hη_eq : (1 - θ (m + 1)) * (A m - A (m + 1)) - p * (F m - F (m + 1)) =
            ((1 - c) / (c + d)) * wv m * (θ m - θ (m + 1)) := by
          simp only [θ, hum, hum1, hwvm, hwvm1, hAm, hAm1, hFm, hFm1, p]
          exact hident
        refine ⟨by rw [hwvm]; exact hwp_pos, by rw [hwvm1]; exact hwm_pos, hθ_le, ?_⟩
        rw [hη_eq]
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hcd_pos.le)
          (by rw [hwvm]; exact hwp_pos.le)) (by linarith)
    -- Boundary values θ 0 = 1 and θ (m + 1) = 0
    have hθ0 : θ 0 = 1 := by
      have hF0 : F 0 = 1 := by
        rw [hF_eq]; simp only [chainK, Nat.zero_le, ↓reduceIte, chainState, List.take_zero, List.toFinset_nil]
        refine linProb_eq_one_of_nonneg fun r => ?_
        refine Fin.cases (by simp [weightVec]) (fun i => ?_) r
        simp only [weightVec, Fin.cases_succ, Finset.notMem_empty, ↓reduceIte]
        split_ifs with hi
        · exact hγL_nn i (List.mem_toFinset.mp hi)
        · exact le_rfl
      have hB0 : B 0 = 1 := by
        rw [hB_eq 0 (Nat.zero_le m)]
        simp only [chainState, List.take_zero, List.toFinset_nil]
        refine linProb_eq_one_of_nonneg fun r => ?_
        refine Fin.cases (by simp [weightVec]) (fun i => ?_) r
        simp only [weightVec, Fin.cases_succ, Finset.notMem_empty, ↓reduceIte]
        split_ifs with hi
        · simp only [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · exact hγk_pos.le
          · exact hγL_nn i (List.mem_toFinset.mp hi)
        · exact le_rfl
      have hw0_pos : 0 < wv 0 := (hedge 0 (Nat.zero_le m)).1
      simp only [θ, u, wv, hF0, hB0]
      exact div_self (ne_of_gt (by simpa [wv, hB0] using hw0_pos))
    have hθ_end : θ (m + 1) = 0 := by simp [θ, u, hF_sent, hA_sent]
    -- Weights λ J = θ J - θ (J + 1)
    let lam : ℕ → ℝ := fun J => θ J - θ (J + 1)
    have hlam_nn : ∀ J ≤ m, 0 ≤ lam J := fun J hJ => by
      simp only [lam]; linarith [(hedge J hJ).2.2.1]
    have hlam_sum : ∑ J ∈ Finset.range (m + 1), lam J = 1 := by
      have htel : ∀ r, ∑ J ∈ Finset.range r, (θ J - θ (J + 1)) = θ 0 - θ r := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, ih]; ring
      rw [show (∑ J ∈ Finset.range (m + 1), lam J) = θ 0 - θ (m + 1) from htel (m + 1), hθ0, hθ_end, sub_zero]
    -- Express chainExp (insList L J k) g in terms of A and B
    have hchain_ins : ∀ J ≤ m,
        chainExp γ β (insList L J k) g =
          (∑ j ∈ Finset.range J, (B j - B (j + 1)) * g (chainState L j)) +
          (B J - A J) * g (chainState L J) +
          (∑ j ∈ Finset.Ico J (m + 1), (A j - A (j + 1)) * g (insert k (chainState L j))) := by
      intro J hJ
      unfold chainExp
      rw [insList_length L hJ k]
      have hsplit : Finset.range (m + 1 + 1) = Finset.range J ∪ {J} ∪ Finset.Ico (J + 1) (m + 2) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [hsplit]
      have hd1 : Disjoint (Finset.range J) {J} := by simp
      have hd2 : Disjoint (Finset.range J ∪ {J}) (Finset.Ico (J + 1) (m + 2)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Ico] at hj2
        omega
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have hpart1 : ∑ j ∈ Finset.range J,
          chainMass γ β (insList L J k) j * g (chainState (insList L J k) j) =
          ∑ j ∈ Finset.range J, (B j - B (j + 1)) * g (chainState L j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < J := Finset.mem_range.mp hj
        rw [chainState_insList_le L hJ hjlt.le k]
        simp only [chainMass, chainK, insList_length L hJ k, insList_toFinset]
        rw [if_pos (by omega), if_pos (by omega),
          chainState_insList_le L hJ hjlt.le k, chainState_insList_le L hJ (by omega) k,
          hB_eq j (by omega), hB_eq (j + 1) (by omega)]
      have hpart2 : chainMass γ β (insList L J k) J * g (chainState (insList L J k) J) =
          (B J - A J) * g (chainState L J) := by
        rw [chainState_insList_le L hJ le_rfl k]
        simp only [chainMass, chainK, insList_length L hJ k, insList_toFinset]
        rw [if_pos (by omega), if_pos (by omega),
          chainState_insList_le L hJ le_rfl k, chainState_insList_gt L hJ le_rfl k,
          hB_eq J hJ, hA_eq J hJ]
      have hpart3 : ∑ j ∈ Finset.Ico (J + 1) (m + 2),
          chainMass γ β (insList L J k) j * g (chainState (insList L J k) j) =
          ∑ j ∈ Finset.Ico J (m + 1), (A j - A (j + 1)) * g (insert k (chainState L j)) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [chainState_insList_gt L hJ (by omega) k]
          simp only [chainMass, chainK, insList_length L hJ k, insList_toFinset]
          rw [if_pos (by omega), chainState_insList_gt L hJ (by omega) k, hA_eq r (by omega)]
          by_cases hlast : r = m
          · rw [if_neg (by omega), hlast, hA_sent]
          · rw [if_pos (by omega), chainState_insList_gt L hJ (by omega) k, hA_eq (r + 1) (by omega)]
      rw [hpart1, hpart2, hpart3]
    -- Show ∑ J, lam J * chainExp (insList L J k) g ≥ hatExp
    have havg :
        ∑ j ∈ Finset.range (m + 1),
          chainMass γ β L j * ((1 - p) * g (chainState L j) + p * g (insert k (chainState L j))) ≤
        ∑ J ∈ Finset.range (m + 1), lam J * chainExp γ β (insList L J k) g := by
      have htel_tail : ∀ j ≤ m, ∑ J ∈ Finset.Ico (j + 1) (m + 1), lam J = θ (j + 1) := by
        intro j hj
        have h1 : ∀ a b, a ≤ b → ∑ J ∈ Finset.Ico a b, (θ J - θ (J + 1)) = θ a - θ b := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
          | succ b ih =>
            by_cases h : a ≤ b
            · rw [Finset.sum_Ico_succ_top h, ih h]; ring
            · have haeq : a = b + 1 := by omega
              subst haeq; simp
        rw [show (∑ J ∈ Finset.Ico (j + 1) (m + 1), lam J) = θ (j + 1) - θ (m + 1) from h1 _ _ (by omega),
          hθ_end, sub_zero]
      have htel_head : ∀ j ≤ m, ∑ J ∈ Finset.range (j + 1), lam J = 1 - θ (j + 1) := by
        intro j hj
        have h1 : ∀ r, ∑ J ∈ Finset.range r, (θ J - θ (J + 1)) = θ 0 - θ r := by
          intro r; induction r with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, ih]; ring
        rw [show (∑ J ∈ Finset.range (j + 1), lam J) = θ 0 - θ (j + 1) from h1 (j + 1), hθ0]
      -- Swap order of summation in ∑ J, lam J * chainExp (insList L J k) g
      have hswap : ∑ J ∈ Finset.range (m + 1), lam J * chainExp γ β (insList L J k) g =
          ∑ j ∈ Finset.range (m + 1),
            ((θ (j + 1) * (B j - B (j + 1)) + lam j * (B j - A j)) * g (chainState L j) +
             (1 - θ (j + 1)) * (A j - A (j + 1)) * g (insert k (chainState L j))) := by
        have hrew : ∑ J ∈ Finset.range (m + 1), lam J * chainExp γ β (insList L J k) g =
            (∑ J ∈ Finset.range (m + 1), ∑ j ∈ Finset.range J, lam J * ((B j - B (j + 1)) * g (chainState L j))) +
            (∑ J ∈ Finset.range (m + 1), lam J * ((B J - A J) * g (chainState L J))) +
            (∑ J ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico J (m + 1), lam J * ((A j - A (j + 1)) * g (insert k (chainState L j)))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [hchain_ins J (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))]
          simp only [mul_add, Finset.mul_sum]
        rw [hrew]
        -- Swap 1st double sum: J ∈ [0, m], j < J  ↔  j ∈ [0, m], J ∈ [j+1, m]
        have hs1 : (∑ J ∈ Finset.range (m + 1), ∑ j ∈ Finset.range J, lam J * ((B j - B (j + 1)) * g (chainState L j))) =
            ∑ j ∈ Finset.range (m + 1), θ (j + 1) * (B j - B (j + 1)) * g (chainState L j) := by
          have h1 : ∀ J ∈ Finset.range (m + 1),
              ∑ j ∈ Finset.range J, lam J * ((B j - B (j + 1)) * g (chainState L j)) =
              ∑ j ∈ Finset.range (m + 1), if j < J then lam J * ((B j - B (j + 1)) * g (chainState L j)) else 0 := by
            intro J hJ
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_range, Finset.mem_filter]
            have := Finset.mem_range.mp hJ; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (m + 1)).filter (fun J => j < J) = Finset.Ico (j + 1) (m + 1) := by
            ext J; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilt, ← Finset.sum_mul, htel_tail j hjm, mul_assoc]
        -- Swap 3rd double sum: J ∈ [0, m], J ≤ j ≤ m  ↔  j ∈ [0, m], J ∈ [0, j]
        have hs3 : (∑ J ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico J (m + 1), lam J * ((A j - A (j + 1)) * g (insert k (chainState L j)))) =
            ∑ j ∈ Finset.range (m + 1), (1 - θ (j + 1)) * (A j - A (j + 1)) * g (insert k (chainState L j)) := by
          have h1 : ∀ J ∈ Finset.range (m + 1),
              ∑ j ∈ Finset.Ico J (m + 1), lam J * ((A j - A (j + 1)) * g (insert k (chainState L j))) =
              ∑ j ∈ Finset.range (m + 1), if J ≤ j then lam J * ((A j - A (j + 1)) * g (insert k (chainState L j))) else 0 := by
            intro J _
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (m + 1)).filter (fun J => J ≤ j) = Finset.range (j + 1) := by
            ext J; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, ← Finset.sum_mul, htel_head j hjm, mul_assoc]
        rw [hs1, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hswap]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmass : chainMass γ β L j = F j - F (j + 1) := by
        simp only [chainMass, hF_eq]
      rw [hmass]
      have hpair_mass : (θ (j + 1) * (B j - B (j + 1)) + lam j * (B j - A j)) +
          (1 - θ (j + 1)) * (A j - A (j + 1)) = F j - F (j + 1) := by
        have hw0 : wv j ≠ 0 := ne_of_gt (hedge j hjm).1
        have hw1 : wv (j + 1) ≠ 0 := ne_of_gt (hedge j hjm).2.1
        have hFj : F j = A j + θ j * wv j := by
          simp only [θ, u]; field_simp [hw0]; ring
        have hFj1 : F (j + 1) = A (j + 1) + θ (j + 1) * wv (j + 1) := by
          simp only [θ, u]; field_simp [hw1]; ring
        have hBj : B j = A j + wv j := by simp [wv]
        have hBj1 : B (j + 1) = A (j + 1) + wv (j + 1) := by simp [wv]
        simp only [lam]
        linear_combination θ (j + 1) * hBj - θ (j + 1) * hBj1 +
          (θ j - θ (j + 1)) * hBj - hFj + hFj1
      have hη_nn : 0 ≤ (1 - θ (j + 1)) * (A j - A (j + 1)) - p * (F j - F (j + 1)) :=
        (hedge j hjm).2.2.2
      have hg_inc : g (chainState L j) ≤ g (insert k (chainState L j)) :=
        hg _ _ (Finset.subset_insert _ _)
      have hprod_nn : 0 ≤ ((1 - θ (j + 1)) * (A j - A (j + 1)) - p * (F j - F (j + 1))) *
          (g (insert k (chainState L j)) - g (chainState L j)) :=
        mul_nonneg hη_nn (sub_nonneg.mpr hg_inc)
      have hdiff_eq :
          ((θ (j + 1) * (B j - B (j + 1)) + lam j * (B j - A j)) * g (chainState L j) +
           (1 - θ (j + 1)) * (A j - A (j + 1)) * g (insert k (chainState L j))) -
          (F j - F (j + 1)) * ((1 - p) * g (chainState L j) + p * g (insert k (chainState L j))) =
          ((1 - θ (j + 1)) * (A j - A (j + 1)) - p * (F j - F (j + 1))) *
            (g (insert k (chainState L j)) - g (chainState L j)) := by
        linear_combination g (chainState L j) * hpair_mass
      linarith
    -- Since lam J ≥ 0 and ∑ lam J = 1, some J ≤ m achieves at least the average
    by_contra hnone
    push Not at hnone
    set lhs := ∑ j ∈ Finset.range (m + 1),
      chainMass γ β L j * ((1 - p) * g (chainState L j) + p * g (insert k (chainState L j)))
    have hlt : ∑ J ∈ Finset.range (m + 1), lam J * chainExp γ β (insList L J k) g < lhs := by
      have h1 : lhs = ∑ J ∈ Finset.range (m + 1), lam J * lhs := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
      rw [h1]
      -- At least one J has lam J > 0 since ∑ lam J = 1 > 0
      have hex : ∃ J ∈ Finset.range (m + 1), 0 < lam J := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ J ∈ Finset.range (m + 1), lam J ≤ 0 :=
          Finset.sum_nonpos fun J hJ => hall J hJ
        linarith [hlam_sum]
      obtain ⟨J0, hJ0, hlam0⟩ := hex
      refine Finset.sum_lt_sum (fun J hJ => ?_) ⟨J0, hJ0, ?_⟩
      · have hJm : J ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
        exact mul_le_mul_of_nonneg_left (le_of_lt (hnone J hJm)) (hlam_nn J hJm)
      · exact mul_lt_mul_of_pos_left (hnone J0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ0))) hlam0
    linarith

/-! ### Proposition 2: Two-Point Validity -/

noncomputable def prodWeight {n : ℕ} (γ β : Fin n → ℝ) (T S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, γ i / (γ i + β i)) * (∏ i ∈ T \ S, β i / (γ i + β i))

lemma twopoint_validity {n : ℕ} (γ β : Fin n → ℝ)
    (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i ≤ 1) (hβ : ∀ i, 0 < β i)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ S : Finset (Fin n),
      prodWeight γ β Finset.univ S * (if K_at γ β Finset.univ S ≤ α then 1 else 0) ≤ α := by
  -- Restrict to positive-γ variables I = {i | 0 < γ i}
  set I : Finset (Fin n) := Finset.univ.filter (fun i => 0 < γ i)
  -- Sort I into a Nodup list `order` with γ descending
  set order : List (Fin n) := I.toList.mergeSort (fun a b => decide (γ b ≤ γ a))
  have hperm : order.Perm I.toList := List.mergeSort_perm _ _
  have hord_nd : order.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList I)
  have hord_set : order.toFinset = I := by
    ext x
    simp only [List.mem_toFinset]
    exact hperm.mem_iff.trans Finset.mem_toList
  have hord_pw : order.Pairwise (fun a b => γ b ≤ γ a) := by
    have hsorted := List.pairwise_mergeSort (le := fun a b => decide (γ b ≤ γ a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; linarith)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      I.toList
    exact hsorted.imp (by intro a b h; simpa using h)
  -- Step 1: Drop variables outside I (where γ i = 0, so p_i = 0)
  have hdrop : ∑ S : Finset (Fin n),
      prodWeight γ β Finset.univ S * (if K_at γ β Finset.univ S ≤ α then 1 else 0) =
      ∑ S ∈ I.powerset, prodWeight γ β I S * (if K_at γ β I S ≤ α then 1 else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ I.powerset)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSI : S ⊆ I := Finset.mem_powerset.mp hS
      have hpw : prodWeight γ β Finset.univ S = prodWeight γ β I S := by
        unfold prodWeight
        congr 1
        have hsplit : Finset.univ \ S = (I \ S) ∪ (Finset.univ \ I) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hx : x ∈ I
          · simp [hx]
          · have hnx : x ∉ S := fun hs => hx (hSI hs)
            simp [hx, hnx]
        have hdisj : Disjoint (I \ S) (Finset.univ \ I) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
        rw [hsplit, Finset.prod_union hdisj]
        have hone : ∏ i ∈ Finset.univ \ I, β i / (γ i + β i) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
          have hγi : γ i = 0 := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiI
            exact le_antisymm hiI (hγ0 i)
          rw [hγi, zero_add, div_self (ne_of_gt (hβ i))]
        rw [hone, mul_one]
      have hKeq : K_at γ β Finset.univ S = K_at γ β I S := by
        unfold K_at
        congr 1; ext r
        refine Fin.cases (by simp [weightVec]) (fun i => ?_) r
        simp only [weightVec, Fin.cases_succ, Finset.mem_univ, ↓reduceIte]
        by_cases hi : i ∈ I
        · simp [hi]
        · have hnx : i ∉ S := fun hs => hi (hSI hs)
          have hγi : γ i = 0 := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact le_antisymm hi (hγ0 i)
          simp [hi, hnx, hγi]
      rw [hpw, hKeq]
    · intro S _ hS
      have hnot : ∃ i ∈ S, i ∉ I := by
        by_contra hall; push Not at hall
        exact hS (Finset.mem_powerset.mpr hall)
      obtain ⟨i, hiS, hiI⟩ := hnot
      have hγi : γ i = 0 := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiI
        exact le_antisymm hiI (hγ0 i)
      have hzero : ∏ j ∈ S, γ j / (γ j + β j) = 0 :=
        Finset.prod_eq_zero hiS (by simp [hγi])
      simp [prodWeight, hzero]
  rw [hdrop]
  -- Define increasing payoff h(S) = 1_{K_at γ β I S ≤ α}
  let h : Finset (Fin n) → ℝ := fun S => if K_at γ β I S ≤ α then 1 else 0
  have hh_mono : ∀ A B, A ⊆ B → h A ≤ h B := by
    intro A B hAB
    have hK : K_at γ β I B ≤ K_at γ β I A := K_at_anti hγ0 (fun i => (hβ i).le) hAB
    simp only [h]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans hK h1) h2
    · norm_num
    · exact le_rfl
  -- Step 2: Induct over stages r = 0..order.length building dominating chain L_r
  have hind : ∀ r ≤ order.length,
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = (order.take r).toFinset ∧
        (∑ S ∈ I.powerset, prodWeight γ β I S * h S) ≤
        chainExp γ β L (fun A =>
          ∑ T ∈ (order.drop r).toFinset.powerset,
            prodWeight γ β (order.drop r).toFinset T * h (A ∪ T)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨[], List.nodup_nil, by simp, ?_⟩
      simp only [List.drop_zero, hord_set, chainExp, List.length_nil, Nat.zero_add,
        Finset.sum_range_one, chainMass, chainK, chainState, List.take_zero, List.toFinset_nil,
        le_refl, ↓reduceIte, show ¬ (1 ≤ 0) by omega, sub_zero, Finset.empty_union]
      have hK0 : K_at γ β ∅ ∅ = 1 := K_at_empty hγ0 ∅
      rw [hK0, one_mul]
    | succ r ih =>
      obtain ⟨L, hL_nd, hL_set, hL_dom⟩ := ih (Nat.le_of_succ_le hr)
      set k : Fin n := order[r]'(Nat.lt_of_succ_le hr)
      have hk_in_I : k ∈ I := by
        rw [← hord_set]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      have hγk_pos : 0 < γ k := (Finset.mem_filter.mp hk_in_I).2
      have hk_not_L : k ∉ L := by
        intro hmem
        have hmem' : k ∈ order.take r := by
          rw [← List.mem_toFinset, ← hL_set]; exact List.mem_toFinset.mpr hmem
        have htake_nd : (order.take (r + 1)).Nodup := hord_nd.take
        rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hr)] at htake_nd
        rw [List.nodup_append] at htake_nd
        exact htake_nd.2.2 k hmem' k (List.mem_singleton_self k) rfl
      have hγL : ∀ i ∈ L, γ k ≤ γ i := by
        intro i hi
        have hi_take : i ∈ order.take r := by
          rw [← List.mem_toFinset, ← hL_set]; exact List.mem_toFinset.mpr hi
        rw [List.mem_iff_getElem] at hi_take
        obtain ⟨j, hj, hij⟩ := hi_take
        have hjr : j < r := by simp at hj; exact hj.1
        have hjL : j < order.length := lt_trans hjr (Nat.lt_of_succ_le hr)
        have heqi : order[j]'hjL = i := by rw [List.getElem_take] at hij; exact hij
        rw [← heqi]
        exact List.pairwise_iff_getElem.mp hord_pw j r hjL (Nat.lt_of_succ_le hr) hjr
      -- Define tail payoff g(A) for tail = order.drop (r + 1)
      set tail1 : Finset (Fin n) := (order.drop (r + 1)).toFinset
      set tail0 : Finset (Fin n) := (order.drop r).toFinset
      have htail0_eq : tail0 = insert k tail1 := by
        simp only [tail0, tail1, k]
        rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_le hr), List.toFinset_cons]
      have hk_not_tail1 : k ∉ tail1 := by
        have hdrop_nd : (order.drop r).Nodup := hord_nd.drop
        rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_le hr), List.nodup_cons] at hdrop_nd
        simpa [tail1] using hdrop_nd.1
      let g : Finset (Fin n) → ℝ := fun A =>
        ∑ T ∈ tail1.powerset, prodWeight γ β tail1 T * h (A ∪ T)
      have hg_mono : ∀ A B, A ⊆ B → g A ≤ g B := fun A B hAB => by
        refine Finset.sum_le_sum fun T _ => ?_
        refine mul_le_mul_of_nonneg_left (hh_mono _ _ (Finset.union_subset_union_left hAB)) ?_
        unfold prodWeight
        exact mul_nonneg (Finset.prod_nonneg fun i _ => div_nonneg (hγ0 i) (by linarith [hγ0 i, hβ i]))
          (Finset.prod_nonneg fun i _ => div_nonneg (hβ i).le (by linarith [hγ0 i, hβ i]))
      -- Relate tail0 expectation to independent reveal of k on g
      have hsplit_g : ∀ A : Finset (Fin n),
          (∑ T ∈ tail0.powerset, prodWeight γ β tail0 T * h (A ∪ T)) =
            (1 - γ k / (γ k + β k)) * g A + (γ k / (γ k + β k)) * g (insert k A) := by
        intro A
        rw [htail0_eq, Finset.powerset_insert]
        have hdisj : Disjoint tail1.powerset (tail1.powerset.image (insert k)) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          exact hk_not_tail1 (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k T))
        rw [Finset.sum_union hdisj]
        have hsum1 : ∑ T ∈ tail1.powerset, prodWeight γ β (insert k tail1) T * h (A ∪ T) =
            (1 - γ k / (γ k + β k)) * g A := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hkT : k ∉ T := fun h => hk_not_tail1 (Finset.mem_powerset.mp hT h)
          have hsdiff : insert k tail1 \ T = insert k (tail1 \ T) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnx⟩
              · left; rfl
              · right; exact ⟨hx, hnx⟩
            · rintro (rfl | ⟨hx, hnx⟩)
              · exact ⟨Or.inl rfl, hkT⟩
              · exact ⟨Or.inr hx, hnx⟩
          have h1mp : 1 - γ k / (γ k + β k) = β k / (γ k + β k) := by
            have hne : γ k + β k ≠ 0 := by linarith [hγk_pos, hβ k]
            field_simp [hne]; ring
          rw [prodWeight, hsdiff, Finset.prod_insert (by simp [hk_not_tail1]), h1mp]
          simp only [prodWeight]; ring
        have hsum2 : ∑ S ∈ tail1.powerset.image (insert k), prodWeight γ β (insert k tail1) S * h (A ∪ S) =
            (γ k / (γ k + β k)) * g (insert k A) := by
          rw [Finset.sum_image (by
            intro T1 hT1 T2 hT2 heq
            have hk1 : k ∉ T1 := fun h => hk_not_tail1 (Finset.mem_powerset.mp hT1 h)
            have hk2 : k ∉ T2 := fun h => hk_not_tail1 (Finset.mem_powerset.mp hT2 h)
            ext x
            by_cases hx : x = k
            · subst hx; simp [hk1, hk2]
            · have := Finset.ext_iff.mp heq x
              simpa [hx] using this)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hkT : k ∉ T := fun h => hk_not_tail1 (Finset.mem_powerset.mp hT h)
          have hsdiff : insert k tail1 \ insert k T = tail1 \ T := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨rfl | hx, hne, _⟩
              · exact absurd rfl hne
              · exact ⟨hx, by assumption⟩
            · rintro ⟨hx, hnx⟩
              have hne : x ≠ k := fun h => hk_not_tail1 (h ▸ hx)
              exact ⟨Or.inr hx, hne, hnx⟩
          have hunion : A ∪ insert k T = insert k A ∪ T := by
            ext x; simp [or_left_comm]
          rw [prodWeight, Finset.prod_insert hkT, hsdiff, hunion]
          simp only [prodWeight]; ring
        rw [hsum1, hsum2]
      obtain ⟨J, hJ, hlift⟩ := local_insertion hL_nd hk_not_L hγk_pos (hγ1 k) (hβ k)
        hγL (fun i _ => hβ i) hg_mono
      refine ⟨insList L J k, insList_nodup hL_nd J hk_not_L, ?_, ?_⟩
      · rw [insList_toFinset, hL_set]
        ext x
        simp only [Finset.mem_insert, List.mem_toFinset]
        rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hr), List.mem_append, List.mem_singleton, or_comm]
      · refine le_trans hL_dom ?_
        have heq : chainExp γ β L (fun A => ∑ T ∈ tail0.powerset, prodWeight γ β tail0 T * h (A ∪ T)) =
            ∑ j ∈ Finset.range (L.length + 1),
              chainMass γ β L j * ((1 - γ k / (γ k + β k)) * g (chainState L j) +
                (γ k / (γ k + β k)) * g (insert k (chainState L j))) := by
          unfold chainExp
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          rw [hsplit_g (chainState L j)]
        rw [heq]
        exact hlift
  -- Step 3: At r = order.length, telescope the final chain
  obtain ⟨L, _hL_nd, hL_set, hdom⟩ := hind order.length le_rfl
  have hL_I : L.toFinset = I := by rw [hL_set, List.take_length, hord_set]
  have htail_empty : (order.drop order.length).toFinset = ∅ := by simp
  have hfinal_eq : chainExp γ β L (fun A =>
      ∑ T ∈ (order.drop order.length).toFinset.powerset,
        prodWeight γ β (order.drop order.length).toFinset T * h (A ∪ T)) =
      chainExp γ β L h := by
    rw [htail_empty]
    unfold chainExp
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [prodWeight]
  rw [hfinal_eq] at hdom
  refine le_trans hdom ?_
  -- Telescope chainExp γ β L h ≤ α
  unfold chainExp
  by_cases hex : ∃ j ∈ Finset.range (L.length + 1), K_at γ β I (chainState L j) ≤ α
  · have hex' : ∃ j, j ≤ L.length ∧ K_at γ β I (chainState L j) ≤ α := by
      obtain ⟨j, hj, hK⟩ := hex
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hK⟩
    set t := Nat.find hex'
    have ht_spec : t ≤ L.length ∧ K_at γ β I (chainState L t) ≤ α := Nat.find_spec hex'
    have ht_min : ∀ j < t, α < K_at γ β I (chainState L j) := fun j hj => by
      by_contra hle; push Not at hle
      exact Nat.find_min hex' hj ⟨le_trans (le_of_lt hj) ht_spec.1, hle⟩
    have hsplit : Finset.range (L.length + 1) = Finset.range t ∪ Finset.Ico t (L.length + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t (L.length + 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : ∑ j ∈ Finset.range t, chainMass γ β L j * h (chainState L j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hgt := ht_min j (Finset.mem_range.mp hj)
      simp [h, not_le.mpr hgt]
    have hsecond : ∑ j ∈ Finset.Ico t (L.length + 1), chainMass γ β L j * h (chainState L j) =
        chainK γ β L t := by
      have hall1 : ∀ j ∈ Finset.Ico t (L.length + 1),
          chainMass γ β L j * h (chainState L j) = chainK γ β L j - chainK γ β L (j + 1) := by
        intro j hj
        have htj : t ≤ j := (Finset.mem_Ico.mp hj).1
        have hsub : chainState L t ⊆ chainState L j := by
          intro x hx
          simp only [chainState, List.mem_toFinset] at hx ⊢
          exact List.mem_of_mem_take (by rw [List.take_take, Nat.min_eq_left htj]; exact hx)
        have hKj : K_at γ β I (chainState L j) ≤ α :=
          le_trans (K_at_anti hγ0 (fun i => (hβ i).le) hsub) ht_spec.2
        simp [h, hKj, chainMass]
      rw [Finset.sum_congr rfl hall1]
      have htel : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, (chainK γ β L j - chainK γ β L (j + 1)) =
          chainK γ β L a - chainK γ β L b := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; simp
        | succ b ih =>
          by_cases h1 : a ≤ b
          · rw [Finset.sum_Ico_succ_top h1, ih h1]; ring
          · have haeq : a = b + 1 := by omega
            subst haeq; simp
      rw [htel t (L.length + 1) (by omega)]
      have hend : chainK γ β L (L.length + 1) = 0 := by simp [chainK]
      rw [hend, sub_zero]
    rw [hfirst, zero_add, hsecond]
    simp only [chainK, ht_spec.1, ↓reduceIte, hL_I]
    exact ht_spec.2
  · push Not at hex
    have hzero : ∑ j ∈ Finset.range (L.length + 1), chainMass γ β L j * h (chainState L j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [h, not_le.mpr (hex j hj)]
    rw [hzero]
    exact hα

end TwoPoint
/-! ### Part 3: Two-Point Mixture Decomposition and General Gaffke Theorem (Vlassis-Thomas Section 4) -/

section Mixture

noncomputable def K_exp {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  linProb (fun j : Fin (n + 1) => Fin.cases (1 : ℝ) (fun i => 1 - y i) j)

lemma measurable_K_exp (n : ℕ) : Measurable (@K_exp n) := by
  have hS : MeasurableSet {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
      0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - p.1 i) j * p.2 j} := by
    refine (measurableSet_Ici (a := (0 : ℝ))).preimage ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ ((measurable_pi_apply j).comp measurable_snd)
    refine Fin.cases measurable_const (fun i => ?_) j
    exact measurable_const.sub ((measurable_pi_apply i).comp measurable_fst)
  have hm : Measurable (fun y : Fin n → ℝ =>
      ∫⁻ e : Fin (n + 1) → ℝ,
        Set.indicator {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
          0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - p.1 i) j * p.2 j}
          (fun _ => (1 : ℝ≥0∞)) (y, e) ∂expProd (n + 1)) :=
    (measurable_const.indicator hS).lintegral_prod_right'
  have heq : (@K_exp n) = fun y =>
      (∫⁻ e : Fin (n + 1) → ℝ,
        Set.indicator {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
          0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - p.1 i) j * p.2 j}
          (fun _ => (1 : ℝ≥0∞)) (y, e) ∂expProd (n + 1)).toReal := by
    ext y
    unfold K_exp linProb
    congr 1
    have hms : MeasurableSet {e : Fin (n + 1) → ℝ |
        0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - y i) j * e j} :=
      measurableSet_Ici.preimage (measurable_linSum _)
    rw [← lintegral_indicator_one hms]
    refine lintegral_congr fun e => ?_
    by_cases h : 0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - y i) j * e j <;>
      simp [Set.indicator, h]
  rw [heq]
  exact hm.ennreal_toReal

lemma decomp_le_of_twopoint {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ_nn : ∀ᵐ t ∂ρ, 0 ≤ t) (hρ_int : Integrable (fun t : ℝ => t) ρ) (hρ_mean : ∫ t, t ∂ρ = 1)
    {g : ℝ → ℝ} (hgm : Measurable g) {C : ℝ} (hgb : ∀ t, ‖g t‖ ≤ C) {α : ℝ}
    (h1 : g 1 ≤ α)
    (h2 : ∀ x y : ℝ, 0 ≤ x → x < 1 → 1 < y →
      ((y - 1) / (y - x)) * g x + ((1 - x) / (y - x)) * g y ≤ α) :
    ∫ t, g t ∂ρ ≤ α := by
  have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) ρ := integrable_const 1
  have hsub_int : Integrable (fun t : ℝ => 1 - t) ρ := h1_int.sub hρ_int
  have hpos_int : Integrable (fun t : ℝ => max (1 - t) 0) ρ := hsub_int.pos_part
  have hneg_int : Integrable (fun t : ℝ => max (t - 1) 0) ρ := (hρ_int.sub h1_int).pos_part
  set M : ℝ := ∫ t, max (1 - t) 0 ∂ρ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => le_max_right _ _
  have hM_eq_pos : M = ∫ t in Set.Iio (1 : ℝ), (1 - t) ∂ρ := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t < 1
    · simp [Set.indicator, ht, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
    · simp [Set.indicator, ht, max_eq_right (by linarith : 1 - t ≤ (0 : ℝ))]
  have hM_eq_neg : M = ∫ t in Set.Ioi (1 : ℝ), (t - 1) ∂ρ := by
    have hdiff : (fun t : ℝ => max (1 - t) 0 - max (t - 1) 0) = fun t => 1 - t := by
      ext t; rcases le_total t 1 with h | h
      · simp [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_right (by linarith : t - 1 ≤ (0 : ℝ))]
      · simp [max_eq_right (by linarith : 1 - t ≤ (0 : ℝ)), max_eq_left (by linarith : (0 : ℝ) ≤ t - 1)]
    have hsub0 : ∫ t, (1 - t) ∂ρ = 0 := by
      rw [integral_sub h1_int hρ_int, integral_const, probReal_univ, one_smul]
      linarith
    have hM2 : M = ∫ t, max (t - 1) 0 ∂ρ := by
      have := integral_sub hpos_int hneg_int
      rw [hdiff, hsub0] at this
      linarith
    rw [hM2, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : 1 < t
    · simp [Set.indicator, ht, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1)]
    · simp [Set.indicator, ht, max_eq_right (by linarith : t - 1 ≤ (0 : ℝ))]
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · -- M = 0 => t = 1 a.e. under ρ
    have hae1 : (fun t : ℝ => max (1 - t) 0) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hpos_int).mp hM0.symm
    have hM2_0 : ∫ t, max (t - 1) 0 ∂ρ = 0 := by
      have hdiff : (fun t : ℝ => max (1 - t) 0 - max (t - 1) 0) = fun t => 1 - t := by
        ext t; rcases le_total t 1 with h | h
        · simp [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_right (by linarith : t - 1 ≤ (0 : ℝ))]
        · simp [max_eq_right (by linarith : 1 - t ≤ (0 : ℝ)), max_eq_left (by linarith : (0 : ℝ) ≤ t - 1)]
      have hsub0 : ∫ t, (1 - t) ∂ρ = 0 := by
        rw [integral_sub h1_int hρ_int, integral_const, probReal_univ, one_smul]
        linarith
      have := integral_sub hpos_int hneg_int
      rw [hdiff, hsub0] at this; linarith
    have hae2 : (fun t : ℝ => max (t - 1) 0) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hneg_int).mp hM2_0
    have hae_eq : ∀ᵐ t ∂ρ, t = 1 := by
      filter_upwards [hae1, hae2] with t ht1 ht2
      simp only [Pi.zero_apply, max_eq_right_iff] at ht1 ht2
      linarith
    have hge : ∫ t, g t ∂ρ = g 1 := by
      have hae_g : g =ᵐ[ρ] fun _ => g 1 := hae_eq.mono fun t ht => by rw [ht]
      rw [integral_congr_ae hae_g, integral_const, probReal_univ, one_smul]
    rw [hge]; exact h1
  · -- M > 0: explicit 1D mixture identity!
    have hgm_int : Integrable g ρ :=
      Integrable.mono' (integrable_const (max C 0)) hgm.aestronglyMeasurable
        (ae_of_all _ fun t => le_trans (hgb t) (le_max_left _ _))
    have hIio_int : IntegrableOn (fun x : ℝ => 1 - x) (Set.Iio 1) ρ := hsub_int.integrableOn
    have hIoi_int : IntegrableOn (fun y : ℝ => y - 1) (Set.Ioi 1) ρ := (hρ_int.sub h1_int).integrableOn
    have hmix : ∀ {φ : ℝ → ℝ}, Integrable φ ρ →
        ∫ t, φ t ∂ρ = ρ.real {1} * φ 1 +
          M⁻¹ * ∫ x in Set.Iio (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
            ((y - 1) * φ x + (1 - x) * φ y) ∂ρ ∂ρ := by
      intro φ hφi
      have hinner : ∀ x : ℝ,
          ∫ y in Set.Ioi (1 : ℝ), ((y - 1) * φ x + (1 - x) * φ y) ∂ρ =
            M * φ x + (1 - x) * ∫ y in Set.Ioi (1 : ℝ), φ y ∂ρ := fun x => by
        rw [integral_add (hIoi_int.mul_const (φ x)) (hφi.integrableOn.const_mul (1 - x)),
          integral_mul_const, integral_const_mul, ← hM_eq_neg]
      rw [setIntegral_congr_fun measurableSet_Iio (fun x _ => hinner x)]
      rw [integral_add (hφi.integrableOn.const_mul M)
        (hIio_int.mul_const (∫ y in Set.Ioi (1 : ℝ), φ y ∂ρ)),
        integral_const_mul, integral_mul_const, ← hM_eq_pos]
      have hMne : M ≠ 0 := ne_of_gt hMpos
      have h1_part : ∫ t in ({1} : Set ℝ), φ t ∂ρ = ρ.real {1} * φ 1 := by
        have heq1 : Set.EqOn φ (fun _ => φ 1) {1} := fun t ht => by rw [Set.mem_singleton_iff.mp ht]
        rw [setIntegral_congr_fun (measurableSet_singleton 1) heq1, setIntegral_const, smul_eq_mul]
      have hunion : Set.Iio (1 : ℝ) ∪ ({1} ∪ Set.Ioi (1 : ℝ)) = Set.univ := by
        ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
          Set.mem_univ, iff_true]
        rcases lt_trichotomy t 1 with h | rfl | h <;> tauto
      have hd1 : Disjoint (Set.Iio (1 : ℝ)) ({1} ∪ Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by
          rcases ht2 with rfl | ht2
          · exact lt_irrefl 1 (Set.mem_Iio.mp ht1)
          · exact lt_asymm (Set.mem_Iio.mp ht1) (Set.mem_Ioi.mp ht2)
      have hd2 : Disjoint ({1} : Set ℝ) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by
          rw [Set.mem_singleton_iff.mp ht1] at ht2; exact lt_irrefl 1 (Set.mem_Ioi.mp ht2)
      have htot : ∫ t, φ t ∂ρ = (∫ t in Set.Iio (1 : ℝ), φ t ∂ρ) +
          (∫ t in ({1} : Set ℝ), φ t ∂ρ) + (∫ t in Set.Ioi (1 : ℝ), φ t ∂ρ) := by
        rw [← setIntegral_univ, ← hunion,
          setIntegral_union hd1 ((measurableSet_singleton 1).union measurableSet_Ioi)
            hφi.integrableOn hφi.integrableOn,
          setIntegral_union hd2 measurableSet_Ioi hφi.integrableOn hφi.integrableOn]
        ring
      rw [htot, h1_part]
      field_simp [hMne]
      ring
    have hmix_g := hmix hgm_int
    have hmix_a := hmix (integrable_const α)
    have hconst_a : ∫ _t, α ∂ρ = α := by rw [integral_const, probReal_univ, one_smul]
    rw [hconst_a] at hmix_a
    rw [hmix_g, hmix_a]
    refine add_le_add (mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg) ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMpos.le)
    -- Pointwise comparison on Iio 1 × Ioi 1 using 0 ≤ x a.e.
    have hint_g_out : IntegrableOn
        (fun x => ∫ y in Set.Ioi (1 : ℝ), ((y - 1) * g x + (1 - x) * g y) ∂ρ) (Set.Iio 1) ρ := by
      have heq : ∀ x, ∫ y in Set.Ioi (1 : ℝ), ((y - 1) * g x + (1 - x) * g y) ∂ρ =
          M * g x + (1 - x) * ∫ y in Set.Ioi (1 : ℝ), g y ∂ρ := fun x => by
        rw [integral_add (hIoi_int.mul_const (g x)) (hgm_int.integrableOn.const_mul (1 - x)),
          integral_mul_const, integral_const_mul, ← hM_eq_neg]
      simp_rw [heq]
      exact (hgm_int.integrableOn.const_mul M).add (hIio_int.mul_const _)
    have hint_a_out : IntegrableOn
        (fun x => ∫ y in Set.Ioi (1 : ℝ), ((y - 1) * α + (1 - x) * α) ∂ρ) (Set.Iio 1) ρ := by
      have heq : ∀ x, ∫ y in Set.Ioi (1 : ℝ), ((y - 1) * α + (1 - x) * α) ∂ρ =
          M * α + (1 - x) * ∫ _y in Set.Ioi (1 : ℝ), α ∂ρ := fun x => by
        rw [integral_add (hIoi_int.mul_const α) ((integrable_const α).integrableOn.const_mul (1 - x)),
          integral_mul_const, integral_const_mul, ← hM_eq_neg]
      simp_rw [heq]
      exact ((integrable_const α).integrableOn.const_mul M).add (hIio_int.mul_const _)
    refine setIntegral_mono_ae_restrict hint_g_out hint_a_out ?_
    have hae_x : ∀ᵐ x ∂(ρ.restrict (Set.Iio 1)), 0 ≤ x ∧ x < 1 := by
      filter_upwards [ae_restrict_of_ae hρ_nn, ae_restrict_mem measurableSet_Iio] with x hx0 hx1
      exact ⟨hx0, hx1⟩
    filter_upwards [hae_x] with x ⟨hx0, hx1⟩
    refine setIntegral_mono_on
      ((hIoi_int.mul_const (g x)).add (hgm_int.integrableOn.const_mul (1 - x)))
      ((hIoi_int.mul_const α).add ((integrable_const α).integrableOn.const_mul (1 - x)))
      measurableSet_Ioi fun y hy => ?_
    have hy1 : 1 < y := hy
    have hyx : 0 < y - x := by linarith
    have h2xy := h2 x y hx0 hx1 hy1
    have hmul := mul_le_mul_of_nonneg_left h2xy hyx.le
    have hne : y - x ≠ 0 := ne_of_gt hyx
    have hlhs : (y - x) * (((y - 1) / (y - x)) * g x + ((1 - x) / (y - x)) * g y) =
        (y - 1) * g x + (1 - x) * g y := by field_simp [hne]
    have hrhs : (y - x) * α = (y - 1) * α + (1 - x) * α := by ring
    linarith

noncomputable def twoPointLaw (γ β : ℝ) : Measure ℝ :=
  ENNReal.ofReal (γ / (γ + β)) • Measure.dirac (1 + β) +
  ENNReal.ofReal (β / (γ + β)) • Measure.dirac (1 - γ)

lemma isProbabilityMeasure_twoPointLaw {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) :
    IsProbabilityMeasure (twoPointLaw γ β) := by
  refine ⟨?_⟩
  simp only [twoPointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (div_nonneg hγ (by linarith)) (div_nonneg hβ.le (by linarith))]
  have hsum : γ / (γ + β) + β / (γ + β) = 1 := by
    have hne : γ + β ≠ 0 := by linarith
    field_simp [hne]
  rw [hsum, ENNReal.ofReal_one]

lemma integral_twoPointLaw {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β)
    {g : ℝ → ℝ} (hgm : Measurable g) :
    ∫ t, g t ∂twoPointLaw γ β =
      (γ / (γ + β)) * g (1 + β) + (β / (γ + β)) * g (1 - γ) := by
  have hi1 : Integrable g (ENNReal.ofReal (γ / (γ + β)) • Measure.dirac (1 + β)) :=
    (integrable_dirac (a := 1 + β) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal (β / (γ + β)) • Measure.dirac (1 - γ)) :=
    (integrable_dirac (a := 1 - γ) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointLaw, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hgm.stronglyMeasurable, integral_dirac' _ _ hgm.stronglyMeasurable]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg hγ (by linarith)),
    ENNReal.toReal_ofReal (div_nonneg hβ.le (by linarith))]

lemma twoPointLaw_dirac_one : twoPointLaw 0 1 = Measure.dirac 1 := by
  simp [twoPointLaw]

/-- Integral over a product of n two-point laws equals the finite sum over S : Finset (Fin n). -/
lemma integral_pi_twoPointLaw {n : ℕ} (γ β : Fin n → ℝ)
    (hγ : ∀ i, 0 ≤ γ i) (hβ : ∀ i, 0 < β i)
    {F : (Fin n → ℝ) → ℝ} (hFm : Measurable F) {C : ℝ} (hFb : ∀ y, ‖F y‖ ≤ C) :
    ∫ y, F y ∂(Measure.pi fun i : Fin n => twoPointLaw (γ i) (β i)) =
      ∑ S : Finset (Fin n),
        prodWeight γ β Finset.univ S * F (fun i => if i ∈ S then 1 + β i else 1 - γ i) := by
  induction n with
  | zero =>
    have : ∀ i : Fin 0, IsProbabilityMeasure (twoPointLaw (γ i) (β i)) := fun i => Fin.elim0 i
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hconst : F = fun _ => F (fun i => Fin.elim0 i) := by
      ext y; congr 1; ext i; exact Fin.elim0 i
    rw [hconst, integral_const, probReal_univ, one_smul]
    have hdef : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hdef]
    simp [prodWeight]
  | succ m ih =>
    have : ∀ i : Fin (m + 1), IsProbabilityMeasure (twoPointLaw (γ i) (β i)) := fun i =>
      isProbabilityMeasure_twoPointLaw (hγ i) (hβ i)
    have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) => twoPointLaw (γ i) (β i)) 0
    have hinv := hmp.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    rw [← hinv.integral_comp']
    have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => F (insNth 0 p.1 p.2))
        ((twoPointLaw (γ 0) (β 0)).prod
          (Measure.pi fun j : Fin m => twoPointLaw (γ ((0 : Fin (m + 1)).succAbove j))
            (β ((0 : Fin (m + 1)).succAbove j)))) := by
      have hcomp : Measurable (fun p : ℝ × (Fin m → ℝ) => insNth 0 p.1 p.2) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable
      refine Integrable.mono' (integrable_const (max C 0))
        (hFm.comp hcomp).aestronglyMeasurable (ae_of_all _ fun p => le_trans (hFb _) (le_max_left _ _))
    change ∫ p : ℝ × (Fin m → ℝ), F (insNth 0 p.1 p.2) ∂_ = _
    rw [integral_prod _ hint]
    have htail_eq : (Measure.pi fun j : Fin m =>
        twoPointLaw (γ ((0 : Fin (m + 1)).succAbove j)) (β ((0 : Fin (m + 1)).succAbove j))) =
        (Measure.pi fun j : Fin m => twoPointLaw (γ j.succ) (β j.succ)) := rfl
    rw [htail_eq]
    have hmeas_g : Measurable (fun t : ℝ =>
        ∫ y' : Fin m → ℝ, F (insNth 0 t y') ∂(Measure.pi fun j : Fin m => twoPointLaw (γ j.succ) (β j.succ))) := by
      have hcomp : Measurable (Function.uncurry fun (t : ℝ) (y' : Fin m → ℝ) => F (insNth 0 t y')) :=
        hFm.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable
      exact hcomp.stronglyMeasurable.integral_prod_right.measurable
    rw [integral_twoPointLaw (hγ 0) (hβ 0) hmeas_g]
    have hih1 := ih (fun j => γ j.succ) (fun j => β j.succ) (fun j => hγ j.succ) (fun j => hβ j.succ)
      (F := fun y' => F (insNth 0 (1 + β 0) y'))
      (hFm.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))
      (fun y' => hFb _)
    have hih0 := ih (fun j => γ j.succ) (fun j => β j.succ) (fun j => hγ j.succ) (fun j => hβ j.succ)
      (F := fun y' => F (insNth 0 (1 - γ 0) y'))
      (hFm.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))
      (fun y' => hFb _)
    rw [hih1, hih0, Finset.mul_sum, Finset.mul_sum]
    -- Split Finset (Fin (m + 1)) into sets containing 0 and sets not containing 0
    let emb : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
      ⟨fun T => T.map ⟨Fin.succ, Fin.succ_injective m⟩,
        fun T1 T2 h => Finset.map_injective _ h⟩
    have hemb_mem : ∀ (T : Finset (Fin m)) (i : Fin (m + 1)), i ∈ emb T ↔ ∃ j ∈ T, j.succ = i := fun T i => by
      change i ∈ T.map ⟨Fin.succ, Fin.succ_injective m⟩ ↔ _
      exact Finset.mem_map
    have hemb_zero : ∀ T : Finset (Fin m), (0 : Fin (m + 1)) ∉ emb T := fun T h => by
      obtain ⟨j, _, hj⟩ := (hemb_mem T 0).mp h
      exact Fin.succ_ne_zero j hj
    have hemb_succ : ∀ (T : Finset (Fin m)) (j : Fin m), j.succ ∈ emb T ↔ j ∈ T := fun T j => by
      rw [hemb_mem]
      constructor
      · rintro ⟨j', hj', heq⟩; rwa [Fin.succ_injective m heq] at hj'
      · intro hj; exact ⟨j, hj, rfl⟩
    let S0 : Finset (Finset (Fin (m + 1))) := Finset.univ.map emb
    let S1 : Finset (Finset (Fin (m + 1))) := Finset.univ.image (fun T : Finset (Fin m) => insert 0 (emb T))
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]
      intro S hS1 hS0
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS1
      obtain ⟨T', _, hEq⟩ := Finset.mem_map.mp hS0
      have h0 : (0 : Fin (m + 1)) ∈ insert 0 (emb T) := Finset.mem_insert_self _ _
      rw [← hEq] at h0
      exact hemb_zero T' h0
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext S
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · left
        refine Finset.mem_image.mpr ⟨(S.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn,
          Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases (by simp [h0]) (fun j => ?_) i
        simp [hemb_succ, Fin.succ_ne_zero]
      · right
        refine Finset.mem_map.mpr ⟨S.preimage Fin.succ (Fin.succ_injective m).injOn,
          Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp [hemb_zero, h0]
        · simp [hemb_succ]
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (by
        intro T1 _ T2 _ heq
        ext j
        have := Finset.ext_iff.mp heq j.succ
        simpa [hemb_succ, Fin.succ_ne_zero] using this)]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hval : insNth 0 (1 + β 0) (fun j => if j ∈ T then 1 + β j.succ else 1 - γ j.succ) =
          fun i => if i ∈ insert 0 (emb T) then 1 + β i else 1 - γ i := by
        ext i; refine Fin.cases (by simp [insNth]) (fun j => ?_) i
        simp [insNth, hemb_succ, Fin.succ_ne_zero]
      have hpw : (γ 0 / (γ 0 + β 0)) * prodWeight (fun j => γ j.succ) (fun j => β j.succ) Finset.univ T =
          prodWeight γ β Finset.univ (insert 0 (emb T)) := by
        unfold prodWeight
        rw [Finset.prod_insert (hemb_zero T)]
        have hp1 : ∏ i ∈ emb T, γ i / (γ i + β i) = ∏ j ∈ T, γ j.succ / (γ j.succ + β j.succ) :=
          Finset.prod_map _ _ _
        have hsdiff : Finset.univ \ insert (0 : Fin (m + 1)) (emb T) = emb (Finset.univ \ T) := by
          ext i; refine Fin.cases (by simp [hemb_zero]) (fun j => ?_) i
          simp [hemb_succ, Fin.succ_ne_zero]
        rw [hp1, hsdiff]
        have hp2 : ∏ i ∈ emb (Finset.univ \ T), β i / (γ i + β i) =
            ∏ j ∈ Finset.univ \ T, β j.succ / (γ j.succ + β j.succ) :=
          Finset.prod_map _ _ _
        rw [hp2]; ring
      rw [hval, ← mul_assoc, hpw]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hval : insNth 0 (1 - γ 0) (fun j => if j ∈ T then 1 + β j.succ else 1 - γ j.succ) =
          fun i => if i ∈ emb T then 1 + β i else 1 - γ i := by
        ext i; refine Fin.cases (by simp [insNth, hemb_zero]) (fun j => ?_) i
        simp [insNth, hemb_succ]
      have hpw : (β 0 / (γ 0 + β 0)) * prodWeight (fun j => γ j.succ) (fun j => β j.succ) Finset.univ T =
          prodWeight γ β Finset.univ (emb T) := by
        unfold prodWeight
        have hp1 : ∏ i ∈ emb T, γ i / (γ i + β i) = ∏ j ∈ T, γ j.succ / (γ j.succ + β j.succ) :=
          Finset.prod_map _ _ _
        have hsdiff : Finset.univ \ emb T = insert (0 : Fin (m + 1)) (emb (Finset.univ \ T)) := by
          ext i; refine Fin.cases (by simp [hemb_zero]) (fun j => ?_) i
          simp [hemb_succ, Fin.succ_ne_zero]
        rw [hp1, hsdiff, Finset.prod_insert (hemb_zero _)]
        have hp2 : ∏ i ∈ emb (Finset.univ \ T), β i / (γ i + β i) =
            ∏ j ∈ Finset.univ \ T, β j.succ / (γ j.succ + β j.succ) :=
          Finset.prod_map _ _ _
        rw [hp2]; ring
      rw [hval, ← mul_assoc, hpw]

/-- General Gaffke Theorem for i.i.d. nonnegative mean-one random variables (Vlassis-Thomas Theorem 1). -/
lemma gaffke_general {n : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ_nn : ∀ᵐ t ∂ρ, 0 ≤ t) (hρ_int : Integrable (fun t : ℝ => t) ρ) (hρ_mean : ∫ t, t ∂ρ = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin n => ρ) {y : Fin n → ℝ | K_exp y ≤ α} ≤ ENNReal.ofReal α := by
  let F : (Fin n → ℝ) → ℝ := fun y => if K_exp y ≤ α then 1 else 0
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_Iic.preimage (measurable_K_exp n)) measurable_const measurable_const
  have hFb : ∀ y, ‖F y‖ ≤ 1 := fun y => by
    simp only [F]; split_ifs <;> simp
  -- Induct on k = number of coordinates allowed to be ρ (all others are twoPointLaw)
  have hind : ∀ k : ℕ, ∀ (μs : Fin n → Measure ℝ),
      (∀ i, IsProbabilityMeasure (μs i)) →
      (∀ i : Fin n, (i.val < k ∧ μs i = ρ) ∨
        ∃ γ β : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ 0 < β ∧ μs i = twoPointLaw γ β) →
      ∫ y, F y ∂Measure.pi μs ≤ α := by
    intro k
    induction k with
    | zero =>
      intro μs _ hspec
      have hex : ∀ i : Fin n, ∃ γ β : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ 0 < β ∧ μs i = twoPointLaw γ β := fun i => by
        rcases hspec i with ⟨hlt, _⟩ | htp
        · exact absurd hlt (Nat.not_lt_zero _)
        · exact htp
      choose γ β hγ0 hγ1 hβ hμeq using hex
      have hpieq : Measure.pi μs = Measure.pi (fun i => twoPointLaw (γ i) (β i)) := by
        congr 1; funext i; exact hμeq i
      rw [hpieq, integral_pi_twoPointLaw γ β hγ0 hβ hFm hFb]
      have hK_eq : ∀ S : Finset (Fin n),
          F (fun i => if i ∈ S then 1 + β i else 1 - γ i) =
            if K_at γ β Finset.univ S ≤ α then 1 else 0 := fun S => by
        simp only [F]
        congr 1
        have heq : K_exp (fun i => if i ∈ S then 1 + β i else 1 - γ i) = K_at γ β Finset.univ S := by
          unfold K_exp K_at
          congr 1; ext j
          refine Fin.cases (by simp [weightVec]) (fun i => ?_) j
          simp only [Fin.cases_succ, weightVec, Finset.mem_univ, ↓reduceIte]
          split_ifs <;> ring
        rw [heq]
      simp_rw [hK_eq]
      exact twopoint_validity γ β hγ0 hγ1 hβ hα
    | succ k ih =>
      intro μs hprob hspec
      by_cases hkn : k < n
      · set i₀ : Fin n := ⟨k, hkn⟩
        rcases hspec i₀ with ⟨_, hμ0⟩ | htp0
        · -- Coordinate i₀ has law ρ: peel it off and apply decomp_le_of_twopoint!
          have : ∀ i, IsProbabilityMeasure (μs i) := hprob
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hmp' := measurePreserving_piFinSuccAbove μs i₀
          have hinv := hmp'.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀)
          rw [← hinv.integral_comp']
          have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => F (insNth i₀ p.1 p.2))
              ((μs i₀).prod (Measure.pi fun j : Fin m => μs (i₀.succAbove j))) := by
            have hcomp : Measurable (fun p : ℝ × (Fin m → ℝ) => insNth i₀ p.1 p.2) :=
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm.measurable
            refine Integrable.mono' (integrable_const (1 : ℝ))
              (hFm.comp hcomp).aestronglyMeasurable (ae_of_all _ fun p => hFb _)
          change ∫ p : ℝ × (Fin m → ℝ), F (insNth i₀ p.1 p.2) ∂_ ≤ α
          rw [integral_prod _ hint, hμ0]
          let g : ℝ → ℝ := fun t =>
            ∫ y' : Fin m → ℝ, F (insNth i₀ t y') ∂(Measure.pi fun j : Fin m => μs (i₀.succAbove j))
          have hgm : Measurable g := by
            have hcomp : Measurable (Function.uncurry fun (t : ℝ) (y' : Fin m → ℝ) => F (insNth i₀ t y')) :=
              hFm.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm.measurable
            exact hcomp.stronglyMeasurable.integral_prod_right.measurable
          have hgb : ∀ t, ‖g t‖ ≤ 1 := fun t => by
            calc ‖g t‖ ≤ ∫ y', ‖F (insNth i₀ t y')‖ ∂(Measure.pi fun j : Fin m => μs (i₀.succAbove j)) :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _y', (1 : ℝ) ∂(Measure.pi fun j : Fin m => μs (i₀.succAbove j)) := by
                  refine integral_mono ?_ (integrable_const 1) (fun y' => hFb _)
                  exact Integrable.mono' (integrable_const 1)
                    (hFm.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm.measurable.comp
                      (measurable_const.prodMk measurable_id))).norm.aestronglyMeasurable
                    (ae_of_all _ fun y' => by rw [norm_norm]; exact hFb _)
              _ = 1 := by simp
          -- Helper: replacing coordinate i₀ by any probability measure ν0 gives ∫ t, g t ∂ν0
          have hpeel_upd : ∀ (ν0 : Measure ℝ) [IsProbabilityMeasure ν0],
              ∫ t, g t ∂ν0 = ∫ y, F y ∂Measure.pi (Function.update μs i₀ ν0) := by
            intro ν0 hν0
            haveI : ∀ i, IsProbabilityMeasure (Function.update μs i₀ ν0 i) := fun i => by
              by_cases hi : i = i₀
              · subst hi; simpa using hν0
              · rw [Function.update_of_ne hi]; exact hprob i
            have hmp2 := measurePreserving_piFinSuccAbove (Function.update μs i₀ ν0) i₀
            have hinv2 := hmp2.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀)
            rw [← hinv2.integral_comp']
            have hint2 : Integrable (fun p : ℝ × (Fin m → ℝ) => F (insNth i₀ p.1 p.2))
                ((Function.update μs i₀ ν0 i₀).prod
                  (Measure.pi fun j : Fin m => Function.update μs i₀ ν0 (i₀.succAbove j))) := by
              have hcomp : Measurable (fun p : ℝ × (Fin m → ℝ) => insNth i₀ p.1 p.2) :=
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm.measurable
              refine Integrable.mono' (integrable_const 1)
                (hFm.comp hcomp).aestronglyMeasurable (ae_of_all _ fun p => hFb _)
            change ∫ t, g t ∂ν0 = ∫ p : ℝ × (Fin m → ℝ), F (insNth i₀ p.1 p.2) ∂_
            rw [integral_prod _ hint2, Function.update_self]
            have hrest : (fun j : Fin m => Function.update μs i₀ ν0 (i₀.succAbove j)) =
                fun j : Fin m => μs (i₀.succAbove j) := by
              funext j; exact Function.update_of_ne (Fin.succAbove_ne i₀ j) ν0 μs
            rw [hrest]
          refine decomp_le_of_twopoint hρ_nn hρ_int hρ_mean hgm hgb ?_ ?_
          · -- g 1 ≤ α via twoPointLaw 0 1 = dirac 1
            have : IsProbabilityMeasure (twoPointLaw 0 1) :=
              isProbabilityMeasure_twoPointLaw le_rfl zero_lt_one
            have hg1 : g 1 = ∫ t, g t ∂twoPointLaw 0 1 := by
              rw [twoPointLaw_dirac_one, integral_dirac' _ _ hgm.stronglyMeasurable]
            rw [hg1, hpeel_upd (twoPointLaw 0 1)]
            refine ih (Function.update μs i₀ (twoPointLaw 0 1)) (fun i => by
              by_cases hi : i = i₀
              · subst hi; simp; infer_instance
              · rw [Function.update_of_ne hi]; exact hprob i) (fun i => ?_)
            by_cases hi : i = i₀
            · subst hi; right; exact ⟨0, 1, le_rfl, zero_le_one, zero_lt_one, by simp⟩
            · rw [Function.update_of_ne hi]
              rcases hspec i with ⟨hlt, hEq⟩ | htp
              · left; refine ⟨?_, hEq⟩
                have hne : i.val ≠ k := fun h => hi (Fin.ext h)
                omega
              · right; exact htp
          · -- Two-point average ≤ α via twoPointLaw (1 - x) (y - 1)
            intro x y hx0 hx1 hy1
            set γ0 : ℝ := 1 - x
            set β0 : ℝ := y - 1
            have hγ0_nn : 0 ≤ γ0 := by linarith
            have hγ0_le : γ0 ≤ 1 := by linarith
            have hβ0_pos : 0 < β0 := by linarith
            have : IsProbabilityMeasure (twoPointLaw γ0 β0) :=
              isProbabilityMeasure_twoPointLaw hγ0_nn hβ0_pos
            have havg : ((y - 1) / (y - x)) * g x + ((1 - x) / (y - x)) * g y =
                ∫ t, g t ∂twoPointLaw γ0 β0 := by
              rw [integral_twoPointLaw hγ0_nn hβ0_pos hgm]
              have e1 : γ0 + β0 = y - x := by simp only [γ0, β0]; ring
              have e2 : 1 + β0 = y := by simp only [β0]; ring
              have e3 : 1 - γ0 = x := by simp only [γ0]; ring
              rw [e1, e2, e3]; ring
            rw [havg, hpeel_upd (twoPointLaw γ0 β0)]
            refine ih (Function.update μs i₀ (twoPointLaw γ0 β0)) (fun i => by
              by_cases hi : i = i₀
              · subst hi; simp; infer_instance
              · rw [Function.update_of_ne hi]; exact hprob i) (fun i => ?_)
            by_cases hi : i = i₀
            · subst hi; right; exact ⟨γ0, β0, hγ0_nn, hγ0_le, hβ0_pos, by simp⟩
            · rw [Function.update_of_ne hi]
              rcases hspec i with ⟨hlt, hEq⟩ | htp
              · left; refine ⟨?_, hEq⟩
                have hne : i.val ≠ k := fun h => hi (Fin.ext h)
                omega
              · right; exact htp
        · -- Coordinate i₀ is already two-point: IH applies directly!
          refine ih μs hprob fun i => ?_
          by_cases hi : i = i₀
          · subst hi; right; exact htp0
          · rcases hspec i with ⟨hlt, hEq⟩ | htp
            · left; refine ⟨?_, hEq⟩
              have hne : i.val ≠ k := fun h => hi (Fin.ext h)
              omega
            · right; exact htp
      · -- k ≥ n: all i.val < n ≤ k already satisfied!
        refine ih μs hprob fun i => ?_
        rcases hspec i with ⟨_, hEq⟩ | htp
        · left; exact ⟨by omega, hEq⟩
        · right; exact htp
  have hfinal := hind n (fun _ => ρ) (fun _ => inferInstance) (fun i => Or.inl ⟨i.isLt, rfl⟩)
  have hms : MeasurableSet {y : Fin n → ℝ | K_exp y ≤ α} :=
    measurableSet_Iic.preimage (measurable_K_exp n)
  have hF_ind : F = Set.indicator {y : Fin n → ℝ | K_exp y ≤ α} (fun _ => (1 : ℝ)) := by
    ext y; by_cases h : K_exp y ≤ α <;> simp [F, Set.indicator, h]
  rw [hF_ind, integral_indicator_const _ hms, smul_eq_mul, mul_one, Measure.real] at hfinal
  have hne : (Measure.pi fun _ : Fin n => ρ) {y : Fin n → ℝ | K_exp y ≤ α} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hfinal

end Mixture
/-! ### Part 4: Order Statistics, Dirichlet-Spacings = Normalized Exponentials Bridge, and Main Theorem -/

section Bridge

open OMA.S_arxiv_1905_06208

lemma perm_exists_equiv {α : Type*} : ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.val] = l₂[(e i).val] := by
  intro l₁ l₂ hp
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (a :: l₁).length ≃ Fin (a :: l₂).length :=
      { toFun := fun i => Fin.cases 0 (fun j => (e j).succ) i
        invFun := fun i => Fin.cases 0 (fun j => (e.symm j).succ) i
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨e', fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact he j
  | @swap x y l =>
    let e' : Fin (x :: y :: l).length ≃ Fin (y :: x :: l).length :=
      Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2))
    refine ⟨e', fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    rcases k with _ | _ | k
    · rfl
    · rfl
    · have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 0 := by intro h; simp [Fin.ext_iff] at h
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 1 := by intro h; simp [Fin.ext_iff] at h
      have heval : e' ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp [heval]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, he1⟩ := ih1
    obtain ⟨e2, he2⟩ := ih2
    exact ⟨e1.trans e2, fun i => (he1 i).trans (he2 (e1 i))⟩

lemma ordered_perm (n : ℕ) (x : Fin n → ℝ) :
    (ordered n x).Perm (List.ofFn x) := by
  classical
  unfold ordered
  exact List.mergeSort_perm _ _

lemma ordered_length (n : ℕ) (x : Fin n → ℝ) :
    (ordered n x).length = n := by
  rw [(ordered_perm n x).length_eq, List.length_ofFn]

lemma ordered_sorted (n : ℕ) (x : Fin n → ℝ) :
    (ordered n x).Pairwise (· ≤ ·) := by
  classical
  unfold ordered
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    (List.ofFn x)
  exact h.imp (by intro a b hab; simpa using hab)

lemma exists_perm_ordered (n : ℕ) (x : Fin n → ℝ) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, (ordered n x)[i.val]?.getD 0 = x (τ i) := by
  obtain ⟨e, he⟩ := perm_exists_equiv (ordered_perm n x)
  have hl1 : (ordered n x).length = n := ordered_length n x
  have hl2 : (List.ofFn x).length = n := List.length_ofFn
  let τ : Equiv.Perm (Fin n) := (Fin.castOrderIso hl1.symm).toEquiv.trans (e.trans (Fin.castOrderIso hl2).toEquiv)
  refine ⟨τ, fun i => ?_⟩
  have hi : i.val < (ordered n x).length := by rw [hl1]; exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  have h1 := he (Fin.castOrderIso hl1.symm i)
  have h2 : (List.ofFn x)[(e (Fin.castOrderIso hl1.symm i)).val] = x (τ i) := by
    rw [List.getElem_ofFn]
    rfl
  exact h1.trans h2

lemma ofFn_comp_perm {α : Type*} {n : ℕ} (u : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (u ∘ σ)).Perm (List.ofFn u) := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hcount : ∀ f : Fin n → α, (List.ofFn f).count a = (Finset.univ.filter (fun i : Fin n => f i = a)).card := by
    intro f
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    have h1 : (List.ofFn f).length = n := List.length_ofFn
    -- prove by induction on n
    clear u σ
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.filter_cons, Fin.univ_succ, Finset.filter_cons]
      have htail : (Finset.filter (fun i : Fin (m + 1) => f i = a)
          (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩)).card =
          (Finset.filter (fun j : Fin m => f j.succ = a) Finset.univ).card := by
        refine Finset.card_bij (fun x hx => x.pred (by
          have hxs := (Finset.mem_filter.mp hx).1
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hxs
          obtain ⟨j, _, rfl⟩ := hxs
          exact Fin.succ_ne_zero j)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Fin.succ_pred]; exact (Finset.mem_filter.mp hx).2
        · intro x1 hx1 x2 hx2 heq
          have := congrArg Fin.succ heq
          rwa [Fin.succ_pred, Fin.succ_pred] at this
        · intro j hj
          refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩,
            (Finset.mem_filter.mp hj).2⟩, by simp⟩
      by_cases h0 : f 0 = a
      · simp only [h0, beq_self_eq_true, ↓reduceIte, List.length_cons, Finset.card_cons]
        rw [htail, ih (fun j => f j.succ) List.length_ofFn]
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, h0]
        rw [htail, ih (fun j => f j.succ) List.length_ofFn]
  rw [hcount (u ∘ σ), hcount u]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro i1 _ i2 _ heq; exact σ.injective heq
  · intro j hj; refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

lemma ordered_eq_ofFn_of_monotone {n : ℕ} (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hmono : Monotone (u ∘ σ)) :
    ordered n u = List.ofFn (u ∘ σ) := by
  have hperm : (ordered n u).Perm (List.ofFn (u ∘ σ)) :=
    (ordered_perm n u).trans (ofFn_comp_perm u σ).symm
  have hpw1 : (ordered n u).Pairwise (· ≤ ·) := ordered_sorted n u
  have hpw2 : (List.ofFn (u ∘ σ)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hmono (by exact Fin.mk_le_mk.mpr (le_of_lt hij))
  exact hperm.eq_of_pairwise' hpw1 hpw2

lemma continuous_ordered_get (n : ℕ) (i : Fin n) :
    Continuous (fun u : Fin n → ℝ => (ordered n u)[i.val]?.getD 0) := by
  rw [continuous_iff_isClosed]
  intro F hF
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ => {u | ∀ a b : Fin n, a ≤ b → u (σ a) ≤ u (σ b)}
  have hC_closed : ∀ σ : Equiv.Perm (Fin n), IsClosed (C σ) := fun σ => by
    have heq : C σ = ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a ≤ b), {u : Fin n → ℝ | u (σ a) ≤ u (σ b)} := by
      ext u; simp [C]
    rw [heq]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_apply (σ a)) (continuous_apply (σ b))
  have hpre : (fun u : Fin n → ℝ => (ordered n u)[i.val]?.getD 0) ⁻¹' F =
      ⋃ σ : Equiv.Perm (Fin n), (C σ ∩ (fun u : Fin n → ℝ => u (σ i)) ⁻¹' F) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hu
      obtain ⟨σ, hσ⟩ := exists_perm_ordered n u
      refine ⟨σ, ?_, ?_⟩
      · intro a b hab
        rw [← hσ a, ← hσ b]
        have ha : a.val < (ordered n u).length := by rw [ordered_length]; exact a.isLt
        have hb : b.val < (ordered n u).length := by rw [ordered_length]; exact b.isLt
        rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some, Option.getD_some]
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp (ordered_sorted n u) a.val b.val ha hb hlt
      · rwa [← hσ i]
    · rintro ⟨σ, hC, hFσ⟩
      have hord := ordered_eq_ofFn_of_monotone u σ (fun a b hab => hC a b hab)
      have hi : i.val < (List.ofFn (u ∘ σ)).length := by rw [List.length_ofFn]; exact i.isLt
      rw [hord, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
      exact hFσ
  rw [hpre]
  exact isClosed_iUnion_of_finite fun σ => (hC_closed σ).inter (hF.preimage (continuous_apply (σ i)))

lemma measurable_inducedMean (n : ℕ) (x : Fin n → ℝ) :
    Measurable (inducedMean n x) := by
  unfold inducedMean
  refine measurable_const.sub (Finset.measurable_sum _ fun i _ => ?_)
  exact (continuous_ordered_get n i).measurable.mul measurable_const

/-! ### Summation by parts and [0, 1] bounds on `inducedMean` -/

def spacings {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val = 0 then v i else v i - v ⟨i.val - 1, by omega⟩

def lastSpacing {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  1 - v ⟨n - 1, by omega⟩

lemma sum_spacings {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    lastSpacing hn v + ∑ i : Fin n, spacings v i = 1 := by
  have htel : ∀ k (hk : k ≤ n),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), spacings v i =
        if h0 : k = 0 then 0 else v ⟨k - 1, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hflt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp
      rw [hflt, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hk)]
      by_cases hk0 : k = 0
      · subst hk0; simp [spacings]
      · simp only [hk0, ↓reduceDIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
        simp only [spacings, hk0, ↓reduceDIte]
        ring
  have htot := htel n le_rfl
  have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [huniv, dif_neg (Nat.ne_of_gt hn)] at htot
  rw [htot, lastSpacing]; ring

lemma inducedMean_sub_eq {n : ℕ} (hn : 0 < n) (x u : Fin n → ℝ) (μ : ℝ) :
    let z : Fin n → ℝ := fun i => (ordered n x)[i.val]?.getD 0
    let v : Fin n → ℝ := fun i => (ordered n u)[i.val]?.getD 0
    inducedMean n x u - μ =
      (1 - μ) * lastSpacing hn v + ∑ i : Fin n, (z i - μ) * spacings v i := by
  intro z v
  -- First prove the summation by parts identity:
  -- 1 - ∑ i : Fin n, v i * (z_{i+1} - z_i) = (1 - v_{n-1}) + ∑ i : Fin n, spacings v i * z i
  let zExt : ℕ → ℝ := fun k => if hk : k < n then z ⟨k, hk⟩ else 1
  have hzExt_eq : ∀ i : Fin n, (ordered n x)[i.val + 1]?.getD 1 = zExt (i.val + 1) := fun i => by
    by_cases h : i.val + 1 < n
    · have hl : i.val + 1 < (ordered n x).length := by rw [ordered_length]; exact h
      rw [List.getElem?_eq_getElem hl, Option.getD_some]
      simp only [zExt, h, ↓reduceDIte, z]
      rw [List.getElem?_eq_getElem hl, Option.getD_some]
    · have hl : (ordered n x).length ≤ i.val + 1 := by rw [ordered_length]; omega
      rw [List.getElem?_eq_none hl, Option.getD_none]
      simp [zExt, h]
  have hsbp : ∀ k (hk : k ≤ n),
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), spacings v i * z i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i * (zExt (i.val + 1) - z i)) =
      if h0 : k = 0 then 0 else v ⟨k - 1, by omega⟩ * zExt k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hflt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp
      rw [hflt, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hih := ih (Nat.le_of_succ_le hk)
      by_cases hk0 : k = 0
      · subst hk0
        have hemp : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
          ext i; simp
        simp only [hemp, Finset.sum_empty, add_zero, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        simp only [spacings, ↓reduceDIte]
        ring
      · simp only [hk0, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hih ⊢
        have hklt : k < n := hk
        have hz_k : zExt k = z ⟨k, hklt⟩ := by simp [zExt, hklt]
        rw [hz_k] at hih
        have hsp_k : spacings v ⟨k, hk⟩ = v ⟨k, hk⟩ - v ⟨k - 1, by omega⟩ := by
          simp [spacings, hk0]
        rw [hsp_k]
        linear_combination hih
  have htot := hsbp n le_rfl
  have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [huniv, dif_neg (Nat.ne_of_gt hn)] at htot
  have hzExt_n : zExt n = 1 := by simp [zExt]
  rw [hzExt_n, mul_one] at htot
  have hind_eq : inducedMean n x u = lastSpacing hn v + ∑ i : Fin n, z i * spacings v i := by
    unfold inducedMean
    dsimp only
    have hsum_eq : ∑ i : Fin n, (ordered n u)[i.val]?.getD 0 *
        ((ordered n x)[i.val + 1]?.getD 1 - (ordered n x)[i.val]?.getD 0) =
        ∑ i : Fin n, v i * (zExt (i.val + 1) - z i) :=
      Finset.sum_congr rfl fun i _ => by rw [hzExt_eq i]
    rw [hsum_eq, lastSpacing]
    have hcomm : ∑ i : Fin n, z i * spacings v i = ∑ i : Fin n, spacings v i * z i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    linarith
  have hsp1 := sum_spacings hn v
  rw [hind_eq]
  have hsum_split : ∑ i : Fin n, (z i - μ) * spacings v i =
      (∑ i : Fin n, z i * spacings v i) - μ * ∑ i : Fin n, spacings v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_split]
  linear_combination μ * hsp1

lemma ordered_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    (ordered n x)[i.val]?.getD 0 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨τ, hτ⟩ := exists_perm_ordered n x
  rw [hτ i]
  exact hx (τ i)

lemma inducedMean_mem_Icc {n : ℕ} (hn : 0 < n) {x u : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    inducedMean n x u ∈ Set.Icc (0 : ℝ) 1 := by
  set z : Fin n → ℝ := fun i => (ordered n x)[i.val]?.getD 0
  set v : Fin n → ℝ := fun i => (ordered n u)[i.val]?.getD 0
  have hsp_nn : ∀ i : Fin n, 0 ≤ spacings v i := fun i => by
    unfold spacings
    split_ifs with h0
    · exact (ordered_mem_Icc hu i).1
    · have hlt : i.val - 1 < i.val := by omega
      have h1 : i.val - 1 < (ordered n u).length := by rw [ordered_length]; omega
      have h2 : i.val < (ordered n u).length := by rw [ordered_length]; exact i.isLt
      have hle := List.pairwise_iff_getElem.mp (ordered_sorted n u) (i.val - 1) i.val h1 h2 hlt
      simp only [v, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
      linarith
  have hlast_nn : 0 ≤ lastSpacing hn v := by
    unfold lastSpacing
    linarith [(ordered_mem_Icc hu ⟨n - 1, by omega⟩).2]
  have h0 := inducedMean_sub_eq hn x u 0
  have h1 := inducedMean_sub_eq hn x u 1
  simp only [sub_zero, one_mul, sub_self, zero_mul, zero_add] at h0 h1
  constructor
  · rw [h0]
    refine add_nonneg hlast_nn (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (ordered_mem_Icc hx i).1 (hsp_nn i)
  · have hle0 : inducedMean n x u - 1 ≤ 0 := by
      rw [h1]
      refine Finset.sum_nonpos fun i _ => ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(ordered_mem_Icc hx i).2]) (hsp_nn i)
    linarith

/-! ### Measure-Preserving Shears, Permutations, and Measure-Zero Hyperplanes -/

lemma volume_fin_eq_pi (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) := rfl

lemma measurePreserving_volume_piFinSuccAbove {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
      (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i

lemma measurePreserving_pi_perm {m : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun e : Fin m → ℝ => e ∘ σ)
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => μ) σ.symm
  convert h using 1
  ext e i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma volume_coord_eq_const {n : ℕ} (i : Fin n) (a : ℝ) :
    (volume : Measure (Fin n → ℝ)) {u | u i = a} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, Nat.sub_add_cancel (Fin.pos i) |>.symm⟩
  have hmp := measurePreserving_volume_piFinSuccAbove i
  have hpre : {u : Fin (m + 1) → ℝ | u i = a} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i) ⁻¹' ({a} ×ˢ Set.univ) := by
    ext u; simp [MeasurableEquiv.piFinSuccAbove_apply]
  rw [hpre, hmp.measure_preimage ((measurableSet_singleton a).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_two_coords_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {u | u i = u j} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, Nat.sub_add_cancel (Fin.pos i) |>.symm⟩
  have hmp := measurePreserving_volume_piFinSuccAbove i
  obtain ⟨j', rfl⟩ : ∃ j' : Fin m, i.succAbove j' = j := Fin.exists_succAbove_eq hij.symm
  have hpre : {u : Fin (m + 1) → ℝ | u i = u (i.succAbove j')} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i) ⁻¹'
        {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} := by
    ext u; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth]
  have hms : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet, Measure.prod_apply_symm hms]
  have hzero : ∀ v : Fin m → ℝ,
      (volume : Measure ℝ) ((fun t : ℝ => (t, v)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'}) = 0 := fun v => by
    have heq : (fun t : ℝ => (t, v)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} = {v j'} := by
      ext t; simp
    rw [heq, Real.volume_singleton]
  simp [hzero]

def partialSums {n : ℕ} (d : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, if j ≤ i then d j else 0

def shearStep {n : ℕ} (k : Fin n) (hk : 0 < k.val) (v : Fin n → ℝ) : Fin n → ℝ :=
  Function.update v k (v k + v ⟨k.val - 1, by omega⟩)

lemma measurePreserving_shearStep {n : ℕ} (k : Fin n) (hk : 0 < k.val) :
    MeasurePreserving (shearStep k hk) (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, Nat.sub_add_cancel (Fin.pos k) |>.symm⟩
  have hmeas : Measurable (shearStep k hk) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold shearStep
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]
      exact (measurable_pi_apply _).add (measurable_pi_apply _)
    · simp only [Function.update_of_ne hi]
      exact measurable_pi_apply i
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hmp := measurePreserving_volume_piFinSuccAbove k
  have hinv := hmp.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have hne : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ≠ k := by intro h; simp [Fin.ext_iff] at h; omega
  obtain ⟨kprev, hkprev⟩ : ∃ kprev : Fin m, k.succAbove kprev = ⟨k.val - 1, by omega⟩ :=
    Fin.exists_succAbove_eq hne
  rw [← hinv.measure_preimage (hs.preimage hmeas).nullMeasurableSet,
    ← hinv.measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply_symm ((hs.preimage hmeas).preimage e.measurable),
    Measure.prod_apply_symm (hs.preimage e.measurable)]
  refine lintegral_congr fun v' => ?_
  have hpre : (fun t : ℝ => (t, v')) ⁻¹' (e ⁻¹' (shearStep k hk ⁻¹' s)) =
      (fun t : ℝ => t + v' kprev) ⁻¹' ((fun t : ℝ => (t, v')) ⁻¹' (e ⁻¹' s)) := by
    ext t
    simp only [Set.mem_preimage]
    have hEq : shearStep k hk (e (t, v')) = e (t + v' kprev, v') := by
      ext i
      by_cases hi : i = k
      · subst hi
        simp only [shearStep, Function.update_self, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [← hkprev]
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      · simp only [shearStep, Function.update_of_ne hi, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    rw [hEq]
  rw [hpre]
  have hms_slice : MeasurableSet ((fun t : ℝ => (t, v')) ⁻¹' (e ⁻¹' s)) :=
    (hs.preimage e.measurable).preimage (measurable_id.prodMk measurable_const)
  exact (measurePreserving_add_right volume (v' kprev)).measure_preimage hms_slice.nullMeasurableSet

lemma measurePreserving_partialSums (n : ℕ) :
    MeasurePreserving (@partialSums n) (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) := by
  let prefixPS : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun r d i =>
    if i.val < r then ∑ j : Fin n, if j ≤ i then d j else 0 else d i
  have hind : ∀ r ≤ n, MeasurePreserving (prefixPS r) volume volume := by
    intro r hr
    induction r with
    | zero =>
      have heq : prefixPS 0 = id := by ext d i; simp [prefixPS]
      rw [heq]; exact MeasurePreserving.id _
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        have heq : prefixPS 1 = id := by
          ext d i
          simp only [prefixPS, id_eq]
          split_ifs with hi
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              have hnot : ¬ (j ≤ i) := by
                intro hle
                have hval : j.val ≤ i.val := hle
                exact hj (Fin.ext (by omega))
              simp [hnot]
            · simp
          · rfl
        rw [heq]; exact MeasurePreserving.id _
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hcomp : prefixPS (r + 1) = shearStep ⟨r, hr⟩ hr_pos ∘ prefixPS r := by
          ext d i
          simp only [Function.comp_apply, shearStep, prefixPS]
          by_cases hik : i = ⟨r, hr⟩
          · subst hik
            simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte, lt_irrefl,
              show r - 1 < r by omega]
            have hsplit : (∑ j : Fin n, if j ≤ ⟨r, hr⟩ then d j else 0) =
                d ⟨r, hr⟩ + ∑ j : Fin n, if j ≤ ⟨r - 1, by omega⟩ then d j else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin n)), if_pos le_rfl]
              congr 1
              rw [← Finset.add_sum_erase _ (fun j : Fin n => if j ≤ ⟨r - 1, by omega⟩ then d j else 0)
                (Finset.mem_univ (⟨r, hr⟩ : Fin n))]
              have hnot : ¬ ((⟨r, hr⟩ : Fin n) ≤ ⟨r - 1, by omega⟩) := by
                simp only [Fin.le_iff_val_le_val]; omega
              rw [if_neg hnot, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j ≠ ⟨r, hr⟩ := (Finset.mem_erase.mp hj).1
              have hiff : j ≤ ⟨r, hr⟩ ↔ j ≤ ⟨r - 1, by omega⟩ := by
                simp only [Fin.le_iff_val_le_val]
                have : j.val ≠ r := fun h => hne (Fin.ext h)
                omega
              by_cases h : j ≤ ⟨r - 1, by omega⟩
              · simp [h, hiff.mpr h]
              · simp [h, mt hiff.mp h]
            rw [hsplit]
          · rw [Function.update_of_ne hik]
            have hne : i.val ≠ r := fun h => hik (Fin.ext h)
            have hiff : i.val < r + 1 ↔ i.val < r := by omega
            by_cases h : i.val < r
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]
        rw [hcomp]
        exact (measurePreserving_shearStep ⟨r, hr⟩ hr_pos).comp (ih (Nat.le_of_succ_le hr))
  have heq : @partialSums n = prefixPS n := by
    ext d i; simp [partialSums, prefixPS, i.isLt]
  rw [heq]
  exact hind n le_rfl

/-! ### Steps 4A, 4B, 4C: Uniform Spacings = Standard Simplex = Normalized Exponentials -/

def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {d : Fin n → ℝ | (∀ i, 0 < d i) ∧ ∑ i : Fin n, d i < 1}

def orderedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {v : Fin n → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ i j : Fin n, i < j → v i < v j}

lemma spacings_partialSums {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    spacings (partialSums d) i = d i := by
  unfold spacings partialSums
  split_ifs with h0
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hnot : ¬ (j ≤ i) := by
        intro hle
        have hval : j.val ≤ i.val := hle
        exact hj (Fin.ext (by omega))
      simp [hnot]
    · simp
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have hnot : ¬ (i ≤ ⟨i.val - 1, by omega⟩) := by simp only [Fin.le_iff_val_le_val]; omega
      simp [hnot]
    · intro j _ hji
      have hiff : j ≤ i ↔ j ≤ ⟨i.val - 1, by omega⟩ := by
        simp only [Fin.le_iff_val_le_val]
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        omega
      by_cases h : j ≤ ⟨i.val - 1, by omega⟩
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    · simp

lemma lastSpacing_partialSums {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    lastSpacing hn (partialSums d) = 1 - ∑ i : Fin n, d i := by
  unfold lastSpacing partialSums
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hle : j ≤ ⟨n - 1, by omega⟩ := by simp only [Fin.le_iff_val_le_val]; omega
  simp [hle]

lemma partialSums_preimage_orderedSimplex {n : ℕ} (hn : 0 < n) :
    (@partialSums n) ⁻¹' orderedSimplex n = openSimplex n := by
  ext d
  simp only [Set.mem_preimage, orderedSimplex, openSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hbd, hmono⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [← spacings_partialSums d i]
      unfold spacings
      split_ifs with h0
      · exact (hbd i).1
      · have hlt : (⟨i.val - 1, by omega⟩ : Fin n) < i := by simp only [Fin.lt_iff_val_lt_val]; omega
        linarith [hmono _ _ hlt]
    · have hlast := lastSpacing_partialSums hn d
      unfold lastSpacing at hlast
      linarith [(hbd ⟨n - 1, by omega⟩).2]
  · rintro ⟨hpos, hsum⟩
    have hlt_ps : ∀ i j : Fin n, i < j → partialSums d i < partialSums d j := by
      intro i j hij
      unfold partialSums
      have hle_imp : ∀ k : Fin n, k ≤ i → k ≤ j := fun k hki => le_trans hki hij.le
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · by_cases hki : k ≤ i
        · simp [hki, hle_imp k hki]
        · by_cases hkj : k ≤ j
          · simp [hki, hkj, (hpos k).le]
          · simp [hki, hkj]
      · have hnj : ¬ (j ≤ i) := not_le.mpr hij
        simp [hnj, hpos j]
    refine ⟨fun i => ⟨?_, ?_⟩, hlt_ps⟩
    · unfold partialSums
      have hpos_i : 0 < if i ≤ i then d i else 0 := by simp [hpos i]
      have hnn : ∀ k ∈ Finset.univ.erase i, 0 ≤ if k ≤ i then d k else 0 := fun k _ => by
        split_ifs <;> linarith [hpos k]
      have hsplit := Finset.add_sum_erase Finset.univ (fun k => if k ≤ i then d k else 0) (Finset.mem_univ i)
      linarith [Finset.sum_nonneg hnn]
    · have hle_n : partialSums d i ≤ partialSums d ⟨n - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show i ≤ ⟨n - 1, by omega⟩ from by simp only [Fin.le_iff_val_le_val]; omega) with rfl | hlt
        · exact le_rfl
        · exact (hlt_ps i _ hlt).le
      have hlast := lastSpacing_partialSums hn d
      unfold lastSpacing at hlast
      linarith

lemma expProd_eq_lintegral_exp {m : ℕ} {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    expProd m s = ∫⁻ e : Fin m → ℝ,
      Set.indicator (s ∩ {e | ∀ j, 0 < e j}) (fun e => ENNReal.ofReal (Real.exp (-∑ j : Fin m, e j))) e := by
  induction m with
  | zero =>
    have hvol1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_fin_eq_pi, Measure.pi_univ]; simp
    have hset : s ∩ {e : Fin 0 → ℝ | ∀ j, 0 < e j} = s := by
      ext e; simp
    rw [hset]
    by_cases h0 : (default : Fin 0 → ℝ) ∈ s
    · have hs_univ : s = Set.univ := by
        ext e
        have he : e = default := Subsingleton.elim e default
        rw [he]; exact ⟨fun _ => Set.mem_univ _, fun _ => h0⟩
      rw [hs_univ, measure_univ]
      simp [hvol1]
    · have hs_emp : s = ∅ := by
        ext e
        have he : e = default := Subsingleton.elim e default
        rw [he]; exact ⟨fun h => absurd h h0, fun h => False.elim h⟩
      rw [hs_emp]
      simp
  | succ m ih =>
    have hmpE := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expLaw) 0
    have hmpV := measurePreserving_volume_piFinSuccAbove (m := m) 0
    let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hinvE := hmpE.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have hinvV := hmpV.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have hpre_m : MeasurableSet (e0 ⁻¹' s) := hs.preimage e0.measurable
    unfold expProd
    rw [← hinvE.measure_preimage hs.nullMeasurableSet]
    change (expLaw.prod (expProd m)) (e0 ⁻¹' s) = _
    rw [Measure.prod_apply hpre_m]
    have hslice : ∀ t : ℝ, expProd m ((fun y' : Fin m → ℝ => (t, y')) ⁻¹' (e0 ⁻¹' s)) =
        ∫⁻ y' : Fin m → ℝ, Set.indicator
          (((fun y' => (t, y')) ⁻¹' (e0 ⁻¹' s)) ∩ {y' | ∀ j, 0 < y' j})
          (fun y' => ENNReal.ofReal (Real.exp (-∑ j : Fin m, y' j))) y' := fun t =>
      ih (hpre_m.preimage (measurable_const.prodMk measurable_id))
    simp_rw [hslice]
    rw [expLaw, lintegral_withDensity_eq_lintegral_mul _ measurable_expDensity.ennreal_ofReal]
    swap
    · have hmeas_ind : Measurable (fun p : ℝ × (Fin m → ℝ) =>
          Set.indicator ((e0 ⁻¹' s) ∩ {p | ∀ j : Fin m, 0 < p.2 j})
            (fun p => ENNReal.ofReal (Real.exp (-∑ j : Fin m, p.2 j))) p) := by
        refine Measurable.indicator ?_ (hpre_m.inter ?_)
        · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
            (measurable_pi_apply j).comp measurable_snd).neg).ennreal_ofReal
        · have : {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j} =
              ⋂ j : Fin m, (fun p : ℝ × (Fin m → ℝ) => p.2 j) ⁻¹' Set.Ioi 0 := by ext p; simp
          rw [this]
          exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage ((measurable_pi_apply j).comp measurable_snd)
      have hfn_eq : (fun t : ℝ => ∫⁻ y' : Fin m → ℝ, Set.indicator
          (((fun y' => (t, y')) ⁻¹' (e0 ⁻¹' s)) ∩ {y' | ∀ j, 0 < y' j})
          (fun y' => ENNReal.ofReal (Real.exp (-∑ j : Fin m, y' j))) y') =
          fun t => ∫⁻ y' : Fin m → ℝ, Set.indicator ((e0 ⁻¹' s) ∩ {p | ∀ j : Fin m, 0 < p.2 j})
            (fun p => ENNReal.ofReal (Real.exp (-∑ j : Fin m, p.2 j))) (t, y') := by
        ext t; refine lintegral_congr fun y' => ?_
        by_cases h1 : (t, y') ∈ e0 ⁻¹' s <;> by_cases h2 : ∀ j : Fin m, 0 < y' j <;>
          simp [Set.indicator, h1, h2]
      rw [hfn_eq]
      exact hmeas_ind.lintegral_prod_right'
    rw [← hinvV.lintegral_comp]
    swap
    · refine Measurable.indicator ?_ (hs.inter ?_)
      · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).neg).ennreal_ofReal
      · have : {e : Fin (m + 1) → ℝ | ∀ j, 0 < e j} = ⋂ j : Fin (m + 1), (Function.eval j) ⁻¹' Set.Ioi 0 := by
          ext e; simp
        rw [this]
        exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
    rw [lintegral_prod]
    swap
    · refine Measurable.aemeasurable ?_
      refine (Measurable.indicator ?_ (hs.inter ?_)).comp e0.measurable
      · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).neg).ennreal_ofReal
      · have : {e : Fin (m + 1) → ℝ | ∀ j, 0 < e j} = ⋂ j : Fin (m + 1), (Function.eval j) ⁻¹' Set.Ioi 0 := by
          ext e; simp
        rw [this]
        exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
    refine lintegral_congr_ae ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp [Real.volume_singleton]
    filter_upwards [hne0] with t ht0
    dsimp only [Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y' => ?_
    have hsum : ∑ j : Fin (m + 1), e0 (t, y') j = t + ∑ j : Fin m, y' j := by
      rw [Fin.sum_univ_succ]
      simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hall : (∀ j : Fin (m + 1), 0 < e0 (t, y') j) ↔ (0 < t ∧ ∀ j : Fin m, 0 < y' j) := by
      constructor
      · intro h
        refine ⟨by simpa [e0, MeasurableEquiv.piFinSuccAbove_symm_apply] using h 0, fun j => ?_⟩
        simpa [e0, MeasurableEquiv.piFinSuccAbove_symm_apply] using h j.succ
      · rintro ⟨ht, hy'⟩ j
        cases j using Fin.cases with
        | zero => simpa [e0, MeasurableEquiv.piFinSuccAbove_symm_apply] using ht
        | succ k => simpa [e0, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy' k
    by_cases h1 : e0 (t, y') ∈ s
    · by_cases h2 : ∀ j : Fin m, 0 < y' j
      · by_cases ht : 0 < t
        · have hle : 0 ≤ t := ht.le
          have hall' : ∀ j : Fin (m + 1), 0 < e0 (t, y') j := hall.mpr ⟨ht, h2⟩
          have hmemL : y' ∈ (fun y' => (t, y')) ⁻¹' (e0 ⁻¹' s) ∩ {y' | ∀ j, 0 < y' j} := ⟨h1, h2⟩
          have hmemR : e0 (t, y') ∈ s ∩ {e | ∀ j, 0 < e j} := ⟨h1, hall'⟩
          rw [Set.indicator_of_mem hmemL, Set.indicator_of_mem hmemR]
          simp only [expDensity, hle, ↓reduceIte, hsum]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        · have hlt : ¬ (0 ≤ t) := by
            intro hle; exact ht (lt_of_le_of_ne hle ht0.symm)
          have hnotall : ¬ ∀ j : Fin (m + 1), 0 < e0 (t, y') j := fun h => ht (hall.mp h).1
          have hnotR : e0 (t, y') ∉ s ∩ {e | ∀ j, 0 < e j} := fun h => hnotall h.2
          rw [Set.indicator_of_notMem hnotR]
          simp [expDensity, hlt]
      · have hnotall : ¬ ∀ j : Fin (m + 1), 0 < e0 (t, y') j := fun h => h2 (hall.mp h).2
        have hnotL : y' ∉ (fun y' => (t, y')) ⁻¹' (e0 ⁻¹' s) ∩ {y' | ∀ j, 0 < y' j} := fun h => h2 h.2
        have hnotR : e0 (t, y') ∉ s ∩ {e | ∀ j, 0 < e j} := fun h => hnotall h.2
        rw [Set.indicator_of_notMem hnotL, Set.indicator_of_notMem hnotR, mul_zero]
    · have hnotL : y' ∉ (fun y' => (t, y')) ⁻¹' (e0 ⁻¹' s) ∩ {y' | ∀ j, 0 < y' j} := fun h => h1 h.1
      have hnotR : e0 (t, y') ∉ s ∩ {e | ∀ j, 0 < e j} := fun h => h1 h.1
      rw [Set.indicator_of_notMem hnotL, Set.indicator_of_notMem hnotR, mul_zero]

lemma lintegral_exp_pow_Ioi (n : ℕ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ n) = (n.factorial : ℝ≥0∞) := by
  have hGamma : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.Gamma_eq_integral hpos] at hGamma
  have heq : Set.EqOn (fun s : ℝ => Real.exp (-s) * s ^ (((n : ℝ) + 1) - 1))
      (fun s : ℝ => Real.exp (-s) * s ^ n) (Set.Ioi 0) := by
    intro s hs
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ n) (Set.Ioi 0) volume := by
    have h1 := Real.GammaIntegral_convergent hpos
    exact h1.congr_fun heq measurableSet_Ioi
  have hval : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ n = (n.factorial : ℝ) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi heq]
    exact hGamma
  have hnn : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ Real.exp (-s) * s ^ n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Set.mem_Ioi.mp hs).le n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval, ENNReal.ofReal_natCast]

lemma expProd_eq_fact_simplex {n : ℕ} (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    expProd (n + 1) {e : Fin (n + 1) → ℝ | 0 ≤ ∑ j : Fin (n + 1), c j * e j} =
      (n.factorial : ℝ≥0∞) *
        volume (openSimplex n ∩ {d : Fin n → ℝ |
          0 ≤ c (Fin.last n) * (1 - ∑ i : Fin n, d i) + ∑ i : Fin n, c i.castSucc * d i}) := by
  set S : Set (Fin (n + 1) → ℝ) := {e | 0 ≤ ∑ j : Fin (n + 1), c j * e j}
  set A : Set (Fin n → ℝ) := openSimplex n ∩ {d |
    0 ≤ c (Fin.last n) * (1 - ∑ i : Fin n, d i) + ∑ i : Fin n, c i.castSucc * d i}
  have hSms : MeasurableSet S := measurableSet_Ici.preimage (measurable_linSum c)
  have hAms : MeasurableSet A := by
    refine (MeasurableSet.inter ?_ ?_).inter ?_
    · have h1 : {d : Fin n → ℝ | ∀ i, 0 < d i} = ⋂ i : Fin n, (Function.eval i) ⁻¹' Set.Ioi 0 := by ext d; simp
      change MeasurableSet {d : Fin n → ℝ | ∀ i, 0 < d i}
      rw [h1]; exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)
    · exact measurableSet_Iio.preimage (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    · exact measurableSet_Ici.preimage ((measurable_const.mul (measurable_const.sub
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))).add
        (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)))
  rw [expProd_eq_lintegral_exp hSms]
  -- Peel off coordinate Fin.last n on volume
  have hmpV := measurePreserving_volume_piFinSuccAbove (m := n) (Fin.last n)
  let eL := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hinvV := hmpV.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  have hF_meas : Measurable (Set.indicator (S ∩ {e | ∀ j, 0 < e j})
      (fun e => ENNReal.ofReal (Real.exp (-∑ j : Fin (n + 1), e j)))) := by
    refine Measurable.indicator ?_ (hSms.inter ?_)
    · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).neg).ennreal_ofReal
    · have : {e : Fin (n + 1) → ℝ | ∀ j, 0 < e j} = ⋂ j : Fin (n + 1), (Function.eval j) ⁻¹' Set.Ioi 0 := by
        ext e; simp
      rw [this]; exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
  rw [← hinvV.lintegral_comp hF_meas]
  change ∫⁻ p : ℝ × (Fin n → ℝ), Set.indicator (S ∩ {e | ∀ j, 0 < e j})
      (fun e => ENNReal.ofReal (Real.exp (-∑ j : Fin (n + 1), e j))) (eL p) ∂(volume.prod volume) = _
  rw [lintegral_prod_symm (fun p : ℝ × (Fin n → ℝ) => Set.indicator (S ∩ {e | ∀ j, 0 < e j})
      (fun e => ENNReal.ofReal (Real.exp (-∑ j : Fin (n + 1), e j))) (eL p))
      (hF_meas.comp eL.measurable).aemeasurable]
  -- Translate t -> s - ∑ e' in the inner integral
  have hshift : ∀ e' : Fin n → ℝ,
      ∫⁻ t : ℝ, Set.indicator (S ∩ {e | ∀ j, 0 < e j})
        (fun e => ENNReal.ofReal (Real.exp (-∑ j : Fin (n + 1), e j))) (eL (t, e')) =
      ∫⁻ s : ℝ, Set.indicator {p : ℝ × (Fin n → ℝ) |
        (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
        0 ≤ c (Fin.last n) * (p.1 - ∑ i : Fin n, p.2 i) + ∑ i : Fin n, c i.castSucc * p.2 i}
        (fun p => ENNReal.ofReal (Real.exp (-p.1))) (s, e') := by
    intro e'
    set σe : ℝ := ∑ i : Fin n, e' i
    rw [← lintegral_sub_right_eq_self _ σe]
    refine lintegral_congr fun s => ?_
    have hlast : eL (s - σe, e') (Fin.last n) = s - σe := by
      simp [eL, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    have hcast : ∀ i : Fin n, eL (s - σe, e') i.castSucc = e' i := fun i => by
      have hi : i.castSucc = (Fin.last n).succAbove i := (congrFun Fin.succAbove_last i).symm
      rw [hi]; simp [eL, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    have hsum_e : ∑ j : Fin (n + 1), eL (s - σe, e') j = s := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [hlast, hcast]; simp [σe]
    have hlin : ∑ j : Fin (n + 1), c j * eL (s - σe, e') j =
        c (Fin.last n) * (s - σe) + ∑ i : Fin n, c i.castSucc * e' i := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [hlast, hcast]; ring
    have hall : (∀ j : Fin (n + 1), 0 < eL (s - σe, e') j) ↔ ((∀ i : Fin n, 0 < e' i) ∧ σe < s) := by
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · simpa [hcast i] using h i.castSucc
        · have h2 := h (Fin.last n)
          rw [hlast] at h2
          linarith
      · rintro ⟨he', hlt⟩ j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hlast]; linarith
        · rw [hcast i]; exact he' i
    have hiff : (eL (s - σe, e') ∈ S ∩ {e | ∀ j, 0 < e j}) ↔
        ((∀ i : Fin n, 0 < e' i) ∧ σe < s ∧
          0 ≤ c (Fin.last n) * (s - σe) + ∑ i : Fin n, c i.castSucc * e' i) := by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, hlin, hall]
      tauto
    by_cases h : (∀ i : Fin n, 0 < e' i) ∧ σe < s ∧
        0 ≤ c (Fin.last n) * (s - σe) + ∑ i : Fin n, c i.castSucc * e' i
    · have h' := hiff.mpr h
      simp [Set.indicator, h, h', hsum_e, σe]
    · have h' := mt hiff.mp h
      simp [Set.indicator, h, h', σe]
  simp_rw [hshift]
  -- Swap e' and s via Tonelli!
  let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
    Set.indicator {p : ℝ × (Fin n → ℝ) |
      (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
      0 ≤ c (Fin.last n) * (p.1 - ∑ i : Fin n, p.2 i) + ∑ i : Fin n, c i.castSucc * p.2 i}
      (fun p => ENNReal.ofReal (Real.exp (-p.1)))
  have hGms : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
      0 ≤ c (Fin.last n) * (p.1 - ∑ i : Fin n, p.2 i) + ∑ i : Fin n, c i.castSucc * p.2 i} := by
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · have h1 : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i} =
          ⋂ i : Fin n, (fun p : ℝ × (Fin n → ℝ) => p.2 i) ⁻¹' Set.Ioi 0 := by ext p; simp
      change MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i}
      rw [h1]; exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage ((measurable_pi_apply i).comp measurable_snd)
    · exact measurableSet_lt (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd) measurable_fst
    · exact measurableSet_Ici.preimage ((measurable_const.mul (measurable_fst.sub
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))).add
        (Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
  have hGm : Measurable G :=
    (Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal.indicator hGms
  rw [lintegral_lintegral_swap (f := fun e' s => G (s, e')) (hGm.comp measurable_swap).aemeasurable]
  -- Evaluate inner integral over e' for each s: vanishes for s ≤ 0, equals exp(-s) * s^n * volume A for s > 0!
  have hinner_eval : ∀ s : ℝ, ∫⁻ e' : Fin n → ℝ, G (s, e') =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun s => ENNReal.ofReal (Real.exp (-s) * s ^ n) * volume A) s := by
    intro s
    by_cases hs : 0 < s
    · open scoped Pointwise in
      have hset_eq : (fun e' : Fin n → ℝ => (s, e')) ⁻¹' {p : ℝ × (Fin n → ℝ) |
          (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
          0 ≤ c (Fin.last n) * (p.1 - ∑ i : Fin n, p.2 i) + ∑ i : Fin n, c i.castSucc * p.2 i} =
          (fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A := by
        ext e'
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, openSimplex, Set.mem_inter_iff,
          Pi.smul_apply, smul_eq_mul]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hpos_iff : (∀ i : Fin n, 0 < e' i) ↔ (∀ i : Fin n, 0 < s⁻¹ * e' i) := by
          constructor <;> intro h i
          · exact mul_pos (inv_pos.mpr hs) (h i)
          · have := mul_pos hs (h i); rwa [← mul_assoc, mul_inv_cancel₀ hs0, one_mul] at this
        have hsum_eq : ∑ i : Fin n, s⁻¹ * e' i = s⁻¹ * ∑ i : Fin n, e' i := (Finset.mul_sum _ _ _).symm
        have hsum_iff : ∑ i : Fin n, e' i < s ↔ ∑ i : Fin n, s⁻¹ * e' i < 1 := by
          rw [hsum_eq, inv_mul_lt_iff₀ hs, mul_one]
        have hlin_eq : c (Fin.last n) * (1 - ∑ i : Fin n, s⁻¹ * e' i) +
            ∑ i : Fin n, c i.castSucc * (s⁻¹ * e' i) =
            s⁻¹ * (c (Fin.last n) * (s - ∑ i : Fin n, e' i) + ∑ i : Fin n, c i.castSucc * e' i) := by
          have h1 : c (Fin.last n) * (1 - s⁻¹ * ∑ i : Fin n, e' i) =
              s⁻¹ * (c (Fin.last n) * (s - ∑ i : Fin n, e' i)) := by field_simp [hs0]
          rw [hsum_eq, h1, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        have hlin_iff : 0 ≤ c (Fin.last n) * (s - ∑ i : Fin n, e' i) + ∑ i : Fin n, c i.castSucc * e' i ↔
            0 ≤ c (Fin.last n) * (1 - ∑ i : Fin n, s⁻¹ * e' i) + ∑ i : Fin n, c i.castSucc * (s⁻¹ * e' i) := by
          rw [hlin_eq]
          exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hs)).symm
        tauto
      have hG_slice : (fun e' : Fin n → ℝ => G (s, e')) =
          Set.indicator ((fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A) (fun _ => ENNReal.ofReal (Real.exp (-s))) := by
        ext e'
        have hmem : e' ∈ (fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A ↔ (s, e') ∈ {p : ℝ × (Fin n → ℝ) |
            (∀ i : Fin n, 0 < p.2 i) ∧ ∑ i : Fin n, p.2 i < p.1 ∧
            0 ≤ c (Fin.last n) * (p.1 - ∑ i : Fin n, p.2 i) + ∑ i : Fin n, c i.castSucc * p.2 i} := by
          rw [← hset_eq]; rfl
        by_cases h : e' ∈ (fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A
        · simp [G, Set.indicator, h, hmem.mp h]
        · simp [G, Set.indicator, h, mt hmem.mpr h]
      have hpre_ms : MeasurableSet ((fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A) :=
        hAms.preimage (measurable_const_smul s⁻¹)
      have hsmul_vol : (volume : Measure (Fin n → ℝ)) ((fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A) =
          ENNReal.ofReal (s ^ n) * volume A := by
        have hpre_eq : (fun e' : Fin n → ℝ => s⁻¹ • e') ⁻¹' A = (s • A : Set (Fin n → ℝ)) := by
          open scoped Pointwise in
          ext e'
          simp [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hs)]
        rw [hpre_eq, Measure.addHaar_smul volume s A, Module.finrank_fin_fun, abs_of_pos (pow_pos hs n)]
      rw [hG_slice, lintegral_indicator_const hpre_ms, hsmul_vol, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp [Set.indicator, hs]
    · have hzero : ∀ e' : Fin n → ℝ, G (s, e') = 0 := fun e' => by
        have hnot : ¬ ((∀ i : Fin n, 0 < e' i) ∧ ∑ i : Fin n, e' i < s ∧
            0 ≤ c (Fin.last n) * (s - ∑ i : Fin n, e' i) + ∑ i : Fin n, c i.castSucc * e' i) := by
          rintro ⟨hpos, hlt, _⟩
          have hsum_pos : 0 < ∑ i : Fin n, e' i :=
            Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          linarith
        simp [G, Set.indicator, hnot]
      simp [hzero, Set.indicator, hs]
  simp_rw [hinner_eval]
  have hm_s : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s) * s ^ n)) :=
    ((Real.measurable_exp.comp measurable_neg).mul (measurable_id.pow_const n)).ennreal_ofReal
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ hm_s, lintegral_exp_pow_Ioi n]

lemma uniform_eq_fact_simplex {n : ℕ} (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin n => uniformLaw)
      {u : Fin n → ℝ |
        0 ≤ c (Fin.last n) * lastSpacing hn (fun i => (ordered n u)[i.val]?.getD 0) +
          ∑ i : Fin n, c i.castSucc * spacings (fun i => (ordered n u)[i.val]?.getD 0) i} =
      (n.factorial : ℝ≥0∞) *
        volume (openSimplex n ∩ {d : Fin n → ℝ |
          0 ≤ c (Fin.last n) * (1 - ∑ i : Fin n, d i) + ∑ i : Fin n, c i.castSucc * d i}) := by
  set E : Set (Fin n → ℝ) := {u : Fin n → ℝ |
    0 ≤ c (Fin.last n) * lastSpacing hn (fun i => (ordered n u)[i.val]?.getD 0) +
      ∑ i : Fin n, c i.castSucc * spacings (fun i => (ordered n u)[i.val]?.getD 0) i}
  set B : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
  have hpi_eq : (Measure.pi fun _ : Fin n => uniformLaw) = (volume : Measure (Fin n → ℝ)).restrict B := by
    unfold uniformLaw
    rw [← Measure.restrict_pi_pi]
    rfl
  rw [hpi_eq, Measure.restrict_apply']
  swap
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  -- Partition B up to a null set into the n! disjoint open simplices S_σ = {u | u ∘ σ ∈ orderedSimplex n}
  let S_perm : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ => (fun u => u ∘ σ) ⁻¹' orderedSimplex n
  have hS_sub : ∀ σ, S_perm σ ⊆ B := fun σ u hu i _ => by
    have h := hu.1 (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    exact ⟨h.1.le, h.2.le⟩
  have hS_disj : Pairwise (Function.onFun Disjoint S_perm) := by
    intro σ₁ σ₂ hne
    change Disjoint (S_perm σ₁) (S_perm σ₂)
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have hord1 := ordered_eq_ofFn_of_monotone u σ₁ (fun a b hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hu1.2 a b hlt).le)
    have hord2 := ordered_eq_ofFn_of_monotone u σ₂ (fun a b hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hu2.2 a b hlt).le)
    have hfn : u ∘ σ₁ = u ∘ σ₂ := by
      ext i
      have hlen1 : i.val < (List.ofFn (u ∘ σ₁)).length := by rw [List.length_ofFn]; exact i.isLt
      have hEq : (List.ofFn (u ∘ σ₁))[i.val] = (List.ofFn (u ∘ σ₂))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by
        simp_rw [← hord1, ← hord2]
      simpa using hEq
    -- Since u ∘ σ₁ is strictly monotone, u is injective, hence σ₁ = σ₂!
    have hinj : Function.Injective (u ∘ σ₁) := fun a b hab => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (hu1.2 a b hlt))
      · rfl
      · exact absurd hab.symm (ne_of_lt (hu1.2 b a hgt))
    have hσeq : σ₁ = σ₂ := by
      apply Equiv.ext
      intro i
      have h1 : (u ∘ σ₁) (σ₁.symm (σ₂ i)) = (u ∘ σ₁) i := by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        have := congrFun hfn i
        simpa [Function.comp_apply] using this.symm
      have h2 := congrArg σ₁ (hinj h1).symm
      simpa using h2
    exact hne hσeq
  have hS_ms : ∀ σ, MeasurableSet (S_perm σ) := fun σ => by
    have hord_ms : MeasurableSet (orderedSimplex n) := by
      refine MeasurableSet.inter ?_ ?_
      · have h1 : {v : Fin n → ℝ | ∀ i, 0 < v i ∧ v i < 1} =
            ⋂ i : Fin n, (Function.eval i) ⁻¹' Set.Ioo 0 1 := by ext v; simp
        change MeasurableSet {v : Fin n → ℝ | ∀ i, 0 < v i ∧ v i < 1}
        rw [h1]; exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
      · have h2 : {v : Fin n → ℝ | ∀ i j : Fin n, i < j → v i < v j} =
            ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {v : Fin n → ℝ | v i < v j} := by ext v; simp
        change MeasurableSet {v : Fin n → ℝ | ∀ i j : Fin n, i < j → v i < v j}
        rw [h2]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    exact hord_ms.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (σ i))
  have hnull_diff : (volume : Measure (Fin n → ℝ)) (B \ ⋃ σ : Equiv.Perm (Fin n), S_perm σ) = 0 := by
    let bad : Set (Fin n → ℝ) :=
      (⋃ i : Fin n, {u | u i = 0}) ∪ (⋃ i : Fin n, {u | u i = 1}) ∪
      (⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {u | u i = u j})
    have hsub : B \ ⋃ σ : Equiv.Perm (Fin n), S_perm σ ⊆ bad := by
      intro u ⟨huB, huU⟩
      by_contra hnotbad
      simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnotbad
      rcases hnotbad with ⟨⟨h0, h1⟩, hneq⟩
      obtain ⟨σ, hσ⟩ := exists_perm_ordered n u
      apply huU
      refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
      refine ⟨fun i => ?_, fun a b hab => ?_⟩
      · have hm := huB (σ i) (Set.mem_univ _)
        exact ⟨lt_of_le_of_ne hm.1 (Ne.symm (h0 (σ i))), lt_of_le_of_ne hm.2 (h1 (σ i))⟩
      · have ha : a.val < (ordered n u).length := by rw [ordered_length]; exact a.isLt
        have hb : b.val < (ordered n u).length := by rw [ordered_length]; exact b.isLt
        have hle : u (σ a) ≤ u (σ b) := by
          rw [← hσ a, ← hσ b, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
            Option.getD_some, Option.getD_some]
          exact List.pairwise_iff_getElem.mp (ordered_sorted n u) a.val b.val ha hb hab
        exact lt_of_le_of_ne hle (hneq (σ a) (σ b) (fun h => ne_of_lt hab (σ.injective h)))
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun i => volume_coord_eq_const i 0
    · exact measure_iUnion_null fun i => volume_coord_eq_const i 1
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_two_coords_eq hij
  have heq_union : volume (E ∩ B) = volume (⋃ σ : Equiv.Perm (Fin n), (E ∩ S_perm σ)) := by
    have hsub : (⋃ σ : Equiv.Perm (Fin n), (E ∩ S_perm σ)) ⊆ E ∩ B := by
      intro u hu
      obtain ⟨σ, hE, hS⟩ := Set.mem_iUnion.mp hu
      exact ⟨hE, hS_sub σ hS⟩
    symm
    refine measure_eq_measure_of_null_sdiff hsub ?_
    refine measure_mono_null ?_ hnull_diff
    intro u ⟨⟨hE, hB⟩, hnot⟩
    refine ⟨hB, fun hU => hnot ?_⟩
    obtain ⟨σ, hS⟩ := Set.mem_iUnion.mp hU
    exact Set.mem_iUnion.mpr ⟨σ, hE, hS⟩
  rw [heq_union, measure_iUnion (fun σ₁ σ₂ hne => (hS_disj hne).mono Set.inter_subset_right Set.inter_subset_right)]
  swap
  · intro σ
    have hEms : MeasurableSet E := by
      have hm_E : Measurable (fun u : Fin n → ℝ =>
          c (Fin.last n) * lastSpacing hn (fun i => (ordered n u)[i.val]?.getD 0) +
          ∑ i : Fin n, c i.castSucc * spacings (fun i => (ordered n u)[i.val]?.getD 0) i) := by
        refine (measurable_const.mul (measurable_const.sub (continuous_ordered_get n ⟨n - 1, by omega⟩).measurable)).add
          (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
        unfold spacings
        split_ifs
        · exact (continuous_ordered_get n i).measurable
        · exact (continuous_ordered_get n i).measurable.sub (continuous_ordered_get n ⟨i.val - 1, by omega⟩).measurable
      exact measurableSet_Ici.preimage hm_E
    exact hEms.inter (hS_ms σ)
  -- Each simplex S_perm σ has identical measure by coordinate permutation!
  set A : Set (Fin n → ℝ) := openSimplex n ∩ {d |
    0 ≤ c (Fin.last n) * (1 - ∑ i : Fin n, d i) + ∑ i : Fin n, c i.castSucc * d i}
  set OrdE : Set (Fin n → ℝ) := orderedSimplex n ∩ {v : Fin n → ℝ |
    0 ≤ c (Fin.last n) * lastSpacing hn v + ∑ i : Fin n, c i.castSucc * spacings v i}
  have hOrdE_ms : MeasurableSet OrdE := by
    refine MeasurableSet.inter ?_ ?_
    · have : orderedSimplex n = (⋂ i : Fin n, (Function.eval i) ⁻¹' Set.Ioo 0 1) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {v : Fin n → ℝ | v i < v j}) := by
        ext v; simp [orderedSimplex]
      rw [this]
      refine MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i))
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    · refine measurableSet_Ici.preimage ((measurable_const.mul (measurable_const.sub (measurable_pi_apply _))).add
        (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_))
      unfold spacings
      split_ifs
      · exact measurable_pi_apply i
      · exact (measurable_pi_apply i).sub (measurable_pi_apply _)
  have hterm : ∀ σ : Equiv.Perm (Fin n), volume (E ∩ S_perm σ) = volume OrdE := fun σ => by
    have hpre : E ∩ S_perm σ = (fun u : Fin n → ℝ => u ∘ σ) ⁻¹' OrdE := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, OrdE, S_perm]
      constructor
      · rintro ⟨hE, hS⟩
        refine ⟨hS, ?_⟩
        have hord := ordered_eq_ofFn_of_monotone u σ (fun a b hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (hS.2 a b hlt).le)
        have hget : (fun i : Fin n => (ordered n u)[i.val]?.getD 0) = u ∘ σ := by
          ext i
          have hi : i.val < (List.ofFn (u ∘ σ)).length := by rw [List.length_ofFn]; exact i.isLt
          rw [hord, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
        simpa [E, hget] using hE
      · rintro ⟨hS, hP⟩
        refine ⟨?_, hS⟩
        have hord := ordered_eq_ofFn_of_monotone u σ (fun a b hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (hS.2 a b hlt).le)
        have hget : (fun i : Fin n => (ordered n u)[i.val]?.getD 0) = u ∘ σ := by
          ext i
          have hi : i.val < (List.ofFn (u ∘ σ)).length := by rw [List.length_ofFn]; exact i.isLt
          rw [hord, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
        simpa [E, hget] using hP
    rw [hpre]
    have hmp := measurePreserving_pi_perm volume σ
    rw [volume_fin_eq_pi]
    exact hmp.measure_preimage hOrdE_ms.nullMeasurableSet
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  -- Finally, partialSums maps A to OrdE measure-preservingly!
  have hpreA : (@partialSums n) ⁻¹' OrdE = A := by
    ext d
    simp only [Set.mem_preimage, OrdE, A, Set.mem_inter_iff]
    constructor
    · rintro ⟨hO, hP⟩
      refine ⟨(Set.ext_iff.mp (partialSums_preimage_orderedSimplex hn) d).mp hO, ?_⟩
      simpa [lastSpacing_partialSums hn d, spacings_partialSums d] using hP
    · rintro ⟨hS, hP⟩
      refine ⟨(Set.ext_iff.mp (partialSums_preimage_orderedSimplex hn) d).mpr hS, ?_⟩
      simpa [lastSpacing_partialSums hn d, spacings_partialSums d] using hP
  rw [← (measurePreserving_partialSums n).measure_preimage hOrdE_ms.nullMeasurableSet, hpreA]

lemma uniform_inducedMean_eq_K_exp {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {μ : ℝ} (hμ : μ < 1) :
    (Measure.pi fun _ : Fin n => uniformLaw) {u : Fin n → ℝ | μ ≤ inducedMean n x u} =
      ENNReal.ofReal (K_exp (fun i => (1 - x i) / (1 - μ))) := by
  set z : Fin n → ℝ := fun i => (ordered n x)[i.val]?.getD 0
  set c : Fin (n + 1) → ℝ := Fin.lastCases (1 - μ) (fun i => z i - μ)
  have hset_eq : {u : Fin n → ℝ | μ ≤ inducedMean n x u} =
      {u : Fin n → ℝ |
        0 ≤ c (Fin.last n) * lastSpacing hn (fun i => (ordered n u)[i.val]?.getD 0) +
          ∑ i : Fin n, c i.castSucc * spacings (fun i => (ordered n u)[i.val]?.getD 0) i} := by
    ext u
    simp only [Set.mem_ofPred_eq, c, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← sub_nonneg, inducedMean_sub_eq hn x u μ]
  rw [hset_eq, uniform_eq_fact_simplex hn c, ← expProd_eq_fact_simplex hn c]
  -- Now permute coordinates of expProd (n + 1) to move Fin.last n -> 0 and unsort z -> x!
  obtain ⟨τ, hτ⟩ := exists_perm_ordered n x
  -- Define σ : Equiv.Perm (Fin (n + 1)) sending:
  --   0 ↦ Fin.last n
  --   i.succ ↦ (τ.symm i).castSucc
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.cases (Fin.last n) (fun i => (τ.symm i).castSucc)
      invFun := Fin.lastCases 0 (fun i => (τ i).succ)
      left_inv := fun j => Fin.cases (by simp) (fun i => by simp) j
      right_inv := fun j => Fin.lastCases (by simp) (fun i => by simp) j }
  have hmp := measurePreserving_pi_perm expLaw σ
  have h1m : 0 < 1 - μ := by linarith
  have h1mne : 1 - μ ≠ 0 := ne_of_gt h1m
  have hpre : {e : Fin (n + 1) → ℝ | 0 ≤ ∑ j : Fin (n + 1), c j * e j} =
      (fun e : Fin (n + 1) → ℝ => e ∘ σ) ⁻¹'
        {e : Fin (n + 1) → ℝ |
          0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - (1 - x i) / (1 - μ)) j * e j} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    have hsum_lhs : ∑ j : Fin (n + 1), c j * e j =
        (1 - μ) * e (Fin.last n) + ∑ i : Fin n, (x (τ i) - μ) * e i.castSucc := by
      rw [Fin.sum_univ_castSucc, add_comm]
      simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [show z i = x (τ i) from hτ i]
    have hsum_rhs : (1 - μ) * ∑ j : Fin (n + 1),
        Fin.cases (1 : ℝ) (fun i => 1 - (1 - x i) / (1 - μ)) j * e (σ j) =
        (1 - μ) * e (Fin.last n) + ∑ i : Fin n, (x (τ i) - μ) * e i.castSucc := by
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp only [Fin.cases_zero, one_mul, Fin.cases_succ, σ, Equiv.coe_fn_mk]
      congr 1
      refine Finset.sum_equiv τ.symm (fun _ => by simp) (fun i _ => ?_)
      simp only [Equiv.apply_symm_apply]
      have hcoef : (1 - μ) * (1 - (1 - x i) / (1 - μ)) = x i - μ := by
        field_simp [h1mne]; ring
      rw [← mul_assoc, hcoef]
    rw [hsum_lhs, ← hsum_rhs]
    exact mul_nonneg_iff_of_pos_left h1m
  have hms_rhs : MeasurableSet {e : Fin (n + 1) → ℝ |
      0 ≤ ∑ j : Fin (n + 1), Fin.cases (1 : ℝ) (fun i => 1 - (1 - x i) / (1 - μ)) j * e j} :=
    measurableSet_Ici.preimage (measurable_linSum _)
  rw [hpre]
  have hpres := hmp.measure_preimage hms_rhs.nullMeasurableSet
  change (expProd (n + 1)) ((fun e => e ∘ σ) ⁻¹' _) = _
  rw [show expProd (n + 1) = Measure.pi (fun _ : Fin (n + 1) => expLaw) from rfl, hpres]
  unfold K_exp linProb
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-! ### Main Theorem: Coverage of the Learned-Miller-Thomas Bound (arXiv:1905.06208 Conjecture 1) -/

lemma lmt_coverage :
    ∀ (n : ℕ), 0 < n → ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi (fun _ : Fin n => ν))
            {x | (∫ t, t ∂ν) ≤ upperBound n α x} := by
  intro n hn ν hprob hν_supp α hα
  -- Case 1: α = 1 is trivial since 1 - 1 = 0
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt1
  · simp
  have h1mα_pos : 0 < 1 - α := by linarith
  -- Mean μ = ∫ t, t ∂ν lies in [0, 1]
  set μ : ℝ := ∫ t, t ∂ν
  have hν_int : Integrable (fun t : ℝ => t) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_id.aestronglyMeasurable ?_
    filter_upwards [hν_supp] with t ht
    rw [Real.norm_of_nonneg ht.1]; exact ht.2
  have hμ_le1 : μ ≤ 1 := by
    have h1 : ∫ _t : ℝ, (1 : ℝ) ∂ν = 1 := by rw [integral_const, probReal_univ, one_smul]
    rw [← h1]
    exact integral_mono_ae hν_int (integrable_const 1) (hν_supp.mono fun t ht => ht.2)
  have hpi_supp : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n => ν), ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => ν) i
    exact hmp.quasiMeasurePreserving.ae hν_supp
  -- Probability measure property of uniformLaw
  haveI : IsProbabilityMeasure uniformLaw := by
    refine ⟨?_⟩
    unfold uniformLaw
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp
  -- Case 2: μ = 1 => t = 1 a.e. under ν, so inducedMean = 1, upperBound ≥ 1 = μ a.e.
  rcases eq_or_lt_of_le hμ_le1 with hμ1 | hμ_lt1
  · have hae1 : ∀ᵐ t ∂ν, t = 1 := by
      have hsub_nn : ∀ᵐ t ∂ν, 0 ≤ 1 - t := hν_supp.mono fun t ht => by linarith [ht.2]
      have hsub_int : Integrable (fun t : ℝ => 1 - t) ν := (integrable_const 1).sub hν_int
      have hsub_0 : ∫ t, (1 - t) ∂ν = 0 := by
        rw [integral_sub (integrable_const 1) hν_int, integral_const, probReal_univ, one_smul]
        linarith
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_0
      filter_upwards [h0] with t ht
      simp only [Pi.zero_apply] at ht
      linarith
    have hpi_1 : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n => ν), ∀ i : Fin n, x i = 1 := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hae1
    have hpi_ge : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n => ν), μ ≤ upperBound n α x := by
      filter_upwards [hpi_1] with x hx
      have hind1 : ∀ u : Fin n → ℝ, inducedMean n x u = 1 := fun u => by
        have hord_get : ∀ i : Fin n, (ordered n x)[i.val]?.getD 0 = 1 := fun i => by
          obtain ⟨τ, hτ⟩ := exists_perm_ordered n x
          rw [hτ i, hx (τ i)]
        have hsub0 := inducedMean_sub_eq hn x u 1
        simp only [sub_self, zero_mul, zero_add] at hsub0
        have hzero : ∑ i : Fin n, ((ordered n x)[i.val]?.getD 0 - 1) *
            spacings (fun i => (ordered n u)[i.val]?.getD 0) i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hord_get i]; ring
        rw [hzero] at hsub0
        linarith
      have hS_eq : {y : ℝ | ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n => uniformLaw) {u | inducedMean n x u ≤ y}} = Set.Ici 1 := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Ici, hind1]
        by_cases hy : 1 ≤ y
        · have huniv : {u : Fin n → ℝ | (1 : ℝ) ≤ y} = Set.univ := by ext u; simp [hy]
          rw [huniv, measure_univ]
          have hle1 : ENNReal.ofReal (1 - α) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hα.1])
          simp [hy, hle1]
        · have hemp : {u : Fin n → ℝ | (1 : ℝ) ≤ y} = ∅ := by ext u; simp [hy]
          rw [hemp, measure_empty]
          have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr h1mα_pos
          simp [hy, not_le.mpr hpos]
      rw [upperBound, hS_eq, csInf_Ici, hμ1]
    have hcompl0 : (Measure.pi fun _ : Fin n => ν) {x | ¬ μ ≤ upperBound n α x} = 0 :=
      ae_iff.mp hpi_ge
    have h1 : (1 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin n => ν) {x | μ ≤ upperBound n α x} := by
      have hunion : {x : Fin n → ℝ | μ ≤ upperBound n α x} ∪ {x | ¬ μ ≤ upperBound n α x} = Set.univ := by
        ext x; simp [le_or_gt]
      have hle := measure_union_le (μ := Measure.pi fun _ : Fin n => ν)
        {x | μ ≤ upperBound n α x} {x | ¬ μ ≤ upperBound n α x}
      rw [hunion, measure_univ, hcompl0, add_zero] at hle
      exact hle
    exact le_trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hα.1])) h1
  -- Case 3: α < 1 and μ < 1 (main case!)
  have h1mμ_pos : 0 < 1 - μ := by linarith
  -- Step A: For any x ∈ [0, 1]^n, upperBound n α x < μ implies K_exp ((1 - x) / (1 - μ)) ≤ α!
  have hsubset : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ upperBound n α x < μ} ⊆
      {x : Fin n → ℝ | K_exp (fun i => (1 - x i) / (1 - μ)) ≤ α} := by
    intro x ⟨hx_supp, hlt⟩
    simp only [Set.mem_ofPred_eq]
    set Sx : Set ℝ := {y : ℝ | ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n => uniformLaw) {u | inducedMean n x u ≤ y}}
    have hu_supp : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi fun _ : Fin n => uniformLaw),
        ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      have h1 : ∀ᵐ t ∂uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 := by
        unfold uniformLaw
        exact ae_restrict_mem measurableSet_Icc
      exact (measurePreserving_eval (fun _ : Fin n => uniformLaw) i).quasiMeasurePreserving.ae h1
    have hSx_ne : Sx.Nonempty := by
      refine ⟨1, ?_⟩
      simp only [Sx, Set.mem_ofPred_eq]
      have hae : ∀ᵐ u ∂(Measure.pi fun _ : Fin n => uniformLaw), inducedMean n x u ≤ 1 :=
        hu_supp.mono fun u hu => (inducedMean_mem_Icc hn hx_supp hu).2
      have hcompl0 : (Measure.pi fun _ : Fin n => uniformLaw) {u | ¬ inducedMean n x u ≤ 1} = 0 :=
        ae_iff.mp hae
      have hunion : {u : Fin n → ℝ | inducedMean n x u ≤ 1} ∪ {u | ¬ inducedMean n x u ≤ 1} = Set.univ := by
        ext u; simp [le_or_gt]
      have hge1 : 1 ≤ (Measure.pi fun _ : Fin n => uniformLaw) {u | inducedMean n x u ≤ 1} := by
        have h := measure_union_le (μ := Measure.pi fun _ : Fin n => uniformLaw)
          {u | inducedMean n x u ≤ 1} {u | ¬ inducedMean n x u ≤ 1}
        rwa [hunion, measure_univ, hcompl0, add_zero] at h
      exact le_trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hα.1])) hge1
    have hSx_bdd : BddBelow Sx := by
      refine ⟨0, fun y hy => ?_⟩
      by_contra hneg
      push Not at hneg
      have hnull : (Measure.pi fun _ : Fin n => uniformLaw) {u | inducedMean n x u ≤ y} = 0 := by
        have hae : ∀ᵐ u ∂(Measure.pi fun _ : Fin n => uniformLaw), ¬ inducedMean n x u ≤ y :=
          hu_supp.mono fun u hu => by linarith [(inducedMean_mem_Icc hn hx_supp hu).1]
        simpa using ae_iff.mp hae
      simp only [Sx, Set.mem_ofPred_eq, hnull] at hy
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr h1mα_pos
      exact not_lt_of_ge hy hpos
    obtain ⟨y, hySx, hy_lt⟩ := (csInf_lt_iff hSx_bdd hSx_ne).mp hlt
    have hle_lt : ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n => uniformLaw) {u | inducedMean n x u < μ} :=
      le_trans hySx (measure_mono fun u hu => lt_of_le_of_lt hu hy_lt)
    have hms_ge : MeasurableSet {u : Fin n → ℝ | μ ≤ inducedMean n x u} :=
      measurableSet_Ici.preimage (measurable_inducedMean n x)
    have hcompl_eq : {u : Fin n → ℝ | μ ≤ inducedMean n x u}ᶜ = {u : Fin n → ℝ | inducedMean n x u < μ} := by
      ext u; simp
    have hpc := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => uniformLaw) hms_ge
    rw [hcompl_eq] at hpc
    have hge_le : (Measure.pi fun _ : Fin n => uniformLaw) {u | μ ≤ inducedMean n x u} ≤ ENNReal.ofReal α := by
      rw [hpc] at hle_lt
      have h1 : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
        rw [← ENNReal.ofReal_add h1mα_pos.le hα.1]; simp
      have h2 := ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _) (prob_le_one) |>.mp hle_lt
      rw [← h1] at h2
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h2
    rw [uniform_inducedMean_eq_K_exp hn x hμ_lt1] at hge_le
    exact (ENNReal.ofReal_le_ofReal_iff hα.1).mp hge_le
  -- Step B: Pushforward ν to mean-one nonnegative law ρ via T(t) = (1 - t) / (1 - μ)
  let T : ℝ → ℝ := fun t => (1 - t) / (1 - μ)
  have hTm : Measurable T := (measurable_const.sub measurable_id).div_const (1 - μ)
  let ρ : Measure ℝ := ν.map T
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hTm.aemeasurable
  have hρ_nn : ∀ᵐ t ∂ρ, 0 ≤ t := by
    rw [ae_map_iff hTm.aemeasurable measurableSet_Ici]
    filter_upwards [hν_supp] with t ht
    exact div_nonneg (by linarith [ht.2]) h1mμ_pos.le
  have hρ_int : Integrable (fun t : ℝ => t) ρ := by
    change Integrable id (ν.map T)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hTm.aemeasurable]
    exact ((integrable_const 1).sub hν_int).div_const (1 - μ)
  have hρ_mean : ∫ t, t ∂ρ = 1 := by
    change ∫ t, id t ∂(ν.map T) = 1
    rw [integral_map hTm.aemeasurable measurable_id.aestronglyMeasurable]
    change ∫ t, (1 - t) / (1 - μ) ∂ν = 1
    rw [integral_div, integral_sub (integrable_const 1) hν_int, integral_const, probReal_univ, one_smul]
    exact div_self (ne_of_gt h1mμ_pos)
  -- Step C: Apply gaffke_general to ρ and pushforward Measure.pi ν under (fun x i => T (x i))
  have hmap_pi : Measure.map (fun x : Fin n → ℝ => fun i => T (x i)) (Measure.pi fun _ : Fin n => ν) =
      Measure.pi fun _ : Fin n => ρ :=
    Measure.pi_map_pi (fun _ => hTm.aemeasurable)
  have hK_le : (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | K_exp (fun i => T (x i)) ≤ α} ≤
      ENNReal.ofReal α := by
    have hmsK : MeasurableSet {y : Fin n → ℝ | K_exp y ≤ α} :=
      measurableSet_Iic.preimage (measurable_K_exp n)
    have hmap_m : Measurable (fun x : Fin n → ℝ => fun i => T (x i)) :=
      measurable_pi_lambda _ fun i => hTm.comp (measurable_pi_apply i)
    have hpre : {x : Fin n → ℝ | K_exp (fun i => T (x i)) ≤ α} =
        (fun x : Fin n → ℝ => fun i => T (x i)) ⁻¹' {y | K_exp y ≤ α} := rfl
    rw [hpre, ← Measure.map_apply hmap_m hmsK, hmap_pi]
    exact gaffke_general hρ_nn hρ_int hρ_mean hα.1
  -- Step D: Combine with a.e. support [0, 1]^n and outer-measure subadditivity!
  have hbad_le : (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | upperBound n α x < μ} ≤ ENNReal.ofReal α := by
    have hsub2 : {x : Fin n → ℝ | upperBound n α x < μ} ⊆
        {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ upperBound n α x < μ} ∪
        {x | ¬ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
      intro x hx
      by_cases h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    have hnull : (Measure.pi fun _ : Fin n => ν) {x : Fin n → ℝ | ¬ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = 0 :=
      ae_iff.mp hpi_supp
    calc (Measure.pi fun _ : Fin n => ν) {x | upperBound n α x < μ}
        ≤ (Measure.pi fun _ : Fin n => ν) ({x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ upperBound n α x < μ} ∪
            {x | ¬ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) := measure_mono hsub2
      _ ≤ (Measure.pi fun _ : Fin n => ν) {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ upperBound n α x < μ} +
            (Measure.pi fun _ : Fin n => ν) {x | ¬ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := measure_union_le _ _
      _ = (Measure.pi fun _ : Fin n => ν) {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ upperBound n α x < μ} := by
            rw [hnull, add_zero]
      _ ≤ (Measure.pi fun _ : Fin n => ν) {x | K_exp (fun i => T (x i)) ≤ α} := measure_mono hsubset
      _ ≤ ENNReal.ofReal α := hK_le
  have hunion : {x : Fin n → ℝ | μ ≤ upperBound n α x} ∪ {x | upperBound n α x < μ} = Set.univ := by
    ext x; simp [le_or_gt]
  have hsum_ge : (1 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin n => ν) {x | μ ≤ upperBound n α x} + ENNReal.ofReal α := by
    calc (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin n => ν) Set.univ := measure_univ.symm
      _ = (Measure.pi fun _ : Fin n => ν) ({x | μ ≤ upperBound n α x} ∪ {x | upperBound n α x < μ}) := by
            rw [hunion]
      _ ≤ (Measure.pi fun _ : Fin n => ν) {x | μ ≤ upperBound n α x} +
            (Measure.pi fun _ : Fin n => ν) {x | upperBound n α x < μ} := measure_union_le _ _
      _ ≤ (Measure.pi fun _ : Fin n => ν) {x | μ ≤ upperBound n α x} + ENNReal.ofReal α :=
            add_le_add le_rfl hbad_le
  have h1eq : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
    rw [← ENNReal.ofReal_add h1mα_pos.le hα.1]; simp
  rw [← h1eq] at hsum_ge
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_ge

end Bridge

end A1905

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06208.main :=
  A1905.lmt_coverage
