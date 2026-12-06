import OMAStatements.S_mo_68365

/-!
# Proof of MathOverflow 68365 (Brändén, arXiv:1410.6601, Theorem 8.5 & Corollary 8.6)

Characterization of polynomial matrices with nonnegative coefficients preserving interlacing
sequences of real-rooted polynomials, together with the iteration and 1 x 1 cases.
-/

namespace OMA.P_mo_68365

open Polynomial Matrix Complex
open OMA.S_mo_68365

private noncomputable abbrev toC (p : ℝ[X]) : ℂ[X] := p.map (algebraMap ℝ ℂ)

private lemma toC_zero : toC 0 = 0 := Polynomial.map_zero _
private lemma toC_one : toC 1 = 1 := Polynomial.map_one _
private lemma toC_X : toC X = X := Polynomial.map_X _
private lemma toC_C (r : ℝ) : toC (C r) = C (r : ℂ) := Polynomial.map_C _
private lemma toC_add (p q : ℝ[X]) : toC (p + q) = toC p + toC q := Polynomial.map_add _
private lemma toC_sub (p q : ℝ[X]) : toC (p - q) = toC p - toC q := Polynomial.map_sub _
private lemma toC_mul (p q : ℝ[X]) : toC (p * q) = toC p * toC q := Polynomial.map_mul _
private lemma toC_pow (p : ℝ[X]) (n : ℕ) : toC (p ^ n) = (toC p) ^ n := Polynomial.map_pow _ _

private lemma toC_injective : Function.Injective toC :=
  Polynomial.map_injective _ Complex.ofReal_injective

private lemma toC_eq_zero_iff (p : ℝ[X]) : toC p = 0 ↔ p = 0 := by
  constructor
  · intro h; exact toC_injective (h.trans toC_zero.symm)
  · rintro rfl; exact toC_zero

private lemma eval_toC_ofReal (p : ℝ[X]) (x : ℝ) :
    (toC p).eval (x : ℂ) = Complex.ofReal (p.eval x) := by
  simpa [toC] using Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := p) (x := x)

private lemma eval_toC_conj (p : ℝ[X]) (z : ℂ) :
    (toC p).eval (starRingEnd ℂ z) = starRingEnd ℂ ((toC p).eval z) := by
  have h1 : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; simp
  calc (toC p).eval (starRingEnd ℂ z)
      = Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) p := by
          rw [toC, Polynomial.eval_map]
    _ = Polynomial.eval₂ ((starRingEnd ℂ).comp (algebraMap ℝ ℂ)) (starRingEnd ℂ z) p := by
          rw [h1]
    _ = starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z p) :=
          (Polynomial.hom_eval₂ p (algebraMap ℝ ℂ) (starRingEnd ℂ) z).symm
    _ = starRingEnd ℂ ((toC p).eval z) := by
          rw [toC, Polynomial.eval_map]

/-! ## Section 1: Basic closure properties of `RealRooted`, `Nonnegative`, `Interleaves` -/

private lemma realRooted_zero : RealRooted 0 := Or.inl rfl

private lemma realRooted_C (r : ℝ) : RealRooted (C r) := by
  by_cases hr : r = 0
  · subst hr; simp [realRooted_zero]
  · right
    intro z hz
    rw [Polynomial.map_C, eval_C] at hz
    exact absurd (Complex.ofReal_eq_zero.mp hz) hr

private lemma realRooted_one : RealRooted 1 := by
  simpa using realRooted_C 1

private lemma realRooted_X : RealRooted X := by
  right
  intro z hz
  rw [Polynomial.map_X, eval_X] at hz
  simp [hz]

private lemma realRooted_linear {a b : ℝ} (ha : a ≠ 0) : RealRooted (C a * X + C b) := by
  right
  intro z hz
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C] at hz
  simp only [eval_add, eval_mul, eval_C, eval_X] at hz
  have h1 : (a : ℂ) * z = -(b : ℂ) := eq_neg_of_add_eq_zero_left hz
  have h2 : z = Complex.ofReal (-(b / a)) := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    rw [Complex.ofReal_neg, Complex.ofReal_div, ← neg_div]
    exact eq_div_of_mul_eq haC (by rw [mul_comm]; exact h1)
  rw [h2]
  exact Complex.ofReal_im _

private lemma realRooted_mul {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) :
    RealRooted (p * q) := by
  rcases hp with rfl | hp
  · simp [realRooted_zero]
  rcases hq with rfl | hq
  · simp [realRooted_zero]
  right
  intro z hz
  rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact hp z h
  · exact hq z h

private lemma realRooted_pow {p : ℝ[X]} (hp : RealRooted p) (j : ℕ) : RealRooted (p ^ j) := by
  induction j with
  | zero => simpa using realRooted_one
  | succ j ih => rw [pow_succ]; exact realRooted_mul ih hp

private lemma realRooted_of_mul_left {p q : ℝ[X]} (hpq : RealRooted (p * q)) (hq : q ≠ 0) :
    RealRooted p := by
  rcases hpq with h0 | hroot
  · rcases mul_eq_zero.mp h0 with rfl | hq0
    · exact realRooted_zero
    · exact absurd hq0 hq
  · right
    intro z hz
    apply hroot z
    rw [Polynomial.map_mul, eval_mul, hz, zero_mul]

private lemma realRooted_of_mul_right {p q : ℝ[X]} (hpq : RealRooted (p * q)) (hp : p ≠ 0) :
    RealRooted q := by
  rw [mul_comm] at hpq
  exact realRooted_of_mul_left hpq hp

private lemma realRooted_smul {c : ℝ} {p : ℝ[X]} (hp : RealRooted p) :
    RealRooted (C c * p) :=
  realRooted_mul (realRooted_C c) hp

private lemma nonnegative_zero : Nonnegative 0 := fun _ => by simp

private lemma nonnegative_C {r : ℝ} (hr : 0 ≤ r) : Nonnegative (C r) := by
  intro j
  rw [coeff_C]
  split_ifs <;> linarith

private lemma nonnegative_one : Nonnegative 1 := by
  simpa using nonnegative_C (show (0 : ℝ) ≤ 1 by norm_num)

private lemma nonnegative_X : Nonnegative X := by
  intro j
  rw [coeff_X]
  split_ifs <;> norm_num

private lemma nonnegative_add {p q : ℝ[X]} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p + q) := fun j => by
  rw [coeff_add]; exact add_nonneg (hp j) (hq j)

private lemma nonnegative_mul {p q : ℝ[X]} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p * q) := fun j => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma nonnegative_pow {p : ℝ[X]} (hp : Nonnegative p) (j : ℕ) : Nonnegative (p ^ j) := by
  induction j with
  | zero => simpa using nonnegative_one
  | succ j ih => rw [pow_succ]; exact nonnegative_mul ih hp

private lemma nonnegative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, Nonnegative (f i)) : Nonnegative (∑ i ∈ s, f i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi j

private lemma nonnegative_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Nonnegative (C a * X + C b) :=
  nonnegative_add (nonnegative_mul (nonnegative_C ha) nonnegative_X) (nonnegative_C hb)

private lemma nonnegative_X_sub_C {r : ℝ} (hr : r ≤ 0) : Nonnegative (X - C r) := by
  have h : X - C r = X + C (-r) := by rw [map_neg, sub_eq_add_neg]
  rw [h]
  exact nonnegative_add nonnegative_X (nonnegative_C (by linarith))

private lemma leadingCoeff_pos_of_nonnegative {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0) :
    0 < p.leadingCoeff :=
  lt_of_le_of_ne (hp p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))

private lemma eval_pos_of_nonnegative {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have hle : p.natDegree ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hlc : 0 < p.leadingCoeff := leadingCoeff_pos_of_nonnegative hp hp0
  have hterm : 0 < p.coeff p.natDegree * x ^ p.natDegree := mul_pos hlc (pow_pos hx _)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun j => p.coeff j * x ^ j)
      (fun j _ => mul_nonneg (hp j) (pow_nonneg hx.le j)) hle)

private lemma root_le_zero_of_nonnegative {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0)
    {r : ℝ} (hr : p.eval r = 0) : r ≤ 0 := by
  by_contra h
  push Not at h
  exact (eval_pos_of_nonnegative hp hp0 h).ne' hr

private lemma interleaves_zero_left {q : ℝ[X]} (hq : RealRooted q) : Interleaves 0 q :=
  ⟨realRooted_zero, hq, fun _ _ _ _ => by simpa using hq⟩

private lemma interleaves_zero_right {p : ℝ[X]} (hp : RealRooted p) : Interleaves p 0 :=
  ⟨hp, realRooted_zero, fun a b ha _ => by
    simpa using realRooted_mul (realRooted_linear ha.ne') hp⟩

private lemma eval_toC_ne_zero_of_im_pos {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0)
    {z : ℂ} (hz : 0 < z.im) : (toC p).eval z ≠ 0 := by
  intro h
  rcases hp with rfl | hroot
  · exact hp0 rfl
  · linarith [hroot z h]

/-! ## Section 2: Necessity of `Criterion G` -/

private lemma interlacing_single {n : ℕ} (i : Fin n) :
    Interlacing (Pi.single i (1 : ℝ[X])) := by
  refine ⟨fun k => ?_, fun a b hab => ?_⟩
  · by_cases h : k = i
    · subst h; simp [nonnegative_one, realRooted_one]
    · simp [Pi.single_eq_of_ne h, nonnegative_zero, realRooted_zero]
  · by_cases ha : a = i
    · subst ha
      have hb : b ≠ a := ne_of_gt hab
      simp [Pi.single_eq_of_ne hb, interleaves_zero_right realRooted_one]
    · simp [Pi.single_eq_of_ne ha]
      by_cases hb : b = i
      · subst hb; simp [interleaves_zero_left realRooted_one]
      · simp [Pi.single_eq_of_ne hb, interleaves_zero_left realRooted_zero]

private lemma interlacing_pair {n : ℕ} {i j : Fin n} (hij : i < j) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) :
    Interlacing (fun t : Fin n => if t = i then 1 else if t = j then C c * X + C d else 0) := by
  have hlin_rr : RealRooted (C c * X + C d) := realRooted_linear hc.ne'
  have hlin_nn : Nonnegative (C c * X + C d) := nonnegative_linear hc.le hd.le
  refine ⟨fun t => ?_, fun u w huw => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨nonnegative_one, realRooted_one⟩
    · exact ⟨hlin_nn, hlin_rr⟩
    · exact ⟨nonnegative_zero, realRooted_zero⟩
  · by_cases hui : u = i
    · subst hui
      have hwi : w ≠ u := ne_of_gt huw
      by_cases hwj : w = j
      · subst hwj
        simp only [ite_true, hwi, ite_false]
        refine ⟨realRooted_one, hlin_rr, fun a b ha hb => ?_⟩
        have hsum : (C a * X + C b) * 1 + (C c * X + C d) = C (a + c) * X + C (b + d) := by
          simp only [mul_one, map_add]; ring
        rw [hsum]
        exact realRooted_linear (by linarith)
      · simp only [ite_true, hwi, hwj, ite_false]
        exact interleaves_zero_right realRooted_one
    · by_cases huj : u = j
      · subst huj
        have hwi : w ≠ i := ne_of_gt (lt_trans hij huw)
        have hwj : w ≠ u := ne_of_gt huw
        simp only [hui, ite_false, ite_true, hwi, hwj]
        exact interleaves_zero_right hlin_rr
      · simp only [hui, huj, ite_false]
        split_ifs
        · exact interleaves_zero_left realRooted_one
        · exact interleaves_zero_left hlin_rr
        · exact interleaves_zero_left realRooted_zero

private lemma criterion_of_preserves {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ[X])
    (hpres : ∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v)) :
    Criterion G := by
  have hcol : ∀ i : Fin n, Interlacing (fun k : Fin m => G k i) := by
    intro i
    have h := hpres (Pi.single i 1) (interlacing_single i)
    have heq : G.mulVec (Pi.single i 1) = fun k => G k i := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [heq] at h
  refine ⟨fun k i => ((hcol i).1 k).1, fun k l i j hkl hij a b ha hb => ?_⟩
  have hrr_j : RealRooted ((C a * X + C b) * G k j + G l j) :=
    ((hcol j).2 k l hkl).2.2 a b ha hb
  have hrr_i : RealRooted ((C a * X + C b) * G k i + G l i) :=
    ((hcol i).2 k l hkl).2.2 a b ha hb
  refine ⟨hrr_j, hrr_i, fun c d hc hd => ?_⟩
  let v : Fin n → ℝ[X] := fun t => if t = i then 1 else if t = j then C c * X + C d else 0
  have hv : Interlacing v := interlacing_pair hij hc hd
  have hGv := hpres v hv
  have hint := (hGv.2 k l hkl).2.2 a b ha hb
  have hmul : ∀ r : Fin m, (G.mulVec v) r = G r i + G r j * (C c * X + C d) := by
    intro r
    have hij_ne : i ≠ j := ne_of_lt hij
    have hsum : ∑ x : Fin n, G r x * v x =
        ∑ x ∈ ({i, j} : Finset (Fin n)), G r x * v x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [v, hx.1, hx.2]
    change ∑ x : Fin n, G r x * v x = _
    rw [hsum, Finset.sum_pair hij_ne]
    simp [v, hij_ne.symm]
  rw [hmul k, hmul l] at hint
  have hring : (C a * X + C b) * (G k i + G k j * (C c * X + C d)) +
      (G l i + G l j * (C c * X + C d)) =
      (C c * X + C d) * ((C a * X + C b) * G k j + G l j) +
      ((C a * X + C b) * G k i + G l i) := by ring
  rwa [hring] at hint

/-! ## Section 3: D'Alembert local minimum lemma & complex root perturbation -/

/-- D'Alembert's local minimum lemma for complex polynomials. -/
private lemma eval_eq_zero_of_isMinOn_ball {F : ℂ[X]} (hF : 0 < F.natDegree)
    {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hmin : ∀ z ∈ Metric.ball w R, ‖F.eval w‖ ≤ ‖F.eval z‖) :
    F.eval w = 0 := by
  by_contra hFw
  let G : ℂ[X] := F.comp (X + C w)
  have hG0 : G.eval 0 = F.eval w := by simp [G]
  have hGdeg : G.natDegree = F.natDegree := by
    simp [G, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C]
  have hGpos : 0 < G.natDegree := by omega
  have hG_coeff0 : G.coeff 0 = F.eval w := by rw [Polynomial.coeff_zero_eq_eval_zero, hG0]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ G.coeff k ≠ 0 := by
    refine ⟨G.natDegree, by omega, ?_⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0
      rw [h0] at hGpos
      simp at hGpos)
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ G.coeff k ≠ 0 := Nat.find_spec hex
  have hk_pos : 0 < k := hk_spec.1
  have hk_ne : G.coeff k ≠ 0 := hk_spec.2
  have hk_min : ∀ j, 1 ≤ j → j < k → G.coeff j = 0 := by
    intro j hj1 hjk
    by_contra hjne
    exact Nat.find_min hex hjk ⟨hj1, hjne⟩
  have hk_le : k ≤ G.natDegree := by
    by_contra hgt
    push Not at hgt
    exact hk_ne (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
  let c : ℂ := -(G.coeff 0) / (G.coeff k)
  have hc_ne : c ≠ 0 := by
    simp only [c, hG_coeff0]
    exact div_ne_zero (neg_ne_zero.mpr hFw) hk_ne
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ k = c := IsAlgClosed.exists_pow_nat_eq c hk_pos
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow hk_pos.ne'] at hu
    exact hc_ne hu.symm
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let M : ℝ := ∑ j ∈ Finset.Icc (k + 1) G.natDegree, ‖G.coeff j‖ * ‖u‖ ^ j
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  let r : ℝ := min (min (R / (2 * ‖u‖)) (1 / 2)) (‖F.eval w‖ / (2 * (M + 1)))
  have hr_pos : 0 < r := by
    apply lt_min
    · apply lt_min
      · exact div_pos hR (by positivity)
      · norm_num
    · exact div_pos (norm_pos_iff.mpr hFw) (by linarith)
  have hr_lt_R : r * ‖u‖ < R := by
    have h1 : r ≤ R / (2 * ‖u‖) := le_trans (min_le_left _ _) (min_le_left _ _)
    calc r * ‖u‖ ≤ (R / (2 * ‖u‖)) * ‖u‖ := by gcongr
      _ = R / 2 := by field_simp
      _ < R := half_lt_self hR
  have hr_le_half : r ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_lt_one : r < 1 := by linarith
  have hr_M : r * M < ‖F.eval w‖ / 2 := by
    have h1 : r ≤ ‖F.eval w‖ / (2 * (M + 1)) := min_le_right _ _
    have h2 : 0 < 2 * (M + 1) := by linarith
    have h3 : r * (M + 1) ≤ ‖F.eval w‖ / 2 := by
      have := (le_div_iff₀ h2).mp h1
      linarith
    have : r * M < r * (M + 1) := by nlinarith
    linarith
  let z : ℂ := w + (r : ℂ) * u
  have hz_ball : z ∈ Metric.ball w R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : z - w = (r : ℂ) * u := by simp [z]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt_R
  have hFz : F.eval z = G.eval ((r : ℂ) * u) := by
    simp [G, z, Polynomial.eval_comp, add_comm]
  have hexp : G.eval ((r : ℂ) * u) =
      (1 - (r : ℂ) ^ k) * F.eval w +
      ∑ j ∈ Finset.Icc (k + 1) G.natDegree, G.coeff j * ((r : ℂ) * u) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    have hsplit1 : Finset.range (G.natDegree + 1) =
        Finset.range (k + 1) ∪ Finset.Icc (k + 1) G.natDegree := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) G.natDegree) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit1, Finset.sum_union hdisj]
    have hhead : ∑ j ∈ Finset.range (k + 1), G.coeff j * ((r : ℂ) * u) ^ j =
        (1 - (r : ℂ) ^ k) * F.eval w := by
      rw [Finset.sum_range_succ]
      have hrange : ∑ j ∈ Finset.range k, G.coeff j * ((r : ℂ) * u) ^ j = F.eval w := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [hk', Finset.sum_range_succ']
        have hzero : ∑ j ∈ Finset.range k', G.coeff (j + 1) * ((r : ℂ) * u) ^ (j + 1) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hk_min (j + 1) (by omega) (by omega), zero_mul]
        rw [hzero, zero_add, pow_zero, mul_one, hG_coeff0]
      have htermk : G.coeff k * ((r : ℂ) * u) ^ k = -(r : ℂ) ^ k * F.eval w := by
        rw [mul_pow, hu]
        simp only [c, hG_coeff0]
        field_simp [hk_ne]
      rw [hrange, htermk]
      ring
    rw [hhead]
  have htail : ‖∑ j ∈ Finset.Icc (k + 1) G.natDegree, G.coeff j * ((r : ℂ) * u) ^ j‖ ≤
      r ^ k * (r * M) := by
    calc ‖∑ j ∈ Finset.Icc (k + 1) G.natDegree, G.coeff j * ((r : ℂ) * u) ^ j‖
        ≤ ∑ j ∈ Finset.Icc (k + 1) G.natDegree, ‖G.coeff j * ((r : ℂ) * u) ^ j‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc (k + 1) G.natDegree, ‖G.coeff j‖ * (r ^ j * ‖u‖ ^ j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              mul_pow]
      _ ≤ ∑ j ∈ Finset.Icc (k + 1) G.natDegree, ‖G.coeff j‖ * (r ^ (k + 1) * ‖u‖ ^ j) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hrpow : r ^ j ≤ r ^ (k + 1) :=
            pow_le_pow_of_le_one hr_pos.le hr_lt_one.le hj.1
          gcongr
      _ = r ^ k * (r * M) := by
          simp only [M, pow_succ, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hrk_lt : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr_lt_one hk_pos.ne'
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  have hmain_norm : ‖(1 - (r : ℂ) ^ k) * F.eval w‖ = (1 - r ^ k) * ‖F.eval w‖ := by
    rw [norm_mul]
    have : (1 - (r : ℂ) ^ k) = ((1 - r ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlt : ‖F.eval z‖ < ‖F.eval w‖ := by
    rw [hFz, hexp]
    calc ‖(1 - (r : ℂ) ^ k) * F.eval w +
            ∑ j ∈ Finset.Icc (k + 1) G.natDegree, G.coeff j * ((r : ℂ) * u) ^ j‖
        ≤ ‖(1 - (r : ℂ) ^ k) * F.eval w‖ +
            ‖∑ j ∈ Finset.Icc (k + 1) G.natDegree, G.coeff j * ((r : ℂ) * u) ^ j‖ :=
          norm_add_le _ _
      _ ≤ (1 - r ^ k) * ‖F.eval w‖ + r ^ k * (r * M) := by
          rw [hmain_norm]; linarith
      _ < (1 - r ^ k) * ‖F.eval w‖ + r ^ k * (‖F.eval w‖ / 2) := by
          have : r ^ k * (r * M) < r ^ k * (‖F.eval w‖ / 2) :=
            mul_lt_mul_of_pos_left hr_M hrk_pos
          linarith
      _ = ‖F.eval w‖ - r ^ k * (‖F.eval w‖ / 2) := by ring
      _ < ‖F.eval w‖ := by
          have : 0 < r ^ k * (‖F.eval w‖ / 2) :=
            mul_pos hrk_pos (half_pos (norm_pos_iff.mpr hFw))
          linarith
  linarith [hmin z hz_ball]

/-- Boundary minimum criterion for a root in an open disk. -/
private lemma exists_root_in_ball_of_boundary {F : ℂ[X]} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hbdry : ∀ z, ‖z - z₀‖ = R → ‖F.eval z₀‖ < ‖F.eval z‖) :
    ∃ w ∈ Metric.ball z₀ R, F.eval w = 0 := by
  have hcomp : IsCompact (Metric.closedBall z₀ R) := isCompact_closedBall z₀ R
  have hne : (Metric.closedBall z₀ R).Nonempty := Metric.nonempty_closedBall.mpr hR.le
  have hcont : ContinuousOn (fun z => ‖F.eval z‖) (Metric.closedBall z₀ R) :=
    (F.continuous.norm).continuousOn
  obtain ⟨w, hw_mem, hw_min⟩ := hcomp.exists_isMinOn hne hcont
  have hw_le_z0 : ‖F.eval w‖ ≤ ‖F.eval z₀‖ :=
    hw_min (Metric.mem_closedBall_self hR.le)
  have hw_ball : w ∈ Metric.ball z₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw_mem
    rw [Metric.mem_ball, dist_eq_norm]
    rcases lt_or_eq_of_le hw_mem with hlt | heq
    · exact hlt
    · exfalso
      linarith [hbdry w heq]
  have hFdeg : 0 < F.natDegree := by
    by_contra h0
    push Not at h0
    have hdeg0 : F.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    have hconst : F = C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hbd := hbdry (z₀ + R) (by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR.le])
    rw [hconst, eval_C, eval_C] at hbd
    exact lt_irrefl _ hbd
  let R' : ℝ := R - ‖w - z₀‖
  have hR' : 0 < R' := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    linarith
  have hmin_w : ∀ z ∈ Metric.ball w R', ‖F.eval w‖ ≤ ‖F.eval z‖ := by
    intro z hz
    apply hw_min
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z - z₀‖ = ‖(z - w) + (w - z₀)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - z₀‖ := norm_add_le _ _
      _ ≤ R := by linarith
  exact ⟨w, hw_ball, eval_eq_zero_of_isMinOn_ball hFdeg hR' hmin_w⟩

/-- Closedness of `RealRooted` under linear perturbations. -/
private lemma realRooted_of_small_eps {p q : ℝ[X]}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → RealRooted (C ε * p + q)) :
    RealRooted q := by
  by_cases hq0 : q = 0
  · rw [hq0]; exact realRooted_zero
  obtain ⟨δ, hδ, hrr⟩ := h
  right
  intro z₀ hz₀
  by_contra him_ne
  suffices hpos : ∀ z : ℂ, (toC q).eval z = 0 → 0 < z.im → False by
    rcases lt_or_gt_of_ne him_ne with hlt | hgt
    · have hconj : (toC q).eval (starRingEnd ℂ z₀) = 0 := by
        rw [eval_toC_conj, hz₀, map_zero]
      exact hpos (starRingEnd ℂ z₀) hconj (by simp [hlt])
    · exact hpos z₀ hz₀ hgt
  intro z hz hzim
  have hqC_ne : toC q ≠ 0 := by rwa [ne_eq, toC_eq_zero_iff]
  let S : Finset ℂ := (toC q).roots.toFinset.erase z
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < z.im ∧ ∀ w ∈ S, R < ‖w - z‖ := by
    by_cases hS : S.Nonempty
    · let dmin : ℝ := S.inf' hS (fun w => ‖w - z‖)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        have hw_ne : w ≠ z := (Finset.mem_erase.mp hw).1
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
      refine ⟨min (z.im / 2) (dmin / 2), by positivity, ?_, fun w hw => ?_⟩
      · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hzim)
      · calc min (z.im / 2) (dmin / 2) ≤ dmin / 2 := min_le_right _ _
          _ < dmin := half_lt_self hdmin_pos
          _ ≤ ‖w - z‖ := Finset.inf'_le _ hw
    · refine ⟨z.im / 2, half_pos hzim, half_lt_self hzim, fun w hw => ?_⟩
      exact absurd ⟨w, hw⟩ hS
  obtain ⟨R, hRpos, hRlt, hRroots⟩ := hR_ex
  have hcomp_sph : IsCompact (Metric.sphere z R) := isCompact_sphere z R
  have hne_sph : (Metric.sphere z R).Nonempty := ⟨z + R, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hRpos.le]⟩
  obtain ⟨w_min, hw_sph, hw_ismin⟩ :=
    hcomp_sph.exists_isMinOn hne_sph ((toC q).continuous.norm.continuousOn)
  have hm_pos : 0 < ‖(toC q).eval w_min‖ := by
    rw [norm_pos_iff]
    intro hev
    rw [Metric.mem_sphere, dist_eq_norm] at hw_sph
    have hmem_roots : w_min ∈ (toC q).roots := (Polynomial.mem_roots hqC_ne).mpr hev
    have hne_z : w_min ≠ z := by
      intro hEq; subst hEq; simp at hw_sph; linarith
    have hmem_S : w_min ∈ S := Finset.mem_erase.mpr ⟨hne_z, Multiset.mem_toFinset.mpr hmem_roots⟩
    linarith [hRroots w_min hmem_S]
  have hcomp_ball : IsCompact (Metric.closedBall z R) := isCompact_closedBall z R
  have hne_ball : (Metric.closedBall z R).Nonempty := Metric.nonempty_closedBall.mpr hRpos.le
  obtain ⟨w_max, _, hw_ismax⟩ :=
    hcomp_ball.exists_isMaxOn hne_ball ((toC p).continuous.norm.continuousOn)
  let M : ℝ := ‖(toC p).eval w_max‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  let ε : ℝ := min (δ / 2) (‖(toC q).eval w_min‖ / (3 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hm_pos (by linarith))
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hεM : ε * M < ‖(toC q).eval w_min‖ / 3 := by
    have h1 : ε ≤ ‖(toC q).eval w_min‖ / (3 * (M + 1)) := min_le_right _ _
    have h2 : ε * (3 * (M + 1)) ≤ ‖(toC q).eval w_min‖ := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  have hrr_eps : RealRooted (C ε * p + q) := hrr ε hε_pos hε_lt
  let F : ℂ[X] := toC (C ε * p + q)
  have hbdry : ∀ w, ‖w - z‖ = R → ‖F.eval z‖ < ‖F.eval w‖ := by
    intro w hw
    have hw_sph' : w ∈ Metric.sphere z R := by rw [Metric.mem_sphere, dist_eq_norm]; exact hw
    have hw_ball' : w ∈ Metric.closedBall z R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.le
    have hFz : ‖F.eval z‖ ≤ ε * M := by
      simp only [F, toC_add, toC_mul, toC_C, eval_add, eval_mul, eval_C, hz, add_zero,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      exact mul_le_mul_of_nonneg_left (hw_ismax (Metric.mem_closedBall_self hRpos.le)) hε_pos.le
    have hFw : ‖(toC q).eval w_min‖ - ε * M ≤ ‖F.eval w‖ := by
      have hq_ge : ‖(toC q).eval w_min‖ ≤ ‖(toC q).eval w‖ := hw_ismin hw_sph'
      have hp_le : ‖(ε : ℂ) * (toC p).eval w‖ ≤ ε * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
        exact mul_le_mul_of_nonneg_left (hw_ismax hw_ball') hε_pos.le
      have htri : ‖(toC q).eval w‖ - ‖(ε : ℂ) * (toC p).eval w‖ ≤
          ‖(ε : ℂ) * (toC p).eval w + (toC q).eval w‖ := by
        have h1 := norm_add_le ((ε : ℂ) * (toC p).eval w + (toC q).eval w) (-((ε : ℂ) * (toC p).eval w))
        have h2 : (ε : ℂ) * (toC p).eval w + (toC q).eval w + -((ε : ℂ) * (toC p).eval w) = (toC q).eval w := by ring
        rw [h2, norm_neg] at h1
        linarith
      have hFe : F.eval w = (ε : ℂ) * (toC p).eval w + (toC q).eval w := by
        simp [F, toC_add, toC_mul, toC_C]
      rw [hFe]
      linarith
    linarith
  obtain ⟨w, hw_ball, hw_root⟩ := exists_root_in_ball_of_boundary hRpos hbdry
  have hw_im : 0 < w.im := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have habs : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have : z.im - w.im ≤ ‖w - z‖ := by linarith [neg_le_abs (w.im - z.im)]
    linarith
  rcases hrr_eps with hF0 | hroots
  · have hbd := hbdry (z + R) (by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hRpos.le])
    have hFeq : F = 0 := by simp only [F, hF0, toC_zero]
    simp [hFeq] at hbd
  · linarith [hroots w hw_root]

private lemma realRooted_add_of_interleaves {p q : ℝ[X]} (h : Interleaves p q)
    {b : ℝ} (hb : 0 < b) : RealRooted (C b * p + q) := by
  apply realRooted_of_small_eps (p := X * p)
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  have heq : C ε * (X * p) + (C b * p + q) = (C ε * X + C b) * p + q := by ring
  rw [heq]
  exact h.2.2 ε b hε hb

private lemma realRooted_X_mul_add_of_interleaves {p q : ℝ[X]} (h : Interleaves p q)
    {a : ℝ} (ha : 0 < a) : RealRooted (C a * (X * p) + q) := by
  apply realRooted_of_small_eps (p := p)
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  have heq : C ε * p + (C a * (X * p) + q) = (C a * X + C ε) * p + q := by ring
  rw [heq]
  exact h.2.2 a ε ha hε

/-- Every negative real number has an m-th root in the open upper half-plane for m ≥ 2. -/
private lemma exists_root_neg_im_pos {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c < 0) :
    ∃ α : ℂ, α ^ m = (c : ℂ) ∧ 0 < α.im := by
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmc : 0 < -c := by linarith
  let r : ℝ := (-c) ^ ((m : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hmc _
  let θ : ℝ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hmR_pos
  have hθ_lt : θ < Real.pi := by
    have hm2 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    exact div_lt_self Real.pi_pos hm2
  refine ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * I), ?_, ?_⟩
  · rw [mul_pow, ← Complex.exp_nat_mul]
    have hrm : r ^ m = -c := by
      simp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmc.le]
      simp [hmR_pos.ne']
    have hrmC : (r : ℂ) ^ m = (-c : ℂ) := by exact_mod_cast hrm
    have hexp : (m : ℂ) * ((θ : ℂ) * I) = (Real.pi : ℂ) * I := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      simp only [θ]
      push_cast
      field_simp [hmC]
    rw [hrmC, hexp, Complex.exp_pi_mul_I]
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)

/-- Local root-splitting lemma for a multiple real root `x₀` under perturbation `h + C ε * u`. -/
private lemma exists_nonreal_root_add_eps {h u : ℝ[X]} {x₀ : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ[X]} (hfac : h = (X - C x₀) ^ m * g)
    (hg0 : g.eval x₀ ≠ 0) (hu0 : u.eval x₀ ≠ 0)
    (α : ℂ) (hα : α ^ m = -(Complex.ofReal (u.eval x₀) / Complex.ofReal (g.eval x₀))) (hαim : 0 < α.im) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ¬ RealRooted (h + C ε * u) := by
  have hm_pos : 0 < m := by omega
  have hgC : Complex.ofReal (g.eval x₀) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have huC : Complex.ofReal (u.eval x₀) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow hm_pos.ne'] at hα
    exact (neg_ne_zero.mpr (div_ne_zero huC hgC)) hα.symm
  have hα_norm : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  let η : ℝ := min (1 / (4 * (2 : ℝ) ^ m)) (α.im / (2 * ‖α‖))
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos hαim (by positivity))
  have hη_le1 : η ≤ 1 / (4 * (2 : ℝ) ^ m) := min_le_left _ _
  have hη_le_im : η * ‖α‖ ≤ α.im / 2 := by
    have h1 : η ≤ α.im / (2 * ‖α‖) := min_le_right _ _
    calc η * ‖α‖ ≤ (α.im / (2 * ‖α‖)) * ‖α‖ := by gcongr
      _ = α.im / 2 := by field_simp
  have hη_lt1 : η < 1 := by
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℝ) / (4 * (2 : ℝ) ^ m) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have htm : ∀ t : ℂ, ‖t - 1‖ = η → η / 2 ≤ ‖t ^ m - 1‖ := by
    intro t ht
    set d : ℂ := t - 1
    have ht_eq : t = 1 + d := by simp [d]
    have hbin : t ^ m - 1 = (m : ℂ) * d + ∑ j ∈ Finset.Icc 2 m, (m.choose j : ℂ) * d ^ j := by
      rw [ht_eq, add_comm, add_pow]
      have hsplit : Finset.range (m + 1) = {0, 1} ∪ Finset.Icc 2 m := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      simp [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), mul_comm]
      ring
    have htail : ‖∑ j ∈ Finset.Icc 2 m, (m.choose j : ℂ) * d ^ j‖ ≤ (2 : ℝ) ^ m * η ^ 2 := by
      calc ‖∑ j ∈ Finset.Icc 2 m, (m.choose j : ℂ) * d ^ j‖
          ≤ ∑ j ∈ Finset.Icc 2 m, ‖(m.choose j : ℂ) * d ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 2 m, (m.choose j : ℝ) * η ^ j := by
            apply Finset.sum_congr rfl; intro j _
            rw [norm_mul, norm_pow, ht, Complex.norm_natCast]
        _ ≤ ∑ j ∈ Finset.Icc 2 m, (m.choose j : ℝ) * η ^ 2 := by
            apply Finset.sum_le_sum; intro j hj
            rw [Finset.mem_Icc] at hj
            have : η ^ j ≤ η ^ 2 := pow_le_pow_of_le_one hη_pos.le hη_lt1.le hj.1
            gcongr
        _ = (∑ j ∈ Finset.Icc 2 m, (m.choose j : ℝ)) * η ^ 2 := by rw [Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * η ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
            · intro j _ _; positivity
        _ = (2 : ℝ) ^ m * η ^ 2 := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have h2m_eta : (2 : ℝ) ^ m * η ^ 2 ≤ η / 4 := by
      have h1 : (2 : ℝ) ^ m * η ≤ 1 / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ m)).mp hη_le1
        linarith
      nlinarith
    have hmd : (2 : ℝ) * η ≤ ‖(m : ℂ) * d‖ := by
      rw [norm_mul, Complex.norm_natCast, ht]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have htri := norm_add_le ((m : ℂ) * d + ∑ j ∈ Finset.Icc 2 m, (m.choose j : ℂ) * d ^ j)
      (-(∑ j ∈ Finset.Icc 2 m, (m.choose j : ℂ) * d ^ j))
    rw [add_neg_cancel_right, norm_neg] at htri
    rw [hbin]
    linarith
  let c0 : ℝ := ‖Complex.ofReal (u.eval x₀)‖ * η / 10
  have hc0_pos : 0 < c0 := by
    have : 0 < ‖Complex.ofReal (u.eval x₀)‖ := norm_pos_iff.mpr huC
    positivity
  have hcont_g : ContinuousAt (fun z => (toC g).eval z) (x₀ : ℂ) := (toC g).continuous.continuousAt
  have hcont_u : ContinuousAt (fun z => (toC u).eval z) (x₀ : ℂ) := (toC u).continuous.continuousAt
  have hbg_pos : 0 < c0 / ((‖α‖ * (1 + η)) ^ m + 1) := by positivity
  obtain ⟨r1, hr1_pos, hr1⟩ :=
    Metric.continuousAt_iff.mp hcont_g (c0 / ((‖α‖ * (1 + η)) ^ m + 1)) hbg_pos
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.continuousAt_iff.mp hcont_u c0 hc0_pos
  let r0 : ℝ := min r1 r2
  have hr0_pos : 0 < r0 := lt_min hr1_pos hr2_pos
  let ρ0 : ℝ := r0 / (2 * ‖α‖ * (1 + η))
  have hρ0_pos : 0 < ρ0 := by positivity
  refine ⟨ρ0 ^ m, pow_pos hρ0_pos m, fun ε hε_pos hε_lt hrr => ?_⟩
  let ρ : ℝ := ε ^ ((m : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hε_pos _
  have hρ_pow : ρ ^ m = ε := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simp [hmR]
  have hρ_lt : ρ < ρ0 := by
    by_contra hge
    push Not at hge
    have : ρ0 ^ m ≤ ρ ^ m := pow_le_pow_left₀ hρ0_pos.le hge m
    linarith
  let zStar : ℂ := (x₀ : ℂ) + (ρ : ℂ) * α
  let R : ℝ := ρ * ‖α‖ * η
  have hR_pos : 0 < R := by positivity
  let F : ℂ[X] := toC (h + C ε * u)
  have hnear : ∀ z : ℂ, ‖z - zStar‖ ≤ R →
      ‖(toC g).eval z - Complex.ofReal (g.eval x₀)‖ < c0 / ((‖α‖ * (1 + η)) ^ m + 1) ∧
      ‖(toC u).eval z - Complex.ofReal (u.eval x₀)‖ < c0 := by
    intro z hz
    have hdist : dist z (x₀ : ℂ) < r0 := by
      rw [dist_eq_norm]
      have h1 : z - (x₀ : ℂ) = (z - zStar) + (ρ : ℂ) * α := by simp only [zStar]; ring
      rw [h1]
      calc ‖(z - zStar) + (ρ : ℂ) * α‖
          ≤ ‖z - zStar‖ + ‖(ρ : ℂ) * α‖ := norm_add_le _ _
        _ ≤ R + ρ * ‖α‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; linarith
        _ = ρ * ‖α‖ * (1 + η) := by simp [R]; ring
        _ < ρ0 * ‖α‖ * (1 + η) := by gcongr
        _ = r0 / 2 := by simp [ρ0]; field_simp
        _ < r0 := half_lt_self hr0_pos
    refine ⟨?_, ?_⟩
    · have h1 := hr1 (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [dist_eq_norm, eval_toC_ofReal] at h1
      exact h1
    · have h2 := hr2 (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [dist_eq_norm, eval_toC_ofReal] at h2
      exact h2
  have hF_eval : ∀ z : ℂ,
      F.eval z = (z - (x₀ : ℂ)) ^ m * (toC g).eval z + (ρ : ℂ) ^ m * (toC u).eval z := by
    intro z
    have hεC : (ε : ℂ) = (ρ : ℂ) ^ m := by exact_mod_cast hρ_pow.symm
    simp only [F, hfac, toC_add, toC_mul, toC_pow, toC_C, toC_X, toC_sub,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hεC]
  have hα_mul : Complex.ofReal (g.eval x₀) * α ^ m = -Complex.ofReal (u.eval x₀) := by
    rw [hα]; field_simp [hgC]
  have hbdry : ∀ z : ℂ, ‖z - zStar‖ = R → ‖F.eval zStar‖ < ‖F.eval z‖ := by
    intro z hz
    have hnear0 := hnear zStar (by simp [hR_pos.le])
    have hFz0 : ‖F.eval zStar‖ < ρ ^ m * (2 * c0) := by
      rw [hF_eval zStar]
      have hsub : zStar - (x₀ : ℂ) = (ρ : ℂ) * α := by simp only [zStar]; ring
      rw [hsub, mul_pow]
      have hrew : (ρ : ℂ) ^ m * α ^ m * (toC g).eval zStar + (ρ : ℂ) ^ m * (toC u).eval zStar =
          (ρ : ℂ) ^ m * (α ^ m * ((toC g).eval zStar - Complex.ofReal (g.eval x₀)) +
            ((toC u).eval zStar - Complex.ofReal (u.eval x₀))) := by
        linear_combination (ρ : ℂ) ^ m * hα_mul
      rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have h1 : ‖α ^ m * ((toC g).eval zStar - Complex.ofReal (g.eval x₀))‖ < c0 := by
        rw [norm_mul, norm_pow]
        have hle1 : ‖α‖ ^ m ≤ (‖α‖ * (1 + η)) ^ m + 1 := by
          have : ‖α‖ ≤ ‖α‖ * (1 + η) := by nlinarith
          have := pow_le_pow_left₀ (norm_nonneg _) this m
          linarith
        calc ‖α‖ ^ m * ‖(toC g).eval zStar - Complex.ofReal (g.eval x₀)‖
            ≤ ((‖α‖ * (1 + η)) ^ m + 1) * ‖(toC g).eval zStar - Complex.ofReal (g.eval x₀)‖ := by gcongr
          _ < ((‖α‖ * (1 + η)) ^ m + 1) * (c0 / ((‖α‖ * (1 + η)) ^ m + 1)) :=
              mul_lt_mul_of_pos_left hnear0.1 (by positivity)
          _ = c0 := by field_simp
      have htri : ‖α ^ m * ((toC g).eval zStar - Complex.ofReal (g.eval x₀)) +
            ((toC u).eval zStar - Complex.ofReal (u.eval x₀))‖ < 2 * c0 := by
        linarith [norm_add_le (α ^ m * ((toC g).eval zStar - Complex.ofReal (g.eval x₀)))
          ((toC u).eval zStar - Complex.ofReal (u.eval x₀)), hnear0.2]
      exact mul_lt_mul_of_pos_left htri (pow_pos hρ_pos m)
    have hnearz := hnear z hz.le
    let t : ℂ := (z - (x₀ : ℂ)) / ((ρ : ℂ) * α)
    have hρα_ne : (ρ : ℂ) * α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') hα_ne
    have ht_sub : t - 1 = (z - zStar) / ((ρ : ℂ) * α) := by
      simp only [t, zStar]
      rw [div_sub_one hρα_ne]
      congr 1; ring
    have ht_norm : ‖t - 1‖ = η := by
      rw [ht_sub, norm_div, hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      simp only [R]
      field_simp [hρ_pos.ne', hα_norm.ne']
    have ht_le : ‖t‖ ≤ 1 + η := by
      have : t = 1 + (t - 1) := by ring
      calc ‖t‖ = ‖1 + (t - 1)‖ := by rw [← this]
        _ ≤ ‖(1 : ℂ)‖ + ‖t - 1‖ := norm_add_le _ _
        _ = 1 + η := by rw [norm_one, ht_norm]
    have hz_eq : z - (x₀ : ℂ) = (ρ : ℂ) * α * t := by
      simp only [t]; exact (mul_div_cancel₀ _ hρα_ne).symm
    have hFz_ge : ρ ^ m * (3 * c0) < ‖F.eval z‖ := by
      rw [hF_eval z, hz_eq, mul_pow, mul_pow]
      have hrew : (ρ : ℂ) ^ m * α ^ m * t ^ m * (toC g).eval z + (ρ : ℂ) ^ m * (toC u).eval z =
          (ρ : ℂ) ^ m * ((-Complex.ofReal (u.eval x₀)) * (t ^ m - 1) +
            (α ^ m * t ^ m * ((toC g).eval z - Complex.ofReal (g.eval x₀)) +
              ((toC u).eval z - Complex.ofReal (u.eval x₀)))) := by
        linear_combination (ρ : ℂ) ^ m * t ^ m * hα_mul
      rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have hmain : 5 * c0 ≤ ‖(-Complex.ofReal (u.eval x₀)) * (t ^ m - 1)‖ := by
        rw [norm_mul, norm_neg]
        have := htm t ht_norm
        have h1 : ‖Complex.ofReal (u.eval x₀)‖ * (η / 2) ≤ ‖Complex.ofReal (u.eval x₀)‖ * ‖t ^ m - 1‖ :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
        simp only [c0]
        linarith
      have herr1 : ‖α ^ m * t ^ m * ((toC g).eval z - Complex.ofReal (g.eval x₀))‖ < c0 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, ← mul_pow]
        have hle1 : (‖α‖ * ‖t‖) ^ m ≤ (‖α‖ * (1 + η)) ^ m + 1 := by
          have : ‖α‖ * ‖t‖ ≤ ‖α‖ * (1 + η) := mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)
          have := pow_le_pow_left₀ (by positivity) this m
          linarith
        calc (‖α‖ * ‖t‖) ^ m * ‖(toC g).eval z - Complex.ofReal (g.eval x₀)‖
            ≤ ((‖α‖ * (1 + η)) ^ m + 1) * ‖(toC g).eval z - Complex.ofReal (g.eval x₀)‖ := by gcongr
          _ < ((‖α‖ * (1 + η)) ^ m + 1) * (c0 / ((‖α‖ * (1 + η)) ^ m + 1)) :=
              mul_lt_mul_of_pos_left hnearz.1 (by positivity)
          _ = c0 := by field_simp
      have herr : ‖α ^ m * t ^ m * ((toC g).eval z - Complex.ofReal (g.eval x₀)) +
            ((toC u).eval z - Complex.ofReal (u.eval x₀))‖ < 2 * c0 := by
        linarith [norm_add_le (α ^ m * t ^ m * ((toC g).eval z - Complex.ofReal (g.eval x₀)))
          ((toC u).eval z - Complex.ofReal (u.eval x₀)), hnearz.2]
      set mainT : ℂ := (-Complex.ofReal (u.eval x₀)) * (t ^ m - 1)
      set errT : ℂ := α ^ m * t ^ m * ((toC g).eval z - Complex.ofReal (g.eval x₀)) +
          ((toC u).eval z - Complex.ofReal (u.eval x₀))
      have htri := norm_add_le (mainT + errT) (-errT)
      have hcancel : mainT + errT + -errT = mainT := by ring
      rw [hcancel, norm_neg] at htri
      have hgt : 3 * c0 < ‖mainT + errT‖ := by linarith
      exact mul_lt_mul_of_pos_left hgt (pow_pos hρ_pos m)
    linarith [mul_lt_mul_of_pos_left (show 2 * c0 < 3 * c0 by linarith) (pow_pos hρ_pos m)]
  obtain ⟨w, hw_ball, hw_root⟩ := exists_root_in_ball_of_boundary hR_pos hbdry
  have hw_im : 0 < w.im := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have hzStar_im : zStar.im = ρ * α.im := by
      simp [zStar, Complex.add_im, Complex.mul_im]
    have habs : |w.im - zStar.im| ≤ ‖w - zStar‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - zStar)
    have hdiff : zStar.im - w.im < R := by linarith [neg_le_abs (w.im - zStar.im)]
    have hR_le : R ≤ ρ * α.im / 2 := by
      simp only [R]
      calc ρ * ‖α‖ * η = ρ * (η * ‖α‖) := by ring
        _ ≤ ρ * (α.im / 2) := mul_le_mul_of_nonneg_left hη_le_im hρ_pos.le
        _ = ρ * α.im / 2 := by ring
    linarith
  rcases hrr with hF0 | hroots
  · have hbd := hbdry (zStar + R) (by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR_pos.le])
    have hFeq : F = 0 := by simp only [F, hF0, toC_zero]
    simp [hFeq] at hbd
  · linarith [hroots w hw_root]

/-! ## Section 4: Root simplicity and strict root interlacing for coprime pairs -/

/-- Factoring out `rootMultiplicity` of a nonzero polynomial at a real root. -/
private lemma eq_pow_mul_of_rootMultiplicity {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) :
    ∃ g : ℝ[X], p = (X - C r) ^ p.rootMultiplicity r * g ∧ g.eval r ≠ 0 := by
  have hdvd : (X - C r) ^ p.rootMultiplicity r ∣ p := Polynomial.pow_rootMultiplicity_dvd p r
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨g, hg, ?_⟩
  intro hgr
  have hdiv : (X - C r) ∣ g := Polynomial.dvd_iff_isRoot.mpr hgr
  obtain ⟨g', hg'⟩ := hdiv
  have hdvd2 : (X - C r) ^ (p.rootMultiplicity r + 1) ∣ p := by
    refine ⟨g', ?_⟩
    conv_lhs => rw [hg, hg']
    rw [pow_succ]
    ring
  have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd2
  omega

/-- If `∀ t > 0, RealRooted (C t * u + v)`, then `v / u` cannot have a critical point `x₀`
where `v(x₀)/u(x₀) < 0` unless `C t₀ * u + v = 0`. -/
private lemma deriv_ratio_ne_zero_of_all_pos {u v : ℝ[X]}
    (hrr : ∀ t : ℝ, 0 < t → RealRooted (C t * u + v))
    {x₀ : ℝ} (hu0 : u.eval x₀ ≠ 0) (hneg : v.eval x₀ / u.eval x₀ < 0)
    (h_ne : C (-(v.eval x₀ / u.eval x₀)) * u + v ≠ 0) :
    deriv (fun x => v.eval x / u.eval x) x₀ ≠ 0 := by
  intro hder
  let t₀ : ℝ := -(v.eval x₀ / u.eval x₀)
  have ht₀_pos : 0 < t₀ := by linarith
  let h : ℝ[X] := C t₀ * u + v
  have hh0 : h.eval x₀ = 0 := by
    simp only [h, t₀, eval_add, eval_mul, eval_C]
    field_simp [hu0]
    ring
  -- Quotient rule: deriv (v/u) x₀ = (v'(x₀)*u(x₀) - v(x₀)*u'(x₀)) / u(x₀)^2 = 0
  have hdiff_v : HasDerivAt (fun x => v.eval x) (v.derivative.eval x₀) x₀ := v.hasDerivAt x₀
  have hdiff_u : HasDerivAt (fun x => u.eval x) (u.derivative.eval x₀) x₀ := u.hasDerivAt x₀
  have hquot : HasDerivAt (fun x => v.eval x / u.eval x)
      ((v.derivative.eval x₀ * u.eval x₀ - v.eval x₀ * u.derivative.eval x₀) / u.eval x₀ ^ 2) x₀ :=
    hdiff_v.div hdiff_u hu0
  have hq0 : (v.derivative.eval x₀ * u.eval x₀ - v.eval x₀ * u.derivative.eval x₀) / u.eval x₀ ^ 2 = 0 := by
    rw [← hquot.deriv, hder]
  have hnum0 : v.derivative.eval x₀ * u.eval x₀ - v.eval x₀ * u.derivative.eval x₀ = 0 :=
    (div_eq_zero_iff.mp hq0).resolve_right (pow_ne_zero 2 hu0)
  have hhder0 : h.derivative.eval x₀ = 0 := by
    have : h.derivative = C t₀ * u.derivative + v.derivative := by
      simp [h, derivative_add, derivative_mul, derivative_C]
    rw [this, eval_add, eval_mul, eval_C]
    have hmul : (t₀ * u.derivative.eval x₀ + v.derivative.eval x₀) * u.eval x₀ = 0 := by
      have : t₀ * u.eval x₀ = -v.eval x₀ := by simp [t₀]; field_simp [hu0]
      linear_combination u.derivative.eval x₀ * this + hnum0
    exact (mul_eq_zero.mp hmul).resolve_right hu0
  -- So rootMultiplicity x₀ h ≥ 2
  have hm2 : 2 ≤ h.rootMultiplicity x₀ := by
    have h1 : (X - C x₀) ∣ h := Polynomial.dvd_iff_isRoot.mpr hh0
    obtain ⟨q1, hq1⟩ := h1
    have hq1_0 : q1.eval x₀ = 0 := by
      have hdh : h.derivative = q1 + (X - C x₀) * q1.derivative := by
        rw [hq1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      have := congrArg (fun p => p.eval x₀) hdh
      simp [hhder0] at this
      exact this.symm
    have h2 : (X - C x₀) ∣ q1 := Polynomial.dvd_iff_isRoot.mpr hq1_0
    obtain ⟨q2, hq2⟩ := h2
    exact (Polynomial.le_rootMultiplicity_iff h_ne).mpr ⟨q2, by change h = _; rw [hq1, hq2]; ring⟩
  obtain ⟨g, hfac, hg0⟩ := eq_pow_mul_of_rootMultiplicity h_ne x₀
  -- Pick sign s ∈ {1, -1} so -(s * u(x₀) / g(x₀)) < 0
  let s : ℝ := if 0 < u.eval x₀ / g.eval x₀ then 1 else -1
  have hs_ne : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
  have hcs_neg : -((C s * u).eval x₀ / g.eval x₀) < 0 := by
    simp only [eval_mul, eval_C, s]
    have hne : u.eval x₀ / g.eval x₀ ≠ 0 := div_ne_zero hu0 hg0
    split_ifs with hpos
    · rw [one_mul]; linarith
    · push Not at hpos
      have hlt : u.eval x₀ / g.eval x₀ < 0 := lt_of_le_of_ne hpos hne
      have : (-1) * u.eval x₀ / g.eval x₀ = -(u.eval x₀ / g.eval x₀) := by ring
      linarith
  obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hcs_neg
  have hα' : α ^ h.rootMultiplicity x₀ = -(Complex.ofReal ((C s * u).eval x₀) / Complex.ofReal (g.eval x₀)) := by
    simpa using hα
  have hsu0 : (C s * u).eval x₀ ≠ 0 := by simp [mul_ne_zero hs_ne hu0]
  obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac hg0 hsu0 α hα' hαim
  let ε : ℝ := min (δ / 2) (t₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos ht₀_pos)
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_pos : 0 < t₀ + ε * s := by
    have h1 : ε ≤ t₀ / 2 := min_le_right _ _
    have hs_abs : -1 ≤ s := by simp only [s]; split_ifs <;> norm_num
    nlinarith
  have hrr_t : RealRooted (h + C ε * (C s * u)) := by
    have heq : h + C ε * (C s * u) = C (t₀ + ε * s) * u + v := by
      simp only [h, map_add, map_mul]; ring
    rw [heq]
    exact hrr (t₀ + ε * s) ht_pos
  exact hnot ε hε_pos hε_lt hrr_t

/-- Extreme value helper on `[a, b]`: a continuous function vanishing at `a` and `b` and strictly
negative on `(a, b)` has an interior point where `f x₀ < 0` and `deriv f x₀ = 0`. -/
private lemma exists_deriv_eq_zero_of_neg_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (ha : f a = 0) (hb : f b = 0)
    (hneg : ∀ x ∈ Set.Ioo a b, f x < 0) :
    ∃ x₀ ∈ Set.Ioo a b, f x₀ < 0 ∧ deriv f x₀ = 0 := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hx₀_neg : f x₀ < 0 := lt_of_le_of_lt (hx₀_min ⟨hmid.1.le, hmid.2.le⟩) (hneg _ hmid)
  have hx₀_ne_a : x₀ ≠ a := fun h => by rw [h, ha] at hx₀_neg; exact lt_irrefl 0 hx₀_neg
  have hx₀_ne_b : x₀ ≠ b := fun h => by rw [h, hb] at hx₀_neg; exact lt_irrefl 0 hx₀_neg
  have hx₀_ioo : x₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_a.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_b⟩
  have hloc : IsLocalMin f x₀ :=
    hx₀_min.isLocalMin (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2)
  exact ⟨x₀, hx₀_ioo, hx₀_neg, hloc.deriv_eq_zero⟩

/-- Real splitting of a `Nonnegative`, `RealRooted`, nonzero polynomial. -/
private lemma splits_of_realRooted {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) :
    p.Splits := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hd0 : d = 0
    · have hC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
      rw [hC]
      exact Polynomial.Splits.C _
    · have hdegC : (toC p).degree ≠ 0 := by
        have hnat : (toC p).natDegree = p.natDegree :=
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
        intro h0
        have h0' : (toC p).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
        omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (toC p) hdegC
      rw [Polynomial.IsRoot.def] at hz
      have hzim : z.im = 0 := by
        rcases hp with rfl | hroots
        · exact absurd rfl hp0
        · exact hroots z hz
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      have hpr : p.eval z.re = 0 := by
        rw [hz_eq, eval_toC_ofReal] at hz
        exact Complex.ofReal_eq_zero.mp hz
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpr
      have hlin_ne : X - C z.re ≠ 0 := Polynomial.X_sub_C_ne_zero z.re
      have hq_ne : q ≠ 0 := fun h => hp0 (by rw [hq, h, mul_zero])
      have hq_rr : RealRooted q := realRooted_of_mul_right (hq ▸ hp) hlin_ne
      have hq_deg : q.natDegree < d := by
        have : p.natDegree = 1 + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C]
        omega
      rw [hq]
      exact (Polynomial.Splits.X_sub_C z.re).mul (ih _ hq_deg hq_rr hq_ne rfl)

private lemma eq_C_leadingCoeff_mul_prod_roots {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) :
    p = C p.leadingCoeff * (p.roots.map fun r => X - C r).prod :=
  (splits_of_realRooted hp hp0).eq_prod_roots

/-- Sign of a nonzero polynomial on an interval with no roots is constant. -/
private lemma eval_sign_const_on_Ioo {p : ℝ[X]} {a b : ℝ}
    (hno : ∀ x ∈ Set.Ioo a b, p.eval x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < p.eval x) ∨ (∀ x ∈ Set.Ioo a b, p.eval x < 0) := by
  by_cases hne : (Set.Ioo a b).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    rcases lt_or_gt_of_ne (hno x₁ hx₁) with hlt | hgt
    · right
      intro x hx
      by_contra hge; push Not at hge
      have hpos : 0 < p.eval x := lt_of_le_of_ne hge (Ne.symm (hno x hx))
      rcases le_total x₁ x with hle | hle
      · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x₁) (p.eval x) := ⟨hlt.le, hpos.le⟩
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle p.continuous.continuousOn h0
        have hc_ioo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx₁.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩
        exact hno c hc_ioo hce
      · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x₁) (p.eval x) := ⟨hlt.le, hpos.le⟩
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle p.continuous.continuousOn h0
        have hc_ioo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₁.2⟩
        exact hno c hc_ioo hce
    · left
      intro x hx
      by_contra hle'; push Not at hle'
      have hneg : p.eval x < 0 := lt_of_le_of_ne hle' (hno x hx)
      rcases le_total x₁ x with hle | hle
      · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval x₁) := ⟨hneg.le, hgt.le⟩
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle p.continuous.continuousOn h0
        have hc_ioo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx₁.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩
        exact hno c hc_ioo hce
      · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval x₁) := ⟨hneg.le, hgt.le⟩
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle p.continuous.continuousOn h0
        have hc_ioo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₁.2⟩
        exact hno c hc_ioo hce
  · left; intro x hx; exact absurd ⟨x, hx⟩ hne

/-- If `p` is nonnegative, real-rooted, nonzero, and has no root in `(r, ∞)`, then `p > 0` on `(r, ∞)`. -/
private lemma eval_pos_right_of_roots {p : ℝ[X]} (hp_nn : Nonnegative p) (hp_rr : RealRooted p)
    (hp0 : p ≠ 0) {r x : ℝ} (hno : ∀ y, r < y → p.eval y ≠ 0) (hx : r < x) :
    0 < p.eval x := by
  have hpos1 : 0 < p.eval (max x 1) := eval_pos_of_nonnegative hp_nn hp0 (by positivity)
  have hle : x ≤ max x 1 := le_max_left _ _
  by_contra hle0; push Not at hle0
  have hneg : p.eval x < 0 := lt_of_le_of_ne hle0 (hno x hx)
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨hneg.le, hpos1.le⟩
  exact hno c (lt_of_lt_of_le hx hc.1) hce

/-- For coprime `Nonnegative`, `RealRooted`, nonzero `p, q` with `Interleaves p q`:
    1. `p.eval 0 ≠ 0`,
    2. all roots of `p` are simple,
    3. all roots of `q` are simple. -/
private lemma coprime_roots_simple {p q : ℝ[X]}
    (hp_nn : Nonnegative p) (hq_nn : Nonnegative q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hint : Interleaves p q)
    (hcop : ∀ r : ℝ, ¬ (p.eval r = 0 ∧ q.eval r = 0)) :
    p.eval 0 ≠ 0 ∧
    (∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r = 1) ∧
    (∀ s : ℝ, q.eval s = 0 → q.rootMultiplicity s = 1) := by
  have hA : ∀ t : ℝ, 0 < t → RealRooted (C t * p + q) :=
    fun t ht => realRooted_add_of_interleaves hint ht
  have hB : ∀ t : ℝ, 0 < t → RealRooted (C t * (X * p) + q) :=
    fun t ht => realRooted_X_mul_add_of_interleaves hint ht
  have hA_eps : ∀ ε : ℝ, 0 < ε → RealRooted (p + C ε * q) := fun ε hε => by
    have h1 := realRooted_smul (c := ε) (hA (1 / ε) (one_div_pos.mpr hε))
    have heq : C ε * (C (1 / ε) * p + q) = p + C ε * q := by
      rw [mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel hε.ne', map_one, one_mul]
    rwa [heq] at h1
  have hB_eps : ∀ ε : ℝ, 0 < ε → RealRooted (X * p + C ε * q) := fun ε hε => by
    have h1 := realRooted_smul (c := ε) (hB (1 / ε) (one_div_pos.mpr hε))
    have heq : C ε * (C (1 / ε) * (X * p) + q) = X * p + C ε * q := by
      rw [mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel hε.ne', map_one, one_mul]
    rwa [heq] at h1
  -- Helper: if h = X^m * g with Nonnegative h, then g.eval 0 > 0
  have h_eval0_pos : ∀ {f : ℝ[X]} (hf_nn : Nonnegative f) (hf0 : f ≠ 0) {m : ℕ} {g : ℝ[X]},
      f = (X - C 0) ^ m * g → g.eval 0 ≠ 0 → 0 < g.eval 0 := by
    intro f hf_nn _ m g hfac hg0
    have hcoeff : f.coeff m = g.eval 0 := by
      rw [hfac, map_zero, sub_zero, ← Polynomial.coeff_zero_eq_eval_zero]
      simpa using Polynomial.coeff_X_pow_mul g m 0
    exact lt_of_le_of_ne (hcoeff ▸ hf_nn m) (Ne.symm hg0)
  -- 1. p.eval 0 ≠ 0
  have hp_zero : p.eval 0 ≠ 0 := by
    intro hpz
    have hqz : q.eval 0 ≠ 0 := fun h => hcop 0 ⟨hpz, h⟩
    have hqz_pos : 0 < q.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hqz ⊢
      exact lt_of_le_of_ne (hq_nn 0) (Ne.symm hqz)
    have hXp_ne : X * p ≠ 0 := mul_ne_zero X_ne_zero hp0
    have hXp_nn : Nonnegative (X * p) := nonnegative_mul nonnegative_X hp_nn
    have hm2 : 2 ≤ (X * p).rootMultiplicity 0 := by
      have h1 : (X - C 0) ∣ p := Polynomial.dvd_iff_isRoot.mpr hpz
      obtain ⟨p1, hp1⟩ := h1
      exact (Polynomial.le_rootMultiplicity_iff hXp_ne).mpr ⟨p1, by
        rw [hp1]; simp [pow_two]; ring⟩
    obtain ⟨g, hfac, hg0⟩ := eq_pow_mul_of_rootMultiplicity hXp_ne 0
    have hg_pos : 0 < g.eval 0 := h_eval0_pos hXp_nn hXp_ne hfac hg0
    have hc_neg : -(q.eval 0 / g.eval 0) < 0 := by
      have := div_pos hqz_pos hg_pos; linarith
    obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hc_neg
    obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac hg0 hqz α (by simpa using hα) hαim
    exact hnot (δ / 2) (half_pos hδ) (half_lt_self hδ) (hB_eps (δ / 2) (half_pos hδ))
  -- 2. Simple roots of p
  have hp_simple : ∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r = 1 := by
    intro r hpr
    have hm1 : 1 ≤ p.rootMultiplicity r :=
      (Polynomial.le_rootMultiplicity_iff hp0).mpr (by simpa using Polynomial.dvd_iff_isRoot.mpr hpr)
    by_contra hne1
    have hm2 : 2 ≤ p.rootMultiplicity r := by omega
    have hqr : q.eval r ≠ 0 := fun h => hcop r ⟨hpr, h⟩
    have hr_neg : r < 0 := lt_of_le_of_ne (root_le_zero_of_nonnegative hp_nn hp0 hpr)
      (fun h => hp_zero (h ▸ hpr))
    obtain ⟨g, hfac, hg0⟩ := eq_pow_mul_of_rootMultiplicity hp0 r
    rcases lt_or_gt_of_ne (div_ne_zero hqr hg0) with hneg | hpos
    · -- q(r)/g(r) < 0, and r < 0 => q(r)/(r * g(r)) > 0 => -(q(r)/(r*g(r))) < 0
      let g' : ℝ[X] := X * g
      have hfac' : X * p = (X - C r) ^ p.rootMultiplicity r * g' := by
        simp only [g']; conv_lhs => rw [hfac]
        ring
      have hg'0 : g'.eval r ≠ 0 := by simp [g', mul_ne_zero hr_neg.ne hg0]
      have hc_neg : -(q.eval r / g'.eval r) < 0 := by
        have h1 : q.eval r / g'.eval r = (q.eval r / g.eval r) / r := by
          simp [g', eval_mul, eval_X]; ring
        rw [h1]
        have : 0 < (q.eval r / g.eval r) / r := div_pos_of_neg_of_neg hneg hr_neg
        linarith
      obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hc_neg
      obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac' hg'0 hqr α (by simpa using hα) hαim
      exact hnot (δ / 2) (half_pos hδ) (half_lt_self hδ) (hB_eps (δ / 2) (half_pos hδ))
    · have hc_neg : -(q.eval r / g.eval r) < 0 := by linarith
      obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hc_neg
      obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac hg0 hqr α (by simpa using hα) hαim
      exact hnot (δ / 2) (half_pos hδ) (half_lt_self hδ) (hA_eps (δ / 2) (half_pos hδ))
  -- 3. Simple roots of q
  have hq_simple : ∀ s : ℝ, q.eval s = 0 → q.rootMultiplicity s = 1 := by
    intro s hqs
    have hm1 : 1 ≤ q.rootMultiplicity s :=
      (Polynomial.le_rootMultiplicity_iff hq0).mpr (by simpa using Polynomial.dvd_iff_isRoot.mpr hqs)
    by_contra hne1
    have hm2 : 2 ≤ q.rootMultiplicity s := by omega
    have hps : p.eval s ≠ 0 := fun h => hcop s ⟨h, hqs⟩
    have hs_le : s ≤ 0 := root_le_zero_of_nonnegative hq_nn hq0 hqs
    obtain ⟨g, hfac, hg0⟩ := eq_pow_mul_of_rootMultiplicity hq0 s
    rcases lt_or_gt_of_ne (div_ne_zero hps hg0) with hneg | hpos
    · have hs_neg : s < 0 := by
        rcases lt_or_eq_of_le hs_le with hlt | rfl
        · exact hlt
        · exfalso
          have hg_pos : 0 < g.eval 0 := h_eval0_pos hq_nn hq0 hfac hg0
          have hp0_pos : 0 < p.eval 0 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero] at hp_zero ⊢
            exact lt_of_le_of_ne (hp_nn 0) (Ne.symm hp_zero)
          linarith [div_pos hp0_pos hg_pos]
      have hXps : (X * p).eval s ≠ 0 := by simp [mul_ne_zero hs_neg.ne hps]
      have hc_neg : -((X * p).eval s / g.eval s) < 0 := by
        have h1 : (X * p).eval s / g.eval s = s * (p.eval s / g.eval s) := by
          simp [eval_mul, eval_X]; ring
        rw [h1]
        have : 0 < s * (p.eval s / g.eval s) := mul_pos_of_neg_of_neg hs_neg hneg
        linarith
      obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hc_neg
      obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac hg0 hXps α (by simpa using hα) hαim
      have hrr_q : RealRooted (q + C (δ / 2) * (X * p)) := by
        rw [add_comm]; exact hB (δ / 2) (half_pos hδ)
      exact hnot (δ / 2) (half_pos hδ) (half_lt_self hδ) hrr_q
    · have hc_neg : -(p.eval s / g.eval s) < 0 := by linarith
      obtain ⟨α, hα, hαim⟩ := exists_root_neg_im_pos hm2 hc_neg
      obtain ⟨δ, hδ, hnot⟩ := exists_nonreal_root_add_eps hm2 hfac hg0 hps α (by simpa using hα) hαim
      have hrr_q : RealRooted (q + C (δ / 2) * p) := by
        rw [add_comm]; exact hA (δ / 2) (half_pos hδ)
      exact hnot (δ / 2) (half_pos hδ) (half_lt_self hδ) hrr_q
  exact ⟨hp_zero, hp_simple, hq_simple⟩

/-- Three separation facts for coprime `Interleaves p q`:
    (a) between two roots of `p` there is a root of `q`,
    (b) between two roots of `q` there is a root of `p`,
    (c) to the right of any root of `p` there is a root of `q` (in `(r, 0]`). -/
private lemma coprime_roots_separation {p q : ℝ[X]}
    (hp_nn : Nonnegative p) (hq_nn : Nonnegative q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hint : Interleaves p q)
    (hcop : ∀ r : ℝ, ¬ (p.eval r = 0 ∧ q.eval r = 0)) :
    (∀ r₁ r₂ : ℝ, r₁ < r₂ → p.eval r₁ = 0 → p.eval r₂ = 0 →
      (∀ x ∈ Set.Ioo r₁ r₂, p.eval x ≠ 0) → ∃ s ∈ Set.Ioo r₁ r₂, q.eval s = 0) ∧
    (∀ s₁ s₂ : ℝ, s₁ < s₂ → q.eval s₁ = 0 → q.eval s₂ = 0 →
      (∀ x ∈ Set.Ioo s₁ s₂, q.eval x ≠ 0) → ∃ r ∈ Set.Ioo s₁ s₂, p.eval r = 0) ∧
    (∀ r : ℝ, p.eval r = 0 → (∀ x, r < x → p.eval x ≠ 0) → ∃ s, r < s ∧ q.eval s = 0) := by
  have hp_rr : RealRooted p := hint.1
  have hq_rr : RealRooted q := hint.2.1
  have hsimp := coprime_roots_simple hp_nn hq_nn hp0 hq0 hint hcop
  have hp_zero : p.eval 0 ≠ 0 := hsimp.1
  have hA : ∀ t : ℝ, 0 < t → RealRooted (C t * p + q) :=
    fun t ht => realRooted_add_of_interleaves hint ht
  have hB : ∀ t : ℝ, 0 < t → RealRooted (C t * (X * p) + q) :=
    fun t ht => realRooted_X_mul_add_of_interleaves hint ht
  have hA_rev : ∀ t : ℝ, 0 < t → RealRooted (C t * q + p) := fun t ht => by
    have h1 := realRooted_smul (c := t) (hA (1 / t) (one_div_pos.mpr ht))
    have heq : C t * (C (1 / t) * p + q) = C t * q + p := by
      rw [mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel ht.ne', map_one, one_mul, add_comm]
    rwa [heq] at h1
  have hB_rev : ∀ t : ℝ, 0 < t → RealRooted (C t * q + X * p) := fun t ht => by
    have h1 := realRooted_smul (c := t) (hB (1 / t) (one_div_pos.mpr ht))
    have heq : C t * (C (1 / t) * (X * p) + q) = C t * q + X * p := by
      rw [mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel ht.ne', map_one, one_mul, add_comm]
    rwa [heq] at h1
  refine ⟨?_, ?_, ?_⟩
  · -- (a) between consecutive roots r₁ < r₂ of p, q has a root
    intro r₁ r₂ hr12 hp1 hp2 hp_no
    by_contra hno_q
    push Not at hno_q
    have hq_ne_icc : ∀ x ∈ Set.Icc r₁ r₂, q.eval x ≠ 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt1
      · exact fun h => hcop r₁ ⟨hp1, h⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hlt2
      · exact fun h => hcop x ⟨hp2, h⟩
      exact hno_q x ⟨hlt1, hlt2⟩
    have hr2_neg : r₂ < 0 := lt_of_le_of_ne (root_le_zero_of_nonnegative hp_nn hp0 hp2)
      (fun h => hp_zero (h ▸ hp2))
    have hq_sign := eval_sign_const_on_Ioo (p := q) (a := r₁) (b := r₂)
      (fun x hx => hq_ne_icc x ⟨hx.1.le, hx.2.le⟩)
    have hp_sign := eval_sign_const_on_Ioo (p := p) (a := r₁) (b := r₂) hp_no
    have hratio_sign : (∀ x ∈ Set.Ioo r₁ r₂, p.eval x / q.eval x < 0) ∨
        (∀ x ∈ Set.Ioo r₁ r₂, 0 < p.eval x / q.eval x) := by
      rcases hp_sign with hp_pos | hp_neg <;> rcases hq_sign with hq_pos | hq_neg
      · exact Or.inr fun x hx => div_pos (hp_pos x hx) (hq_pos x hx)
      · exact Or.inl fun x hx => div_neg_of_pos_of_neg (hp_pos x hx) (hq_neg x hx)
      · exact Or.inl fun x hx => div_neg_of_neg_of_pos (hp_neg x hx) (hq_pos x hx)
      · exact Or.inr fun x hx => div_pos_of_neg_of_neg (hp_neg x hx) (hq_neg x hx)
    rcases hratio_sign with hneg | hpos
    · have hcont : ContinuousOn (fun x => p.eval x / q.eval x) (Set.Icc r₁ r₂) :=
        p.continuous.continuousOn.div q.continuous.continuousOn hq_ne_icc
      obtain ⟨x₀, hx₀, hx₀_neg, hder⟩ := exists_deriv_eq_zero_of_neg_on_Ioo hr12 hcont
        (by simp [hp1]) (by simp [hp2]) hneg
      have h_ne : C (-(p.eval x₀ / q.eval x₀)) * q + p ≠ 0 := by
        intro h0
        have h1 : (C (-(p.eval x₀ / q.eval x₀)) * q + p).eval r₁ = -(p.eval x₀ / q.eval x₀) * q.eval r₁ := by
          simp [hp1]
        rw [h0, eval_zero] at h1
        exact mul_ne_zero (by linarith) (hq_ne_icc r₁ (Set.left_mem_Icc.mpr hr12.le)) h1.symm
      exact deriv_ratio_ne_zero_of_all_pos hA_rev (hq_ne_icc x₀ ⟨hx₀.1.le, hx₀.2.le⟩) hx₀_neg h_ne hder
    · have hneg' : ∀ x ∈ Set.Ioo r₁ r₂, (X * p).eval x / q.eval x < 0 := by
        intro x hx
        have hx_neg : x < 0 := lt_trans hx.2 hr2_neg
        have : (X * p).eval x / q.eval x = x * (p.eval x / q.eval x) := by
          simp [eval_mul, eval_X]; ring
        rw [this]
        exact mul_neg_of_neg_of_pos hx_neg (hpos x hx)
      have hcont : ContinuousOn (fun x => (X * p).eval x / q.eval x) (Set.Icc r₁ r₂) :=
        (X * p).continuous.continuousOn.div q.continuous.continuousOn hq_ne_icc
      obtain ⟨x₀, hx₀, hx₀_neg, hder⟩ := exists_deriv_eq_zero_of_neg_on_Ioo hr12 hcont
        (by simp [hp1]) (by simp [hp2]) hneg'
      have h_ne : C (-((X * p).eval x₀ / q.eval x₀)) * q + X * p ≠ 0 := by
        intro h0
        have h1 : (C (-((X * p).eval x₀ / q.eval x₀)) * q + X * p).eval r₁ =
            -((X * p).eval x₀ / q.eval x₀) * q.eval r₁ := by simp [hp1]
        rw [h0, eval_zero] at h1
        exact mul_ne_zero (by linarith) (hq_ne_icc r₁ (Set.left_mem_Icc.mpr hr12.le)) h1.symm
      exact deriv_ratio_ne_zero_of_all_pos hB_rev (hq_ne_icc x₀ ⟨hx₀.1.le, hx₀.2.le⟩) hx₀_neg h_ne hder
  · -- (b) between consecutive roots s₁ < s₂ of q, p has a root
    intro s₁ s₂ hs12 hq1 hq2 hq_no
    by_contra hno_p
    push Not at hno_p
    have hp_ne_icc : ∀ x ∈ Set.Icc s₁ s₂, p.eval x ≠ 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt1
      · exact fun h => hcop s₁ ⟨h, hq1⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hlt2
      · exact fun h => hcop x ⟨h, hq2⟩
      exact hno_p x ⟨hlt1, hlt2⟩
    have hs2_le : s₂ ≤ 0 := root_le_zero_of_nonnegative hq_nn hq0 hq2
    have hp_sign := eval_sign_const_on_Ioo (p := p) (a := s₁) (b := s₂)
      (fun x hx => hp_ne_icc x ⟨hx.1.le, hx.2.le⟩)
    have hq_sign := eval_sign_const_on_Ioo (p := q) (a := s₁) (b := s₂) hq_no
    have hratio_sign : (∀ x ∈ Set.Ioo s₁ s₂, q.eval x / p.eval x < 0) ∨
        (∀ x ∈ Set.Ioo s₁ s₂, 0 < q.eval x / p.eval x) := by
      rcases hq_sign with hq_pos | hq_neg <;> rcases hp_sign with hp_pos | hp_neg
      · exact Or.inr fun x hx => div_pos (hq_pos x hx) (hp_pos x hx)
      · exact Or.inl fun x hx => div_neg_of_pos_of_neg (hq_pos x hx) (hp_neg x hx)
      · exact Or.inl fun x hx => div_neg_of_neg_of_pos (hq_neg x hx) (hp_pos x hx)
      · exact Or.inr fun x hx => div_pos_of_neg_of_neg (hq_neg x hx) (hp_neg x hx)
    rcases hratio_sign with hneg | hpos
    · have hcont : ContinuousOn (fun x => q.eval x / p.eval x) (Set.Icc s₁ s₂) :=
        q.continuous.continuousOn.div p.continuous.continuousOn hp_ne_icc
      obtain ⟨x₀, hx₀, hx₀_neg, hder⟩ := exists_deriv_eq_zero_of_neg_on_Ioo hs12 hcont
        (by simp [hq1]) (by simp [hq2]) hneg
      have h_ne : C (-(q.eval x₀ / p.eval x₀)) * p + q ≠ 0 := by
        intro h0
        have h1 : (C (-(q.eval x₀ / p.eval x₀)) * p + q).eval s₁ = -(q.eval x₀ / p.eval x₀) * p.eval s₁ := by
          simp [hq1]
        rw [h0, eval_zero] at h1
        exact mul_ne_zero (by linarith) (hp_ne_icc s₁ (Set.left_mem_Icc.mpr hs12.le)) h1.symm
      exact deriv_ratio_ne_zero_of_all_pos hA (hp_ne_icc x₀ ⟨hx₀.1.le, hx₀.2.le⟩) hx₀_neg h_ne hder
    · -- Must have s₂ < 0, because if s₂ = 0 then p(0) > 0 and q'(0) > 0 forces q/p < 0 near 0-!
      have hs2_neg : s₂ < 0 := by
        rcases lt_or_eq_of_le hs2_le with hlt | rfl
        · exact hlt
        · exfalso
          -- s₂ = 0: q = X * g with g.eval 0 > 0, so for x ∈ (s₁, 0) near 0, q(x) < 0, while p(0) > 0
          have hm1 : q.rootMultiplicity 0 = 1 := hsimp.2.2 0 hq2
          obtain ⟨g, hfac, hg0⟩ := eq_pow_mul_of_rootMultiplicity hq0 0
          rw [hm1, pow_one, map_zero, sub_zero] at hfac
          have hg0_pos : 0 < g.eval 0 := by
            have hc : q.coeff 1 = g.eval 0 := by
              rw [hfac, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
            exact lt_of_le_of_ne (hc ▸ hq_nn 1) (Ne.symm hg0)
          have hp0_pos : 0 < p.eval 0 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero] at hp_zero ⊢
            exact lt_of_le_of_ne (hp_nn 0) (Ne.symm hp_zero)
          -- Continuity of g and p at 0 gives x ∈ (s₁, 0) with g(x) > 0 and p(x) > 0
          obtain ⟨δ1, hδ1, hd1⟩ :=
            Metric.continuousAt_iff.mp g.continuous.continuousAt (g.eval 0) hg0_pos
          obtain ⟨δ2, hδ2, hd2⟩ :=
            Metric.continuousAt_iff.mp p.continuous.continuousAt (p.eval 0) hp0_pos
          let x : ℝ := -(min (min δ1 δ2) (-s₁)) / 2
          have hx_ioo : x ∈ Set.Ioo s₁ 0 := by
            have h1 : 0 < min (min δ1 δ2) (-s₁) := lt_min (lt_min hδ1 hδ2) (by linarith)
            have h2 : min (min δ1 δ2) (-s₁) ≤ -s₁ := min_le_right _ _
            constructor <;> simp only [x] <;> linarith
          have hgx : 0 < g.eval x := by
            have hd : dist x 0 < δ1 := by
              rw [Real.dist_eq, sub_zero, abs_of_neg hx_ioo.2]
              have h1 : min (min δ1 δ2) (-s₁) ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
              simp only [x]; linarith
            have := hd1 hd
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).1]
          have hpx : 0 < p.eval x := by
            have hd : dist x 0 < δ2 := by
              rw [Real.dist_eq, sub_zero, abs_of_neg hx_ioo.2]
              have h1 : min (min δ1 δ2) (-s₁) ≤ δ2 := le_trans (min_le_left _ _) (min_le_right _ _)
              simp only [x]; linarith
            have := hd2 hd
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).1]
          have hqx : q.eval x < 0 := by
            rw [hfac, eval_mul, eval_X]
            exact mul_neg_of_neg_of_pos hx_ioo.2 hgx
          linarith [div_neg_of_neg_of_pos hqx hpx, hpos x hx_ioo]
      have hXp_ne_icc : ∀ x ∈ Set.Icc s₁ s₂, (X * p).eval x ≠ 0 := by
        intro x hx
        have hx_neg : x < 0 := lt_of_le_of_lt hx.2 hs2_neg
        simp [eval_mul, eval_X, mul_ne_zero hx_neg.ne (hp_ne_icc x hx)]
      have hneg' : ∀ x ∈ Set.Ioo s₁ s₂, q.eval x / (X * p).eval x < 0 := by
        intro x hx
        have hx_neg : x < 0 := lt_trans hx.2 hs2_neg
        have : q.eval x / (X * p).eval x = (q.eval x / p.eval x) / x := by
          simp [eval_mul, eval_X]; ring
        rw [this]
        exact div_neg_of_pos_of_neg (hpos x hx) hx_neg
      have hcont : ContinuousOn (fun x => q.eval x / (X * p).eval x) (Set.Icc s₁ s₂) :=
        q.continuous.continuousOn.div (X * p).continuous.continuousOn hXp_ne_icc
      obtain ⟨x₀, hx₀, hx₀_neg, hder⟩ := exists_deriv_eq_zero_of_neg_on_Ioo hs12 hcont
        (by simp [hq1]) (by simp [hq2]) hneg'
      have h_ne : C (-(q.eval x₀ / (X * p).eval x₀)) * (X * p) + q ≠ 0 := by
        intro h0
        have h1 : (C (-(q.eval x₀ / (X * p).eval x₀)) * (X * p) + q).eval s₁ =
            -(q.eval x₀ / (X * p).eval x₀) * (X * p).eval s₁ := by simp [hq1]
        rw [h0, eval_zero] at h1
        exact mul_ne_zero (by linarith) (hXp_ne_icc s₁ (Set.left_mem_Icc.mpr hs12.le)) h1.symm
      exact deriv_ratio_ne_zero_of_all_pos hB (hXp_ne_icc x₀ ⟨hx₀.1.le, hx₀.2.le⟩) hx₀_neg h_ne hder
  · -- (c) to the right of the largest root r of p, q has a root
    intro r hpr hp_right
    by_contra hno_q
    push Not at hno_q
    have hr_neg : r < 0 := lt_of_le_of_ne (root_le_zero_of_nonnegative hp_nn hp0 hpr)
      (fun h => hp_zero (h ▸ hpr))
    have hq_pos_icc : ∀ x ∈ Set.Icc r 0, 0 < q.eval x := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · have hqr : q.eval r ≠ 0 := fun h => hcop r ⟨hpr, h⟩
        by_contra hle; push Not at hle
        have hq_neg : q.eval r < 0 := lt_of_le_of_ne hle hqr
        have hq_pos1 : 0 < q.eval (r + 1) := eval_pos_right_of_roots hq_nn hq_rr hq0 hno_q (by linarith)
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc (by linarith : r ≤ r + 1)
          q.continuous.continuousOn ⟨hq_neg.le, hq_pos1.le⟩
        rcases eq_or_lt_of_le hc.1 with rfl | hgt_r
        · exact hqr hce
        · exact hno_q c hgt_r hce
      · exact eval_pos_right_of_roots hq_nn hq_rr hq0 hno_q hgt
    have hp_pos_ioo : ∀ x ∈ Set.Ioo r 0, 0 < p.eval x :=
      fun x hx => eval_pos_right_of_roots hp_nn hp_rr hp0 hp_right hx.1
    have hq_ne_icc : ∀ x ∈ Set.Icc r 0, q.eval x ≠ 0 := fun x hx => (hq_pos_icc x hx).ne'
    have hneg' : ∀ x ∈ Set.Ioo r 0, (X * p).eval x / q.eval x < 0 := by
      intro x hx
      rw [eval_mul, eval_X]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx.2 (hp_pos_ioo x hx))
        (hq_pos_icc x ⟨hx.1.le, hx.2.le⟩)
    have hcont : ContinuousOn (fun x => (X * p).eval x / q.eval x) (Set.Icc r 0) :=
      (X * p).continuous.continuousOn.div q.continuous.continuousOn hq_ne_icc
    obtain ⟨x₀, hx₀, hx₀_neg, hder⟩ := exists_deriv_eq_zero_of_neg_on_Ioo hr_neg hcont
      (by simp [hpr]) (by simp) hneg'
    have h_ne : C (-((X * p).eval x₀ / q.eval x₀)) * q + X * p ≠ 0 := by
      intro h0
      have h1 : (C (-((X * p).eval x₀ / q.eval x₀)) * q + X * p).eval r =
          -((X * p).eval x₀ / q.eval x₀) * q.eval r := by simp [hpr]
      rw [h0, eval_zero] at h1
      exact mul_ne_zero (by linarith) (hq_ne_icc r (Set.left_mem_Icc.mpr hr_neg.le)) h1.symm
    exact deriv_ratio_ne_zero_of_all_pos hB_rev (hq_ne_icc x₀ ⟨hx₀.1.le, hx₀.2.le⟩) hx₀_neg h_ne hder

/-! ## Section 5: Phase function, telescoping argument bound, and reverse-interlacing dot product -/

/-- Monotonicity of `Complex.arg (z - r)` in real `r` for `z.im > 0`. -/
private lemma arg_sub_ofReal_bounds {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    0 < (z - (r : ℂ)).arg ∧ (z - (r : ℂ)).arg < Real.pi := by
  have him : 0 < (z - (r : ℂ)).im := by simp [hz]
  have hnn : 0 ≤ (z - (r : ℂ)).arg := Complex.arg_nonneg_iff.mpr him.le
  have hne : (z - (r : ℂ)).arg ≠ 0 := by
    intro h0
    have hw_ne : z - (r : ℂ) ≠ 0 := fun hw0 => by
      have := congrArg Complex.im hw0; simp at this; linarith
    have hsin : Real.sin (z - (r : ℂ)).arg = (z - (r : ℂ)).im / ‖z - (r : ℂ)‖ := Complex.sin_arg _
    rw [h0, Real.sin_zero] at hsin
    have hpos : 0 < (z - (r : ℂ)).im / ‖z - (r : ℂ)‖ := div_pos him (norm_pos_iff.mpr hw_ne)
    linarith
  exact ⟨lt_of_le_of_ne hnn hne.symm, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma arg_sub_ofReal_strictMono {z : ℂ} (hz : 0 < z.im) {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    (z - (r₁ : ℂ)).arg < (z - (r₂ : ℂ)).arg := by
  set w₁ : ℂ := z - (r₁ : ℂ)
  set w₂ : ℂ := z - (r₂ : ℂ)
  have h1 := arg_sub_ofReal_bounds hz r₁
  have h2 := arg_sub_ofReal_bounds hz r₂
  have hw1_ne : w₁ ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp [w₁] at this; linarith
  have hw2_ne : w₂ ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp [w₂] at this; linarith
  have hsin : 0 < Real.sin (w₂.arg - w₁.arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hw1_ne, Complex.sin_arg, Complex.cos_arg hw2_ne]
    have hre1 : w₁.re = z.re - r₁ := by simp [w₁]
    have hre2 : w₂.re = z.re - r₂ := by simp [w₂]
    have him1 : w₁.im = z.im := by simp [w₁]
    have him2 : w₂.im = z.im := by simp [w₂]
    rw [hre1, hre2, him1, him2]
    have hcalc : z.im / ‖w₂‖ * ((z.re - r₁) / ‖w₁‖) - (z.re - r₂) / ‖w₂‖ * (z.im / ‖w₁‖) =
        z.im * (r₂ - r₁) / (‖w₁‖ * ‖w₂‖) := by
      have hn1 : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw1_ne
      have hn2 : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw2_ne
      field_simp [hn1, hn2]
      ring
    rw [hcalc]
    have hn1 : 0 < ‖w₁‖ := norm_pos_iff.mpr hw1_ne
    have hn2 : 0 < ‖w₂‖ := norm_pos_iff.mpr hw2_ne
    exact div_pos (mul_pos hz (by linarith)) (mul_pos hn1 hn2)
  by_contra hle; push Not at hle
  have hdiff_le : w₂.arg - w₁.arg ≤ 0 := by linarith
  have hdiff_gt : -Real.pi < w₂.arg - w₁.arg := by linarith
  have hsin_le : Real.sin (w₂.arg - w₁.arg) ≤ 0 := by
    have hpos_neg : 0 ≤ -(w₂.arg - w₁.arg) := by linarith
    have hlt_pi : -(w₂.arg - w₁.arg) ≤ Real.pi := by linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi hpos_neg hlt_pi
    rw [Real.sin_neg] at this
    linarith
  linarith

private lemma arg_sub_ofReal_le_arg {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hr : r ≤ 0) :
    (z - (r : ℂ)).arg ≤ z.arg := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have := arg_sub_ofReal_strictMono hz hlt
    simpa using this.le

/-- Telescoping bound for strictly alternating lists of angles. -/
private lemma telescoping_alt_eq {a b : List ℝ} (hlen : a.length = b.length)
    (h1 : ∀ i (h : i < a.length), a[i] < b[i]'(by omega))
    (h2 : ∀ i (h : i + 1 < a.length), b[i]'(by omega) < a[i + 1]) :
    (0 ≤ b.sum - a.sum) ∧
    (∀ hne : 0 < a.length, b.sum - a.sum ≤ b[b.length - 1]'(by omega) - a[0]) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨by simp, fun h => by simp at h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxy : x < y := h1 0 (by simp)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, add_zero]
          exact ⟨by linarith, fun _ => by simp⟩
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have hyx' : y < x' := h2 0 (by simp)
          have h1' : ∀ i (h : i < (x' :: xs').length), (x' :: xs')[i] < (y' :: ys')[i]'(by omega) :=
            fun i hi => h1 (i + 1) (by simpa using Nat.succ_lt_succ hi)
          have h2' : ∀ i (h : i + 1 < (x' :: xs').length), (y' :: ys')[i]'(by omega) < (x' :: xs')[i + 1] :=
            fun i hi => h2 (i + 1) (by simpa using Nat.succ_lt_succ hi)
          obtain ⟨hih_nn, hih_le⟩ := ih hlen h1' h2'
          have hle_tail := hih_le (by simp)
          simp only [List.sum_cons] at hih_nn hle_tail ⊢
          refine ⟨by linarith, fun _ => ?_⟩
          have hlast : (y :: y' :: ys')[(y :: y' :: ys').length - 1]'(by simp) =
              (y' :: ys')[(y' :: ys').length - 1]'(by simp) := by simp
          rw [hlast]
          simp only [List.getElem_cons_zero] at hle_tail ⊢
          linarith

/-- Phase sum of real roots for a real-rooted polynomial at `z ∈ ℍ`. -/
private noncomputable def phase (p : ℝ[X]) (z : ℂ) : ℝ :=
  (Multiset.map (fun r : ℝ => (z - (r : ℂ)).arg) p.roots).sum

private lemma phase_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    phase (p * q) z = phase p z + phase q z := by
  simp only [phase, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]

/-- Polar form `(toC p).eval z = R * exp (phase p z * I)` with `R > 0`. -/
private lemma eval_toC_polar {p : ℝ[X]} (hp_nn : Nonnegative p) (hp_rr : RealRooted p)
    (hp0 : p ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∃ R : ℝ, 0 < R ∧ (toC p).eval z = (R : ℂ) * Complex.exp ((phase p z : ℂ) * I) := by
  have hfac := eq_C_leadingCoeff_mul_prod_roots hp_rr hp0
  have hlc : 0 < p.leadingCoeff := leadingCoeff_pos_of_nonnegative hp_nn hp0
  have hprod : ∀ M : Multiset ℝ,
      (Multiset.map (fun r : ℝ => z - (r : ℂ)) M).prod =
        (((Multiset.map (fun r : ℝ => ‖z - (r : ℂ)‖) M).prod : ℝ) : ℂ) *
          Complex.exp ((((Multiset.map (fun r : ℝ => (z - (r : ℂ)).arg) M).sum : ℝ) : ℂ) * I) ∧
      0 < (Multiset.map (fun r : ℝ => ‖z - (r : ℂ)‖) M).prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      obtain ⟨ih_eq, ih_pos⟩ := ih
      have hw_ne : z - (r : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hw_pos : 0 < ‖z - (r : ℂ)‖ := norm_pos_iff.mpr hw_ne
      have hw_polar : z - (r : ℂ) = (‖z - (r : ℂ)‖ : ℂ) * Complex.exp (((z - (r : ℂ)).arg : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I (z - (r : ℂ))).symm
      refine ⟨?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        rw [ih_eq]
        conv_lhs => rw [hw_polar]
        rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      · simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_pos hw_pos ih_pos
  obtain ⟨hpeq, hppos⟩ := hprod p.roots
  refine ⟨p.leadingCoeff * (Multiset.map (fun r : ℝ => ‖z - (r : ℂ)‖) p.roots).prod,
    mul_pos hlc hppos, ?_⟩
  conv_lhs => rw [hfac]
  rw [toC_mul, toC_C, eval_mul, eval_C]
  have hmap : toC ((Multiset.map (fun r : ℝ => X - C r) p.roots).prod) =
      (Multiset.map (fun r : ℝ => X - C (r : ℂ)) p.roots).prod := by
    rw [toC, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    ext r
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hev : (Multiset.map ((eval z) ∘ fun r : ℝ => X - C (r : ℂ)) p.roots) =
      Multiset.map (fun r : ℝ => z - (r : ℂ)) p.roots := by
    congr 1; ext r; simp
  rw [hev, hpeq]
  simp only [phase, Complex.ofReal_mul]
  ring

/-- Helper: strict interleaving of two disjoint strictly sorted lists satisfying (a), (b), (c). -/
private lemma sorted_lists_phase_bound {rs ss : List ℝ}
    (hrs : rs.Pairwise (· < ·)) (hss : ss.Pairwise (· < ·))
    (hdisj : ∀ r ∈ rs, r ∉ ss)
    (hss_le : ∀ s ∈ ss, s ≤ 0)
    (ha : ∀ i (hi : i + 1 < rs.length), ∃ s ∈ ss, rs[i] < s ∧ s < rs[i + 1])
    (hb : ∀ j (hj : j + 1 < ss.length), ∃ r ∈ rs, ss[j] < r ∧ r < ss[j + 1])
    (hc : ∀ hne : 0 < rs.length, ∃ s ∈ ss, rs[rs.length - 1] < s)
    {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (ss.map fun s : ℝ => (z - (s : ℂ)).arg).sum - (rs.map fun r : ℝ => (z - (r : ℂ)).arg).sum ∧
    (ss.map fun s : ℝ => (z - (s : ℂ)).arg).sum - (rs.map fun r : ℝ => (z - (r : ℂ)).arg).sum ≤ z.arg := by
  -- Helper: getElem monotonicity for Pairwise (<)
  have hmono_r : ∀ {i j} (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i] < rs[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hrs _ _ hi hj hij
  have hmono_s : ∀ {i j} (hi : i < ss.length) (hj : j < ss.length), i < j → ss[i] < ss[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hss _ _ hi hj hij
  -- For any r ∈ rs and s ∈ ss, r ≠ s
  have hne_rs : ∀ r ∈ rs, ∀ s ∈ ss, r ≠ s := fun r hr s hs hEq => hdisj r hr (hEq ▸ hs)
  -- Case 1: rs = []
  by_cases hrs0 : rs.length = 0
  · have hrs_nil : rs = [] := List.eq_nil_of_length_eq_zero hrs0
    subst hrs_nil
    cases ss with
    | nil =>
      simp only [List.map_nil, List.sum_nil, sub_self]
      exact ⟨le_rfl, by have := (arg_sub_ofReal_bounds hz 0).1.le; simpa using this⟩
    | cons s₁ ss' =>
      cases ss' with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
        exact ⟨(arg_sub_ofReal_bounds hz s₁).1.le,
          arg_sub_ofReal_le_arg hz (hss_le s₁ (by simp))⟩
      | cons s₂ ss'' =>
        obtain ⟨r, hr, _, _⟩ := hb 0 (by simp)
        exact absurd hr List.not_mem_nil
  -- Case 2: rs.length > 0
  have hrs_pos : 0 < rs.length := Nat.pos_of_ne_zero hrs0
  -- From hc, ss is nonempty
  obtain ⟨s_hi, hs_hi_mem, _⟩ := hc hrs_pos
  have hss_pos : 0 < ss.length := List.length_pos_of_mem hs_hi_mem
  -- Count: between consecutive rs there is an ss, plus one after rs.last => rs.length ≤ ss.length
  -- Between consecutive ss there is an rs => ss.length ≤ rs.length + 1
  -- Even better: prove directly that either
  --   (I) rs[0] < ss[0] and rs.length = ss.length and ∀ i, rs[i] < ss[i] and ∀ i+1, ss[i] < rs[i+1]
  --   (II) ss[0] < rs[0] and ss.length = rs.length + 1 and ∀ i, rs[i] < ss[i+1] and ∀ i, ss[i] < rs[i]
  -- Prove both by a tiny induction on idx!
  have hlt_or_gt : rs[0] < ss[0] ∨ ss[0] < rs[0] :=
    lt_or_gt_of_ne (hne_rs rs[0] (List.getElem_mem _) ss[0] (List.getElem_mem _) )
  -- Helper: if x < y and y is in a sorted list L and no element of L is in (x, y), find index!
  -- Actually, proving the exact alternating index inequalities by strong induction on k:
  rcases hlt_or_gt with h0 | h0
  · -- Pattern I: rs[0] < ss[0]
    have hstep : ∀ k (hk : k < rs.length), ∃ hks : k < ss.length, rs[k] < ss[k]'hks ∧
        (∀ hk' : k + 1 < rs.length, ss[k]'hks < rs[k + 1]) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨hss_pos, h0, fun hk' => ?_⟩
        obtain ⟨s, hs_mem, h1, h2⟩ := ha 0 hk'
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact h2
        · exact lt_trans (hmono_s hss_pos hj hjpos) h2
      | succ k ih =>
        intro hk
        obtain ⟨hks, hrk_lt, hsk_lt⟩ := ih (by omega)
        have hsk_lt' : ss[k] < rs[k + 1] := hsk_lt hk
        -- Find an element of ss > rs[k+1]
        have hex_s : ∃ s ∈ ss, rs[k + 1] < s := by
          by_cases hlast : k + 2 < rs.length
          · obtain ⟨s, hs, h1, _⟩ := ha (k + 1) hlast; exact ⟨s, hs, h1⟩
          · have heq : rs[rs.length - 1]'(by omega) = rs[k + 1]'hk := by congr 1; omega
            obtain ⟨s, hs, h1⟩ := hc hrs_pos
            exact ⟨s, hs, by linarith⟩
        obtain ⟨s, hs_mem, hs_gt⟩ := hex_s
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
        have hj_gt : k < j := by
          by_contra hle; push Not at hle
          have : ss[j] ≤ ss[k] := by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (hmono_s hj hks hlt).le
          linarith
        have hks1 : k + 1 < ss.length := by omega
        -- Show rs[k+1] < ss[k+1]
        have hr_lt_s : rs[k + 1] < ss[k + 1] := by
          by_contra hle; push Not at hle
          have hlt : ss[k + 1] < rs[k + 1] :=
            lt_of_le_of_ne hle (Ne.symm (hne_rs _ (List.getElem_mem _) _ (List.getElem_mem _)))
          obtain ⟨r', hr'_mem, h1, h2⟩ := hb k hks1
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
          have hi_gt : k < i := by
            by_contra hle'; push Not at hle'
            have : rs[i] ≤ rs[k] := by
              rcases eq_or_lt_of_le hle' with rfl | hlt'
              · exact le_rfl
              · exact (hmono_r hi (by omega) hlt').le
            linarith
          have hi_lt : i < k + 1 := by
            by_contra hge'; push Not at hge'
            have : rs[k + 1] ≤ rs[i] := by
              rcases eq_or_lt_of_le hge' with rfl | hlt'
              · exact le_rfl
              · exact (hmono_r hk hi hlt').le
            linarith
          omega
        refine ⟨hks1, hr_lt_s, fun hk' => ?_⟩
        obtain ⟨s', hs'_mem, h1, h2⟩ := ha (k + 1) hk'
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hs'_mem
        have hj'_ge : k + 1 ≤ j' := by
          by_contra hlt'; push Not at hlt'
          have : ss[j'] ≤ ss[k] := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt') with rfl | hlt2
            · exact le_rfl
            · exact (hmono_s hj' hks hlt2).le
          linarith
        rcases eq_or_lt_of_le hj'_ge with rfl | hlt'
        · exact h2
        · exact lt_trans (hmono_s hks1 hj' hlt') h2
    -- Prove ss.length = rs.length (cannot have ss.length ≥ rs.length + 1)
    have hlen : rs.length = ss.length := by
      obtain ⟨hlast_s, hlast_lt, _⟩ := hstep (rs.length - 1) (by omega)
      have hle : rs.length ≤ ss.length := by omega
      by_contra hne
      have hgt : rs.length < ss.length := by omega
      obtain ⟨r', hr'_mem, h1, _⟩ := hb (rs.length - 1) (by omega)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
      have hri_le : rs[i] ≤ rs[rs.length - 1] := by
        rcases eq_or_lt_of_le (show i ≤ rs.length - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (hmono_r hi (by omega) hlt).le
      linarith
    -- Apply telescoping_alt_eq to mapped angle lists!
    let A := rs.map fun r : ℝ => (z - (r : ℂ)).arg
    let B := ss.map fun s : ℝ => (z - (s : ℂ)).arg
    have hAB_len : A.length = B.length := by simp [A, B, hlen]
    have hAB1 : ∀ i (hi : i < A.length), A[i] < B[i]'(by omega) := fun i hi => by
      simp only [A, B, List.getElem_map]
      obtain ⟨_, hlt, _⟩ := hstep i (by simpa [A] using hi)
      exact arg_sub_ofReal_strictMono hz hlt
    have hAB2 : ∀ i (hi : i + 1 < A.length), B[i]'(by omega) < A[i + 1] := fun i hi => by
      simp only [A, B, List.getElem_map]
      obtain ⟨_, _, hlt2⟩ := hstep i (by simp [A] at hi; omega)
      exact arg_sub_ofReal_strictMono hz (hlt2 (by simpa [A] using hi))
    obtain ⟨hnn, hle⟩ := telescoping_alt_eq hAB_len hAB1 hAB2
    have htop := hle (by simpa [A] using hrs_pos)
    have hblast : B[B.length - 1]'(by simp [B]; omega) ≤ z.arg := by
      simp only [B, List.length_map, List.getElem_map]
      exact arg_sub_ofReal_le_arg hz (hss_le _ (List.getElem_mem _))
    have ha0 : (0 : ℝ) < A[0]'(by simpa [A] using hrs_pos) := by
      simp only [A, List.getElem_map]
      exact (arg_sub_ofReal_bounds hz _).1
    exact ⟨hnn, by linarith⟩
  · -- Pattern II: ss[0] < rs[0]
    have hstep : ∀ k (hk : k < rs.length), ∃ hks : k + 1 < ss.length,
        ss[k]'(by omega) < rs[k] ∧ rs[k] < ss[k + 1]'hks := by
      intro k
      induction k with
      | zero =>
        intro hk
        -- Find s ∈ ss with rs[0] < s
        have hex_s : ∃ s ∈ ss, rs[0] < s := by
          by_cases h1 : 1 < rs.length
          · obtain ⟨s, hs, hgt, _⟩ := ha 0 h1; exact ⟨s, hs, hgt⟩
          · have heq : rs[rs.length - 1]'(by omega) = rs[0]'hk := by congr 1; omega
            obtain ⟨s, hs, hgt⟩ := hc hrs_pos
            exact ⟨s, hs, by linarith⟩
        obtain ⟨s, hs_mem, hs_gt⟩ := hex_s
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
        have hj_pos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hp
          · linarith
          · exact hp
        have hs1 : 1 < ss.length := by omega
        have hr0_lt_s1 : rs[0] < ss[1] := by
          by_contra hle; push Not at hle
          have hlt : ss[1] < rs[0] :=
            lt_of_le_of_ne hle (Ne.symm (hne_rs _ (List.getElem_mem _) _ (List.getElem_mem _)))
          obtain ⟨r', hr'_mem, _, h2⟩ := hb 0 hs1
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
          have : rs[0] ≤ rs[i] := by
            rcases Nat.eq_zero_or_pos i with rfl | hip
            · exact le_rfl
            · exact (hmono_r hrs_pos hi hip).le
          linarith
        exact ⟨hs1, h0, hr0_lt_s1⟩
      | succ k ih =>
        intro hk
        obtain ⟨hks1, _, hrk_lt_s1⟩ := ih (by omega)
        -- Show ss[k+1] < rs[k+1]
        have hs1_lt_rk1 : ss[k + 1] < rs[k + 1] := by
          obtain ⟨s, hs_mem, h1, h2⟩ := ha k hk
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
          have hj_ge : k + 1 ≤ j := by
            by_contra hlt; push Not at hlt
            have : ss[j] ≤ ss[k] := by
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt2
              · exact le_rfl
              · exact (hmono_s hj (by omega) hlt2).le
            obtain ⟨_, hsk_lt, _⟩ := ih (by omega)
            linarith
          rcases eq_or_lt_of_le hj_ge with rfl | hlt
          · exact h2
          · exact lt_trans (hmono_s hks1 hj hlt) h2
        -- Find s ∈ ss with rs[k+1] < s
        have hex_s : ∃ s ∈ ss, rs[k + 1] < s := by
          by_cases hlast : k + 2 < rs.length
          · obtain ⟨s, hs, h1, _⟩ := ha (k + 1) hlast; exact ⟨s, hs, h1⟩
          · have heq : rs[rs.length - 1]'(by omega) = rs[k + 1]'hk := by congr 1; omega
            obtain ⟨s, hs, h1⟩ := hc hrs_pos
            exact ⟨s, hs, by linarith⟩
        obtain ⟨s, hs_mem, hs_gt⟩ := hex_s
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
        have hj_gt : k + 1 < j := by
          by_contra hle; push Not at hle
          have : ss[j] ≤ ss[k + 1] := by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (hmono_s hj hks1 hlt).le
          linarith
        have hks2 : k + 2 < ss.length := by omega
        have hr_lt_s : rs[k + 1] < ss[k + 2] := by
          by_contra hle; push Not at hle
          have hlt : ss[k + 2] < rs[k + 1] :=
            lt_of_le_of_ne hle (Ne.symm (hne_rs _ (List.getElem_mem _) _ (List.getElem_mem _)))
          obtain ⟨r', hr'_mem, h1, h2⟩ := hb (k + 1) hks2
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
          have hi_gt : k < i := by
            by_contra hle'; push Not at hle'
            have : rs[i] ≤ rs[k] := by
              rcases eq_or_lt_of_le hle' with rfl | hlt'
              · exact le_rfl
              · exact (hmono_r hi (by omega) hlt').le
            linarith
          have hi_lt : i < k + 1 := by
            by_contra hge'; push Not at hge'
            have : rs[k + 1] ≤ rs[i] := by
              rcases eq_or_lt_of_le hge' with rfl | hlt'
              · exact le_rfl
              · exact (hmono_r hk hi hlt').le
            linarith
          omega
        exact ⟨hks2, hs1_lt_rk1, hr_lt_s⟩
    -- Prove ss.length = rs.length + 1
    have hlen : ss.length = rs.length + 1 := by
      obtain ⟨hlast_s, _, hlast_lt⟩ := hstep (rs.length - 1) (by omega)
      have hge : rs.length + 1 ≤ ss.length := by omega
      by_contra hne
      have hgt : rs.length + 1 < ss.length := by omega
      obtain ⟨r', hr'_mem, h1, _⟩ := hb rs.length hgt
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
      have hri_le : rs[i] ≤ rs[rs.length - 1] := by
        rcases eq_or_lt_of_le (show i ≤ rs.length - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (hmono_r hi (by omega) hlt).le
      have hidx : ss[rs.length - 1 + 1]'hlast_s = ss[rs.length]'(by omega) := by congr 1; omega
      rw [hidx] at hlast_lt
      linarith
    -- Split ss = s₀ :: ss' and apply telescoping_alt_eq to (rs, ss')
    cases ss with
    | nil => simp at hlen
    | cons s₀ ss' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      let A := rs.map fun r : ℝ => (z - (r : ℂ)).arg
      let B' := ss'.map fun s : ℝ => (z - (s : ℂ)).arg
      have hAB_len : A.length = B'.length := by simp [A, B', hlen]
      have hAB1 : ∀ i (hi : i < A.length), A[i] < B'[i]'(by omega) := fun i hi => by
        simp only [A, B', List.getElem_map]
        obtain ⟨_, _, hlt⟩ := hstep i (by simpa [A] using hi)
        simpa using arg_sub_ofReal_strictMono hz hlt
      have hAB2 : ∀ i (hi : i + 1 < A.length), B'[i]'(by omega) < A[i + 1] := fun i hi => by
        simp only [A, B', List.getElem_map]
        obtain ⟨_, hlt, _⟩ := hstep (i + 1) (by simpa [A] using hi)
        simpa using arg_sub_ofReal_strictMono hz hlt
      obtain ⟨hnn, hle⟩ := telescoping_alt_eq hAB_len hAB1 hAB2
      have htop := hle (by simpa [A] using hrs_pos)
      have hs0_pos : 0 < (z - (s₀ : ℂ)).arg := (arg_sub_ofReal_bounds hz s₀).1
      have hs0_lt_a0 : (z - (s₀ : ℂ)).arg < A[0]'(by simpa [A] using hrs_pos) := by
        simp only [A, List.getElem_map]
        exact arg_sub_ofReal_strictMono hz (by simpa using h0)
      have hblast : B'[B'.length - 1]'(by simp [B']; omega) ≤ z.arg := by
        simp only [B', List.length_map, List.getElem_map]
        exact arg_sub_ofReal_le_arg hz (hss_le _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
      change 0 ≤ (z - (s₀ : ℂ)).arg + B'.sum - A.sum ∧ (z - (s₀ : ℂ)).arg + B'.sum - A.sum ≤ z.arg
      exact ⟨by linarith, by linarith⟩

/-- Main phase inequality for `Interleaves p q` (without coprimality assumption!). -/
private lemma phase_diff_bounds {p q : ℝ[X]}
    (hp_nn : Nonnegative p) (hq_nn : Nonnegative q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hint : Interleaves p q) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ phase q z - phase p z ∧ phase q z - phase p z ≤ z.arg := by
  -- Strong induction on p.natDegree + q.natDegree to cancel common real roots!
  induction hdeg : p.natDegree + q.natDegree using Nat.strong_induction_on generalizing p q with
  | _ d ih =>
    by_cases hcommon : ∃ r : ℝ, p.eval r = 0 ∧ q.eval r = 0
    · obtain ⟨r, hpr, hqr⟩ := hcommon
      have hr_le : r ≤ 0 := root_le_zero_of_nonnegative hp_nn hp0 hpr
      obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hpr
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
      have hlin_ne : X - C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hp1_ne : p₁ ≠ 0 := fun h => hp0 (by rw [hp₁, h, mul_zero])
      have hq1_ne : q₁ ≠ 0 := fun h => hq0 (by rw [hq₁, h, mul_zero])
      have hp1_rr : RealRooted p₁ := realRooted_of_mul_right (hp₁ ▸ hint.1) hlin_ne
      have hq1_rr : RealRooted q₁ := realRooted_of_mul_right (hq₁ ▸ hint.2.1) hlin_ne
      -- Nonnegativity of p₁ and q₁ from their real factorization (roots ≤ 0, leadingCoeff > 0)!
      have hnn_of_factor : ∀ {f : ℝ[X]} (hfrr : RealRooted f) (hf0 : f ≠ 0),
          0 < f.leadingCoeff → (∀ t ∈ f.roots, t ≤ 0) → Nonnegative f := by
        intro f hfrr hf0 hlc hroots
        rw [eq_C_leadingCoeff_mul_prod_roots hfrr hf0]
        apply nonnegative_mul (nonnegative_C hlc.le)
        clear hfrr hf0 hlc
        generalize hM : f.roots = M
        rw [hM] at hroots
        clear hM
        induction M using Multiset.induction_on with
        | empty => simp [nonnegative_one]
        | cons t s ihs =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          exact nonnegative_mul (nonnegative_X_sub_C (hroots t (Multiset.mem_cons_self _ _)))
            (ihs fun u hu => hroots u (Multiset.mem_cons_of_mem hu))
      have hp1_lc : 0 < p₁.leadingCoeff := by
        have hlc := leadingCoeff_pos_of_nonnegative hp_nn hp0
        rw [hp₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul] at hlc
        exact hlc
      have hq1_lc : 0 < q₁.leadingCoeff := by
        have hlc := leadingCoeff_pos_of_nonnegative hq_nn hq0
        rw [hq₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul] at hlc
        exact hlc
      have hp1_nn : Nonnegative p₁ := hnn_of_factor hp1_rr hp1_ne hp1_lc fun t ht => by
        have htp : p.eval t = 0 := by
          rw [hp₁, eval_mul, (Polynomial.mem_roots hp1_ne).mp ht, mul_zero]
        exact root_le_zero_of_nonnegative hp_nn hp0 htp
      have hq1_nn : Nonnegative q₁ := hnn_of_factor hq1_rr hq1_ne hq1_lc fun t ht => by
        have htq : q.eval t = 0 := by
          rw [hq₁, eval_mul, (Polynomial.mem_roots hq1_ne).mp ht, mul_zero]
        exact root_le_zero_of_nonnegative hq_nn hq0 htq
      have hint1 : Interleaves p₁ q₁ := by
        refine ⟨hp1_rr, hq1_rr, fun a b ha hb => ?_⟩
        have h := hint.2.2 a b ha hb
        have heq : (C a * X + C b) * p + q = (X - C r) * ((C a * X + C b) * p₁ + q₁) := by
          rw [hp₁, hq₁]; ring
        rw [heq] at h
        exact realRooted_of_mul_right h hlin_ne
      have hdeg_lt : p₁.natDegree + q₁.natDegree < d := by
        have hd1 : p.natDegree = 1 + p₁.natDegree := by
          rw [hp₁, Polynomial.natDegree_mul hlin_ne hp1_ne, Polynomial.natDegree_X_sub_C]
        have hd2 : q.natDegree = 1 + q₁.natDegree := by
          rw [hq₁, Polynomial.natDegree_mul hlin_ne hq1_ne, Polynomial.natDegree_X_sub_C]
        omega
      have hih := ih _ hdeg_lt hp1_nn hq1_nn hp1_ne hq1_ne hint1 rfl
      rw [hp₁, hq₁, phase_mul hlin_ne hp1_ne, phase_mul hlin_ne hq1_ne]
      simpa using hih
    · -- Coprime case!
      push Not at hcommon
      have hcop : ∀ r : ℝ, ¬ (p.eval r = 0 ∧ q.eval r = 0) :=
        fun r ⟨h1, h2⟩ => hcommon r h1 h2
      have hsimp := coprime_roots_simple hp_nn hq_nn hp0 hq0 hint hcop
      have hsep := coprime_roots_separation hp_nn hq_nn hp0 hq0 hint hcop
      -- Build sorted nodup root lists rs and ss
      have hp_nodup : p.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro r
        rw [Polynomial.count_roots]
        by_cases hr : p.eval r = 0
        · rw [hsimp.2.1 r hr]
        · rw [Polynomial.rootMultiplicity_eq_zero hr]; exact Nat.zero_le 1
      have hq_nodup : q.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro s
        rw [Polynomial.count_roots]
        by_cases hs : q.eval s = 0
        · rw [hsimp.2.2 s hs]
        · rw [Polynomial.rootMultiplicity_eq_zero hs]; exact Nat.zero_le 1
      let rs : List ℝ := p.roots.sort (· ≤ ·)
      let ss : List ℝ := q.roots.sort (· ≤ ·)
      have hrs_coe : (rs : Multiset ℝ) = p.roots := Multiset.sort_eq p.roots (· ≤ ·)
      have hss_coe : (ss : Multiset ℝ) = q.roots := Multiset.sort_eq q.roots (· ≤ ·)
      have hrs_nodup : rs.Nodup := by
        rw [← Multiset.coe_nodup, hrs_coe]; exact hp_nodup
      have hss_nodup : ss.Nodup := by
        rw [← Multiset.coe_nodup, hss_coe]; exact hq_nodup
      have hrs_sorted : rs.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.roots (· ≤ ·)
      have hss_sorted : ss.Pairwise (· ≤ ·) := Multiset.pairwise_sort q.roots (· ≤ ·)
      have hrs_strict : rs.Pairwise (· < ·) :=
        (hrs_sorted.and hrs_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
      have hss_strict : ss.Pairwise (· < ·) :=
        (hss_sorted.and hss_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
      have hmem_rs : ∀ r, r ∈ rs ↔ p.eval r = 0 := fun r => by
        rw [← Multiset.mem_coe, hrs_coe, Polynomial.mem_roots hp0]; rfl
      have hmem_ss : ∀ s, s ∈ ss ↔ q.eval s = 0 := fun s => by
        rw [← Multiset.mem_coe, hss_coe, Polynomial.mem_roots hq0]; rfl
      have hmono_r : ∀ {i j} (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i] < rs[j] :=
        fun hi hj hij => List.pairwise_iff_getElem.mp hrs_strict _ _ hi hj hij
      have hmono_s : ∀ {i j} (hi : i < ss.length) (hj : j < ss.length), i < j → ss[i] < ss[j] :=
        fun hi hj hij => List.pairwise_iff_getElem.mp hss_strict _ _ hi hj hij
      have hdisj : ∀ r ∈ rs, r ∉ ss := fun r hr hs =>
        hcop r ⟨(hmem_rs r).mp hr, (hmem_ss r).mp hs⟩
      have hss_le : ∀ s ∈ ss, s ≤ 0 := fun s hs =>
        root_le_zero_of_nonnegative hq_nn hq0 ((hmem_ss s).mp hs)
      have ha_list : ∀ i (hi : i + 1 < rs.length), ∃ s ∈ ss, rs[i] < s ∧ s < rs[i + 1] := by
        intro i hi
        have hp_no : ∀ x ∈ Set.Ioo rs[i] rs[i + 1], p.eval x ≠ 0 := by
          intro x hx hpx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem_rs x).mpr hpx)
          have h1 : i < j := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact lt_irrefl _ hx.1
            · linarith [hmono_r hj (by omega) hlt, hx.1]
          have h2 : j < i + 1 := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact lt_irrefl _ hx.2
            · linarith [hmono_r hi hj hlt, hx.2]
          omega
        obtain ⟨s, hs, hqs⟩ := hsep.1 rs[i] rs[i + 1] (hmono_r (by omega) hi (Nat.lt_succ_self i))
          ((hmem_rs _).mp (List.getElem_mem _)) ((hmem_rs _).mp (List.getElem_mem _)) hp_no
        exact ⟨s, (hmem_ss s).mpr hqs, hs.1, hs.2⟩
      have hb_list : ∀ j (hj : j + 1 < ss.length), ∃ r ∈ rs, ss[j] < r ∧ r < ss[j + 1] := by
        intro j hj
        have hq_no : ∀ x ∈ Set.Ioo ss[j] ss[j + 1], q.eval x ≠ 0 := by
          intro x hx hqx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem_ss x).mpr hqx)
          have h1 : j < i := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact lt_irrefl _ hx.1
            · linarith [hmono_s hi (by omega) hlt, hx.1]
          have h2 : i < j + 1 := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact lt_irrefl _ hx.2
            · linarith [hmono_s hj hi hlt, hx.2]
          omega
        obtain ⟨r, hr, hpr⟩ := hsep.2.1 ss[j] ss[j + 1] (hmono_s (by omega) hj (Nat.lt_succ_self j))
          ((hmem_ss _).mp (List.getElem_mem _)) ((hmem_ss _).mp (List.getElem_mem _)) hq_no
        exact ⟨r, (hmem_rs r).mpr hpr, hr.1, hr.2⟩
      have hc_list : ∀ hne : 0 < rs.length, ∃ s ∈ ss, rs[rs.length - 1] < s := by
        intro hne
        have hp_right : ∀ x, rs[rs.length - 1] < x → p.eval x ≠ 0 := by
          intro x hx hpx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem_rs x).mpr hpx)
          rcases eq_or_lt_of_le (show i ≤ rs.length - 1 by omega) with rfl | hlt
          · exact lt_irrefl _ hx
          · linarith [hmono_r hi (by omega) hlt]
        obtain ⟨s, hs, hqs⟩ := hsep.2.2 rs[rs.length - 1]
          ((hmem_rs _).mp (List.getElem_mem _)) hp_right
        exact ⟨s, (hmem_ss s).mpr hqs, hs⟩
      have hbound := sorted_lists_phase_bound hrs_strict hss_strict hdisj hss_le ha_list hb_list hc_list hz
      have hp_phase : phase p z = (rs.map fun r : ℝ => (z - (r : ℂ)).arg).sum := by
        simp only [phase, ← hrs_coe, Multiset.map_coe, Multiset.sum_coe]
      have hq_phase : phase q z = (ss.map fun s : ℝ => (z - (s : ℂ)).arg).sum := by
        simp only [phase, ← hss_coe, Multiset.map_coe, Multiset.sum_coe]
      rwa [hp_phase, hq_phase]

/-- Reverse-interlacing dot-product theorem: if `v` is interlacing and `p` is reverse-interlacing
with nonnegative coefficients, then `∑ i, p i * v i` is real-rooted. -/
private lemma realRooted_sum_reverse_interlacing {n : ℕ}
    (p v : Fin n → ℝ[X])
    (hp_nn : ∀ i, Nonnegative (p i)) (hp_rr : ∀ i, RealRooted (p i))
    (hp_int : ∀ i j : Fin n, i < j → Interleaves (p j) (p i))
    (hv : Interlacing v) :
    RealRooted (∑ i : Fin n, p i * v i) := by
  by_cases hsum0 : (∑ i : Fin n, p i * v i) = 0
  · rw [hsum0]; exact realRooted_zero
  right
  intro z₀ hz₀
  by_contra him_ne
  -- WLOG Im z₀ > 0 by conjugation
  suffices hpos : ∀ z : ℂ, 0 < z.im → (toC (∑ i : Fin n, p i * v i)).eval z ≠ 0 by
    rcases lt_or_gt_of_ne him_ne with hlt | hgt
    · have hconj : (toC (∑ i : Fin n, p i * v i)).eval (starRingEnd ℂ z₀) = 0 := by
        rw [eval_toC_conj, hz₀, map_zero]
      exact hpos (starRingEnd ℂ z₀) (by simp [hlt]) hconj
    · exact hpos z₀ hgt hz₀
  intro z hz heval0
  -- Active indices where p i * v i ≠ 0
  let S : Finset (Fin n) := Finset.univ.filter fun i => p i * v i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsum0
    apply Finset.sum_eq_zero
    intro i _
    by_contra hne
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty i this
  -- Phase ψ i := phase (p i) z + phase (v i) z for i ∈ S
  let ψ : Fin n → ℝ := fun i => phase (p i) z + phase (v i) z
  have hspread : ∀ i ∈ S, ∀ j ∈ S, ψ j - ψ i ≤ z.arg := by
    intro i hi j hj
    have hi_ne : p i * v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hj_ne : p j * v j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hpi : p i ≠ 0 := left_ne_zero_of_mul hi_ne
    have hvi : v i ≠ 0 := right_ne_zero_of_mul hi_ne
    have hpj : p j ≠ 0 := left_ne_zero_of_mul hj_ne
    have hvj : v j ≠ 0 := right_ne_zero_of_mul hj_ne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hv_bd := phase_diff_bounds (hv.1 i).1 (hv.1 j).1 hvi hvj (hv.2 i j hij) hz
      have hp_bd := phase_diff_bounds (hp_nn j) (hp_nn i) hpj hpi (hp_int i j hij) hz
      simp only [ψ]
      linarith
    · simp only [ψ, sub_self]
      have := (arg_sub_ofReal_bounds hz 0).1.le; simpa using this
    · have hv_bd := phase_diff_bounds (hv.1 j).1 (hv.1 i).1 hvj hvi (hv.2 j i hji) hz
      have hp_bd := phase_diff_bounds (hp_nn i) (hp_nn j) hpi hpj (hp_int j i hji) hz
      simp only [ψ]
      linarith
  let M : ℝ := S.sup' hS_ne ψ
  let m : ℝ := S.inf' hS_ne ψ
  let μ : ℝ := (M + m) / 2
  have hM_sub_m : M - m ≤ z.arg := by
    obtain ⟨jmax, hjmax, hMj⟩ := Finset.exists_mem_eq_sup' hS_ne ψ
    obtain ⟨imin, himin, hmi⟩ := Finset.exists_mem_eq_inf' hS_ne ψ
    simp only [M, m]
    rw [hMj, hmi]
    exact hspread imin himin jmax hjmax
  have hz_arg_lt : z.arg < Real.pi := by
    simpa using (arg_sub_ofReal_bounds hz 0).2
  -- Multiply sum by exp (-μ * I) and take real part: strictly positive!
  have hterm_re_pos : ∀ i ∈ S,
      0 < (Complex.exp ((-μ : ℂ) * I) * (toC (p i * v i)).eval z).re := by
    intro i hi
    have hi_ne : p i * v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpi : p i ≠ 0 := left_ne_zero_of_mul hi_ne
    have hvi : v i ≠ 0 := right_ne_zero_of_mul hi_ne
    obtain ⟨Rp, hRp, hp_pol⟩ := eval_toC_polar (hp_nn i) (hp_rr i) hpi hz
    obtain ⟨Rv, hRv, hv_pol⟩ := eval_toC_polar (hv.1 i).1 (hv.1 i).2 hvi hz
    have hprod : Complex.exp ((-μ : ℂ) * I) * (toC (p i * v i)).eval z =
        ((Rp * Rv : ℝ) : ℂ) * Complex.exp (((ψ i - μ : ℝ) : ℂ) * I) := by
      rw [toC_mul, eval_mul, hp_pol, hv_pol]
      simp only [ψ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
      have hexp : Complex.exp ((-μ : ℂ) * I) *
          (Complex.exp ((phase (p i) z : ℂ) * I) * Complex.exp ((phase (v i) z : ℂ) * I)) =
          Complex.exp (((phase (p i) z : ℂ) + (phase (v i) z : ℂ) - (μ : ℂ)) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      calc Complex.exp ((-μ : ℂ) * I) *
              ((Rp : ℂ) * Complex.exp ((phase (p i) z : ℂ) * I) *
                ((Rv : ℂ) * Complex.exp ((phase (v i) z : ℂ) * I)))
          = (Rp : ℂ) * (Rv : ℂ) *
              (Complex.exp ((-μ : ℂ) * I) *
                (Complex.exp ((phase (p i) z : ℂ) * I) * Complex.exp ((phase (v i) z : ℂ) * I))) := by ring
        _ = (Rp : ℂ) * (Rv : ℂ) *
              Complex.exp (((phase (p i) z : ℂ) + (phase (v i) z : ℂ) - (μ : ℂ)) * I) := by rw [hexp]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have hm_le : m ≤ ψ i := Finset.inf'_le ψ hi
    have hle_M : ψ i ≤ M := Finset.le_sup' ψ hi
    have hcos_pos : 0 < Real.cos (ψ i - μ) :=
      Real.cos_pos_of_mem_Ioo ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩
    exact mul_pos (mul_pos hRp hRv) hcos_pos
  have hsum_re : (Complex.exp ((-μ : ℂ) * I) * (toC (∑ i : Fin n, p i * v i)).eval z).re =
      ∑ i ∈ S, (Complex.exp ((-μ : ℂ) * I) * (toC (p i * v i)).eval z).re := by
    have hmap_sum : (toC (∑ i : Fin n, p i * v i)).eval z =
        ∑ i ∈ S, (toC (p i * v i)).eval z := by
      rw [toC, Polynomial.map_sum, Polynomial.eval_finsetSum]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hni
      have h0 : p i * v i = 0 := by
        by_contra hne
        exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
    rw [hmap_sum, Finset.mul_sum, Complex.re_sum]
  have hpos_sum : 0 < (Complex.exp ((-μ : ℂ) * I) * (toC (∑ i : Fin n, p i * v i)).eval z).re := by
    rw [hsum_re]
    exact Finset.sum_pos hterm_re_pos hS_ne
  rw [heval0, mul_zero, Complex.zero_re] at hpos_sum
  exact lt_irrefl 0 hpos_sum

/-! ## Section 6: Sufficiency of `Criterion G`, powers, and 1 x 1 case -/

private lemma preserves_of_criterion {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (G : Matrix (Fin m) (Fin n) ℝ[X]) (hcrit : Criterion G) :
    ∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v) := by
  intro v hv
  let w := G.mulVec v
  -- First prove that for all k < l and a, b > 0, (C a * X + C b) * w k + w l is RealRooted
  have hcomb : ∀ (k l : Fin m), k < l → ∀ a b : ℝ, 0 < a → 0 < b →
      RealRooted ((C a * X + C b) * w k + w l) := by
    intro k l hkl a b ha hb
    let p : Fin n → ℝ[X] := fun i => (C a * X + C b) * G k i + G l i
    have hEq : (C a * X + C b) * w k + w l = ∑ i : Fin n, p i * v i := by
      simp only [w, Matrix.mulVec, dotProduct, p, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hEq]
    have hp_nn : ∀ i : Fin n, Nonnegative (p i) := fun i =>
      nonnegative_add (nonnegative_mul (nonnegative_linear ha.le hb.le) (hcrit.1 k i)) (hcrit.1 l i)
    have hp_rr : ∀ i : Fin n, RealRooted (p i) := fun i => by
      by_cases h0 : (i : ℕ) = 0
      · let j : Fin n := ⟨1, by omega⟩
        have hij : i < j := by simp [Fin.lt_def, j, h0]
        exact (hcrit.2 k l i j hkl hij a b ha hb).2.1
      · let j : Fin n := ⟨0, by omega⟩
        have hji : j < i := by simp [Fin.lt_def, j]; omega
        exact (hcrit.2 k l j i hkl hji a b ha hb).1
    have hp_int : ∀ i j : Fin n, i < j → Interleaves (p j) (p i) :=
      fun i j hij => hcrit.2 k l i j hkl hij a b ha hb
    exact realRooted_sum_reverse_interlacing p v hp_nn hp_rr hp_int hv
  -- Deduce RealRooted (w k) for every k : Fin m (using m ≥ 2 and realRooted_of_small_eps)
  have hw_rr : ∀ k : Fin m, RealRooted (w k) := by
    intro k
    by_cases h0 : (k : ℕ) = 0
    · let l : Fin m := ⟨1, by omega⟩
      have hkl : k < l := by simp [Fin.lt_def, l, h0]
      have hX1 : RealRooted ((X + 1) * w k) := by
        apply realRooted_of_small_eps (p := w l)
        refine ⟨1, one_pos, fun ε hε _ => ?_⟩
        have h1 := realRooted_smul (c := ε) (hcomb k l hkl (1 / ε) (1 / ε) (one_div_pos.mpr hε) (one_div_pos.mpr hε))
        have heq : C ε * ((C (1 / ε) * X + C (1 / ε)) * w k + w l) = C ε * w l + (X + 1) * w k := by
          have hinv : C ε * C (1 / ε) = (1 : ℝ[X]) := by
            rw [← map_mul, mul_one_div_cancel hε.ne', map_one]
          linear_combination (X * w k + w k) * hinv
        rwa [heq] at h1
      have hX1_ne : (X + 1 : ℝ[X]) ≠ 0 := by
        intro h
        have := congrArg (fun f => f.eval 0) h
        simp at this
      exact realRooted_of_mul_right hX1 hX1_ne
    · let k0 : Fin m := ⟨0, by omega⟩
      have hkl : k0 < k := by simp [Fin.lt_def, k0]; omega
      apply realRooted_of_small_eps (p := (X + 1) * w k0)
      refine ⟨1, one_pos, fun ε hε _ => ?_⟩
      have heq : C ε * ((X + 1) * w k0) + w k = (C ε * X + C ε) * w k0 + w k := by ring
      rw [heq]
      exact hcomb k0 k hkl ε ε hε hε
  have hw_nn : ∀ k : Fin m, Nonnegative (w k) := fun k =>
    nonnegative_sum Finset.univ _ fun i _ => nonnegative_mul (hcrit.1 k i) (hv.1 i).1
  exact ⟨fun k => ⟨hw_nn k, hw_rr k⟩, fun k l hkl => ⟨hw_rr k, hw_rr l, hcomb k l hkl⟩⟩

private lemma part1 (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ[X]) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v)) ↔ Criterion G :=
  ⟨criterion_of_preserves G, preserves_of_criterion hm hn G⟩

private lemma part2 (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ[X]) (hn : 2 ≤ n) :
    (∀ (j : ℕ) (v : Fin n → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
      Criterion G := by
  constructor
  · intro h
    apply (part1 n n G hn hn).mp
    intro v hv
    simpa using h 1 v hv
  · intro hcrit j
    have h1 := (part1 n n G hn hn).mpr hcrit
    induction j with
    | zero =>
      intro v hv; simpa using hv
    | succ j ih =>
      intro v hv
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact h1 _ (ih v hv)

private lemma part3 (G : Matrix (Fin 1) (Fin 1) ℝ[X]) :
    (∀ (j : ℕ) (v : Fin 1 → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
      Nonnegative (G 0 0) ∧ RealRooted (G 0 0) := by
  constructor
  · intro h
    have hv : Interlacing (fun _ : Fin 1 => (1 : ℝ[X])) := by
      refine ⟨fun _ => ⟨nonnegative_one, realRooted_one⟩, fun i j hij => ?_⟩
      omega
    have h1 := (h 1 _ hv).1 0
    have heq : ((G ^ 1).mulVec fun _ : Fin 1 => (1 : ℝ[X])) 0 = G 0 0 := by
      simp [Matrix.mulVec, dotProduct]
    rwa [heq] at h1
  · rintro ⟨hnn, hrr⟩ j v hv
    have hpow : ∀ k : ℕ, (G ^ k) 0 0 = (G 0 0) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, ih, pow_succ]
    refine ⟨fun i => ?_, fun a b hab => by omega⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have heq : ((G ^ j).mulVec v) 0 = (G 0 0) ^ j * v 0 := by
      simp [Matrix.mulVec, dotProduct, hpow j]
    rw [heq]
    exact ⟨nonnegative_mul (nonnegative_pow hnn j) (hv.1 0).1,
      realRooted_mul (realRooted_pow hrr j) (hv.1 0).2⟩

end OMA.P_mo_68365

open Polynomial in
theorem branden_theorem_8_5_and_cor_8_6 :
    (∀ (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ[X]), 2 ≤ m → 2 ≤ n →
      ((∀ v : Fin n → ℝ[X], OMA.S_mo_68365.Interlacing v →
        OMA.S_mo_68365.Interlacing (G.mulVec v)) ↔ OMA.S_mo_68365.Criterion G)) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ[X]), 2 ≤ n →
      ((∀ (j : ℕ) (v : Fin n → ℝ[X]), OMA.S_mo_68365.Interlacing v →
        OMA.S_mo_68365.Interlacing ((G ^ j).mulVec v)) ↔ OMA.S_mo_68365.Criterion G)) ∧
    (∀ G : Matrix (Fin 1) (Fin 1) ℝ[X],
      ((∀ (j : ℕ) (v : Fin 1 → ℝ[X]), OMA.S_mo_68365.Interlacing v →
        OMA.S_mo_68365.Interlacing ((G ^ j).mulVec v)) ↔
          OMA.S_mo_68365.Nonnegative (G 0 0) ∧ OMA.S_mo_68365.RealRooted (G 0 0))) :=
  ⟨OMA.P_mo_68365.part1, OMA.P_mo_68365.part2, OMA.P_mo_68365.part3⟩
