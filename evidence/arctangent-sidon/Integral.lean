import Localize
import Block

/- Passage from labels to the original count. Parts of the finite
   prefix argument are adapted from Tomás Correia's TangentBlocks.lean,
   TangentCount.lean, IntegralCount.lean and IntegralAsymptotic.lean.
   See Amplitude.lean for the MIT notice. -/

namespace AMMSidon
open ArctanPole Real Finset MollRigidity Filter Asymptotics

lemma count_labels {K C : ℝ} (hK : 1 ≤ K) :
    ∃ J₀ : ℕ, 4 ≤ J₀ ∧ ∀ (S : Finset ℕ) (j : ℕ → ℕ) (L : ℕ), 0 < L →
      (∀ n ∈ S, J₀ ≤ j n ∧ j n ≤ L ∧
        Observed K (exp ((j n:ℝ)*(π/2)-C))⁻¹ ((n:ℝ)+1/2)) →
      S.card^2 ≤ 84^2 * L := by
  classical
  let D := exp (-C)
  let q := exp (π/2)
  have hD : 0 < D := exp_pos _
  have hq : 2 ≤ q := by dsimp only [q]; linarith [Real.two_le_pi,add_one_le_exp (π/2)]
  obtain ⟨J₀,hJ₀,huniq,H⟩ := local_sidon hK hD hq
  refine ⟨J₀,hJ₀,?_⟩
  intro S j L hL h
  have obs (n : ℕ) (hn : n ∈ S) : Observed K (D*q^(j n))⁻¹ ((n:ℝ)+1/2) := by
    have heq : D*q^(j n) = exp ((j n:ℝ)*(π/2)-C) := by
      dsimp only [D,q]
      rw [sub_eq_add_neg, exp_add, Real.exp_nat_mul, mul_comm]
    rw [heq]
    exact (h _ hn).2.2
  have hinj : Set.InjOn j (↑S) := by
    intro x hx y hy hxy
    have ho := obs y hy
    rw [← hxy] at ho
    have hp : 0 < D*q^(j x) := mul_pos hD (pow_pos (by linarith : 0 < q) _)
    have hd := observed_unique hp (huniq _ (h x hx).1) (obs x hx) ho
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
    have h₁' : (-1:ℤ) < (x:ℤ)-y := by exact_mod_cast h₁
    have h₂' : (x:ℤ)-y < 1 := by exact_mod_cast h₂
    omega
  let T := S.image j
  have ht (i : ℕ) (hi : i ∈ T) : J₀ ≤ i ∧ i ≤ L ∧ Fits K (D*q^i)⁻¹ := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨e,he,hv⟩ := obs n hn
    refine ⟨(h _ hn).1,(h _ hn).2.1,2*(n:ℤ)+1,e,he,?_⟩
    rw [←hv]
    push_cast
    ring
  have hb := H T (fun i hi => ⟨(ht _ hi).1,(ht _ hi).2.2⟩)
  have hc := aggregate_blocks hL (fun i hi => ⟨hJ₀.trans (ht i hi).1,(ht i hi).2.1⟩) hb
  simpa only [T,card_image_of_injOn hinj] using hc

/-- A square-root logarithm bound on all sufficiently late large tangent values. -/
theorem large_tangent_count :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ S : Finset ℕ,
      (∀ n ∈ S, n₀ ≤ n ∧ n ≤ N ∧ (n:ℝ)^10 ≤ |tan (angle n)|) →
      (S.card:ℝ)^2 ≤ 84^2*(5*log N) := by
  classical
  obtain ⟨K,C,hK,hfit⟩ := phase_pole_fits
  obtain ⟨J₀,hJ₀,H⟩ := count_labels (C:=C) hK
  let M := (J₀:ℝ)*(π/2)+|C|+4
  obtain ⟨b,hb⟩ := exists_nat_gt (exp M)
  let n₀ := max 100000 b
  use n₀
  intro N hN S hs
  have hn₀ {n : ℕ} (hn : n₀ ≤ n) : 100000 ≤ n := (le_max_left _ _).trans hn
  have hlog {n : ℕ} (hn : n₀ ≤ n) : M ≤ log n := by
    have hb' : b ≤ n := (le_max_right _ _).trans hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hn₀ hn; omega)
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    exact hb.le.trans (by exact_mod_cast hb')
  have hm : 1 ≤ M := by unfold M; linarith [show 0 ≤ (J₀:ℝ)*(π/2) by positivity,abs_nonneg C]
  have hKN := hlog hN
  have hNlog : 1 ≤ log N := hm.trans hKN
  let L := ⌊3*log N⌋₊+1
  have hg (n : ℕ) (hn : n∈S) := pole_of_large_tangent
    (n:=n) (by have := hn₀ (hs n hn).1; omega) (hs n hn).2.2
  let j (n : ℕ) := if hn : n ∈ S then (hg n hn).choose else 0
  have hsmall (n : ℕ) (hn : n∈S) : |phase n - (j n:ℝ)*(π/2)| ≤ 1/(n:ℝ)^10 := by
    simpa only [j,dif_pos hn] using (hg n hn).choose_spec
  have ha : 1 ≤ π/2 := by linarith [Real.two_le_pi]
  have hc : S.card^2 ≤ 84^2 * L := by
    apply H S j L (Nat.succ_pos _)
    intro n hn
    obtain ⟨hlo,hhi,_⟩ := hs n hn
    obtain ⟨ho,hp⟩ := hfit n _ (hn₀ hlo) (hsmall n hn)
    obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
    have hln := hlog hlo
    have hn' : 1 ≤ n := by have := hn₀ hlo; omega
    have hln' : log (n:ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hhi)
    refine ⟨?_,?_,ho⟩
    · have hj : (J₀:ℝ) ≤ (j n:ℝ) := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < π/2)
        dsimp only [M] at hln
        linarith [neg_abs_le C]
      exact_mod_cast hj
    · apply Nat.le_succ_of_le
      apply Nat.le_floor
      have ht : (j n:ℝ) ≤ (j n:ℝ)*(π/2) := le_mul_of_one_le_right (by positivity) ha
      dsimp only [M] at hKN
      linarith [le_abs_self C,show 0 ≤ (J₀:ℝ)*(π/2) by positivity]
  have hc' : (S.card:ℝ)^2 ≤ 84^2*(L:ℝ) := by exact_mod_cast hc
  have hL : (L:ℝ) ≤ 5*log N := by
    dsimp only [L]; push_cast
    linarith [Nat.floor_le (show 0 ≤ 3*log N by linarith)]
  exact hc'.trans (mul_le_mul_of_nonneg_left hL (by positivity))

/-- Count for the original Gaussian divisibility predicate. -/
theorem integral_index_count : ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ S : Finset ℕ,
    (∀ n ∈ S, n₀ ≤ n ∧ n ≤ N ∧ (gaussProd n).re ∣ (gaussProd n).im) →
    (S.card:ℝ)^2 ≤ 84^2*(5*log N) := by
  obtain ⟨a,ha⟩ := large_tangent_count
  obtain ⟨b,hb⟩ := integral_slope_height 10
  use max a b
  intro N hN S hS
  apply ha N ((le_max_left _ _).trans hN)
  intro n hn
  obtain ⟨hn₀,hn',hd⟩ := hS n hn
  exact ⟨(le_max_left _ _).trans hn₀,hn',hb n ((le_max_right _ _).trans hn₀) hd⟩

/-- Number of integral values in the conjectured empty interval, including its finite prefix. -/
def integralCount (N : ℕ) : ℕ :=
  ((Icc 5 N).filter fun n => (gaussProd n).re ∣ (gaussProd n).im).card

theorem integral_count_isBigO :
    (fun N : ℕ => (integralCount N : ℝ)) =O[atTop]
      (fun N : ℕ => √(log (N:ℝ))) := by
  obtain ⟨a,ha⟩ := integral_index_count
  obtain ⟨b,hb⟩ := exists_nat_gt (exp 1)
  refine isBigO_iff.mpr ⟨(a:ℝ)+200, eventually_atTop.mpr ⟨max a b, ?_⟩⟩
  intro N hN
  have hnb : (b:ℝ) ≤ N := by exact_mod_cast (le_max_right a b).trans hN
  have hl : 1 ≤ log (N:ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos 1) (hb.le.trans hnb)
  have hl0 : 0 ≤ log (N:ℝ) := by linarith
  let u := √(log (N:ℝ))
  have hu : 1 ≤ u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hu0 : 0 ≤ u := by linarith
  have hpow : u^2 = log (N:ℝ) := Real.sq_sqrt hl0
  let I := (Icc 5 N).filter fun n => (gaussProd n).re ∣ (gaussProd n).im
  let T := I.filter fun n => a ≤ n
  have hsub : I ⊆ range a ∪ T := by
    intro n hn
    by_cases h : a ≤ n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_of_not_ge h))
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  rw [card_range] at hcard
  have htail := ha N ((le_max_left a b).trans hN) T (by
    intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    exact ⟨ha,(mem_Icc.mp hn).2,hd⟩)
  have hroot : (T.card:ℝ) ≤ 200*u := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,hpow]
    linarith only [htail,hl0]
  change ‖(I.card:ℝ)‖ ≤ ((a:ℝ)+200)*‖u‖
  rw [Real.norm_of_nonneg (show 0 ≤ (I.card:ℝ) by positivity),Real.norm_of_nonneg hu0]
  have hc : (I.card:ℝ) ≤ (a:ℝ)+T.card := by exact_mod_cast hcard
  nlinarith only [hc,hroot,mul_nonneg (show (0:ℝ) ≤ a by positivity) (sub_nonneg.mpr hu)]

#print axioms integral_count_isBigO

end AMMSidon
