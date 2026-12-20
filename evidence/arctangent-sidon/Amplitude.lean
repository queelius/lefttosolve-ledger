/-
Arithmetic input from Tomás Correia (Toolbloxindex), adapted for Lean 4.33.1.
https://github.com/Toolbloxindex/solved-problems/tree/9900b069615904b4fc96dbb947c78d1e1b037bbe/results/sparsity-of-integral-arctangent-sums

The arithmetic lemmas and Gaussian argument are extracted below.
The pole localization is used with exponent 10.

MIT License

Copyright (c) 2026 Tomás Correia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib

namespace MollRigidity
open Finset

/-- The product used in the formal statement of the Amdeberhan–Medina–Moll conjecture. -/
def gaussProd (n : ℕ) : Zsqrtd (-1) := ∏ k ∈ Icc 1 n, (⟨1, (k : ℤ)⟩ : Zsqrtd (-1))

end MollRigidity
namespace ArctanPole
open Real
noncomputable def phase (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, arctan ((j+1:ℕ) : ℝ)⁻¹

end ArctanPole

namespace ArctanPole
open Real Set

/-- The tangent argument in the definition of the Amdeberhan--Medina--Moll sequence. -/
noncomputable def angle (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, arctan ((j+1:ℕ):ℝ)

private theorem reflect_angle (n : ℕ) : angle n + phase n = (n:ℝ)*(π/2) := by
  induction n with
  | zero => simp [angle,phase]
  | succ n ih =>
    unfold angle phase at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, arctan_inv_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ))]
    push_cast at ih ⊢
    linarith

private theorem arctan_small (x : ℝ) : |arctan x| ≤ |x| := by
  suffices H : ∀ y : ℝ, 0 ≤ y → arctan y ≤ y by
    rcases le_total 0 x with hp|hn
    · simpa only [abs_of_nonneg (arctan_nonneg.mpr hp), abs_of_nonneg hp] using H x hp
    · rw [abs_of_nonpos hn, abs_of_nonpos (arctan_le_zero.mpr hn), ←arctan_neg]
      exact H (-x) (neg_nonneg.mpr hn)
  intro y hy
  rcases hy.eq_or_lt with rfl|hy
  · simp
  obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope arctan (fun r => 1/(1+r^2)) hy
    continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)
  rw [arctan_zero, sub_zero, sub_zero] at he
  have h := (eq_div_iff hy.ne').mp he
  have hq : 1/(1+c^2) ≤ (1:ℝ) := by
    rw [div_le_one (by positivity : 0 < 1+c^2)]; nlinarith [sq_nonneg c]
  linarith [mul_le_mul_of_nonneg_right hq hy.le]

/-- Every index with a large tangent is close to a half-period pole of the reciprocal sum. -/
theorem pole_of_large_tangent {n : ℕ} (hn : 10 ≤ n) (hx : (n:ℝ)^10 ≤ |tan (angle n)|) :
    ∃ j : ℕ, |phase n - (j:ℝ)*(π/2)| ≤ 1/(n:ℝ)^10 := by
  let θ := angle n
  let d := arctan (tan θ)⁻¹
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn6 : 1 ≤ (n:ℝ)^10 := one_le_pow₀ hn1
  have htan : tan θ ≠ 0 := by
    intro h
    change (n:ℝ)^10 ≤ |tan θ| at hx
    rw [h, abs_zero] at hx
    linarith
  have hcos : cos θ ≠ 0 := by intro h; apply htan; simp [tan_eq_sin_div_cos,h]
  have hsin : sin θ ≠ 0 := by intro h; apply htan; simp [tan_eq_sin_div_cos,h]
  have h₁ : cos θ = sin θ*(tan θ)⁻¹ := by rw [tan_eq_sin_div_cos]; field_simp
  have h₂ : sin d = (tan θ)⁻¹*cos d := by
    have h := Real.tan_arctan (tan θ)⁻¹
    change tan d = _ at h
    rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos _).ne'] at h
    exact h
  have hzero : cos (θ+d) = 0 := by rw [cos_add,h₁,h₂]; ring
  obtain ⟨k,hk⟩ := cos_eq_zero_iff.mp hzero
  let j : ℤ := n-2*k-1
  have hj : phase n - (j:ℝ)*(π/2) = d := by
    dsimp [j]; push_cast
    dsimp [θ] at hk
    linarith [reflect_angle n]
  have hsmall : |d| ≤ 1/(n:ℝ)^10 := by
    apply (arctan_small _).trans
    rw [abs_inv, ←one_div]
    exact one_div_le_one_div_of_le (by positivity) hx
  have hj0 : 0 ≤ j := by
    by_contra! h
    have hneg : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hpn : 0 ≤ phase n := by
      unfold phase
      exact Finset.sum_nonneg fun _ _ => arctan_nonneg.mpr (by positivity)
    have hdx := (abs_le.mp hsmall).2
    have h₃ := mul_le_mul_of_nonneg_right hneg (show 0 ≤ π/2 by positivity)
    have h₂n : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂n 10
    norm_num at h₅
    have h₄ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (n:ℝ)^10 by linarith)
    linarith [Real.two_le_pi]
  use j.toNat
  rw [show (j.toNat:ℝ) = (j:ℝ) by exact_mod_cast Int.toNat_of_nonneg hj0,hj]
  exact hsmall


end ArctanPole

-- GaussianContent

namespace ArctanPole
open Finset

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

omit [UniqueFactorizationMonoid R] in
private theorem remove_max {ι : Type*} [DecidableEq ι] {I : Finset ι} (hi : I.Nonempty)
    {p : R} (hp : Prime p) (a : ι → R) {F : R}
    (hF : ∀ j ∈ I, (∏ k ∈ I.erase j, (a k-a j)) ∣ F) :
    ∃ j ∈ I, emultiplicity p (∏ k ∈ I, a k) ≤ emultiplicity p F + emultiplicity p (a j) := by
  obtain ⟨j, hj, hmax⟩ := I.exists_max_image (fun k => emultiplicity p (a k)) hi
  refine ⟨j, hj, ?_⟩
  have hkj (k : ι) (hk : k ∈ I.erase j) :
      emultiplicity p (a k) ≤ emultiplicity p (a k-a j) := by
    have hle := hmax k (mem_of_mem_erase hk)
    have hh := min_le_emultiplicity_add (p := p) (a := a k) (b := -a j)
    simpa only [emultiplicity_neg, min_eq_left hle, sub_eq_add_neg] using hh
  have hu : emultiplicity p (∏ k ∈ I.erase j, a k) ≤ emultiplicity p F := by
    apply le_trans _ (emultiplicity_le_emultiplicity_of_dvd_right (hF j hj))
    rw [Finset.emultiplicity_prod hp, Finset.emultiplicity_prod hp]
    exact sum_le_sum hkj
  rw [← mul_prod_erase I a hj, emultiplicity_mul hp, add_comm]
  exact add_le_add hu (le_refl _)

/-- Bound a common divisor of two products using the differences within each list and
the sums between lists. The estimate includes primes dividing several of the factors. -/
theorem two_products_dvd {ι : Type*} [DecidableEq ι] {I : Finset ι} (hi : I.Nonempty)
    {a b : ι → R} {g F L : R} (hg : g ≠ 0)
    (ha : g ∣ ∏ k ∈ I, a k) (hb : g ∣ ∏ k ∈ I, b k)
    (hFa : ∀ j ∈ I, (∏ k ∈ I.erase j, (a k-a j)) ∣ F)
    (hFb : ∀ j ∈ I, (∏ k ∈ I.erase j, (b k-b j)) ∣ F)
    (hL : ∀ j ∈ I, ∀ k ∈ I, a j+b k ∣ L) : g ∣ F*L := by
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hg).mpr
  intro p hp
  obtain ⟨j,hj,H⟩ := remove_max hi hp a hFa
  obtain ⟨k,hk,H'⟩ := remove_max hi hp b hFb
  have hmin := (min_le_emultiplicity_add (p := p) (a := a j) (b := b k)).trans
    (emultiplicity_le_emultiplicity_of_dvd_right (hL j hj k hk))
  rw [emultiplicity_mul hp]
  rcases le_total (emultiplicity p (a j)) (emultiplicity p (b k)) with h|h
  · rw [min_eq_left h] at hmin
    exact ((emultiplicity_le_emultiplicity_of_dvd_right ha).trans H).trans (add_le_add (le_refl _) hmin)
  · rw [min_eq_right h] at hmin
    exact ((emultiplicity_le_emultiplicity_of_dvd_right hb).trans H').trans (add_le_add (le_refl _) hmin)


end ArctanPole

namespace ArctanPole
open Finset

/-- The product of the differences from one integer in an interval, with that
integer omitted, divides the factorial of the interval's diameter. -/
theorem factorial_diffs {R : Type*} [CommRing R] (n j : ℕ) (hj : j ∈ range n) :
    (∏ k ∈ (range n).erase j, ((k:R)-(j:R))) ∣ ((n-1).factorial:R) := by
  have hjn := mem_range.mp hj
  have he : (range n).erase j = range j ∪ Ico (j+1) n := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range j) (Ico (j+1) n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨ha,_⟩ := mem_Ico.mp hk'
    have := mem_range.mp hk
    omega
  have hleft : (∏ k ∈ range j, ((k:R)-j)) = (-1:R)^j * j.factorial := by
    calc
      _ = ∏ k ∈ range j, (-1:R)*((j:R)-k) := by
        apply prod_congr rfl
        intro k _
        ring
      _ = _ := by rw [prod_mul_distrib,prod_const, card_range,prod_range_natCast_sub,
                        ←Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hright : (∏ k ∈ Ico (j+1) n, ((k:R)-j)) = ((n-1-j).factorial:R) := by
    rw [prod_Ico_eq_prod_range]
    have hn : n-(j+1)=n-1-j := by omega
    rw [hn,Nat.factorial_eq_prod_range_add_one,prod_natCast]
    apply prod_congr rfl
    intro k _
    push_cast
    ring
  rw [he,prod_union hd,hleft,hright]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n:=n-1) (k:=j) (by omega)
  refine ⟨(-1:R)^j * ((n-1).choose j:R), ?_⟩
  have hu : (-1:R)^j * (-1:R)^j = 1 := by rw [←mul_pow]; simp
  calc
    _ = (((n-1).choose j:R)*j.factorial)*(n-1-j).factorial := by
      simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z:R)) hchoose.symm
    _ = _ := by linear_combination -(((n-1).choose j:R)*j.factorial*(n-1-j).factorial)*hu


end ArctanPole

namespace ArctanPole
open Finset MollRigidity

private def gaussianI : GaussianInt := ⟨0, 1⟩

private theorem shifted_products (n : ℕ) :
    (∏ k ∈ range n, ((k:GaussianInt) + 1 - gaussianI)) =
      (-gaussianI)^n * gaussProd n ∧
    (∏ k ∈ range n, ((k:GaussianInt) + 1 + gaussianI)) =
      gaussianI^n * star (gaussProd n) := by
  induction n with
  | zero => simp [gaussProd]
  | succ n ih =>
    have hprod : gaussProd (n+1) = gaussProd n * ⟨1, ((n+1:ℕ):ℤ)⟩ :=
      prod_Icc_succ_top (by omega) _
    have h₁ : (n:GaussianInt)+1-gaussianI =
        (-gaussianI)*(⟨1,((n+1:ℕ):ℤ)⟩ : GaussianInt) := by
      ext <;> simp [gaussianI, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have h₂ : (n:GaussianInt)+1+gaussianI =
        gaussianI * star (⟨1,((n+1:ℕ):ℤ)⟩ : GaussianInt) := by
      ext <;> simp [gaussianI, Zsqrtd.re_mul, Zsqrtd.im_mul]
    simp only [prod_range_succ, ih.1, ih.2, h₁, h₂, hprod, star_mul, pow_succ]
    constructor <;> ac_rfl

private theorem gaussProd_ne_zero (n : ℕ) : gaussProd n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k _ hz
  have h := congrArg Zsqrtd.re hz
  exact (one_ne_zero : (1:ℤ) ≠ 0) h

/-- The positive coordinate gcd of the original product divides the interval factorial
times the least common multiple of all positive integers through twice the index. -/
theorem gaussian_content (n : ℕ) (hn : 0 < n) :
    Int.gcd (gaussProd n).re (gaussProd n).im ∣
      (n-1).factorial * ((Icc 1 (2*n)).lcm id) := by
  let g := Int.gcd (gaussProd n).re (gaussProd n).im
  have hgr : (g:ℤ) ∣ (gaussProd n).re := Int.gcd_dvd_left ..
  have hgi : (g:ℤ) ∣ (gaussProd n).im := Int.gcd_dvd_right ..
  have hd : (g:GaussianInt) ∣ gaussProd n := by
    simpa only [Int.cast_natCast] using (Zsqrtd.intCast_dvd (g:ℤ) _).mpr ⟨hgr,hgi⟩
  have hd' : (g:GaussianInt) ∣ star (gaussProd n) := by
    simpa only [Int.cast_natCast] using (Zsqrtd.intCast_dvd (g:ℤ) (star (gaussProd n))).mpr
      ⟨hgr, by simpa only [Zsqrtd.im_star, dvd_neg] using hgi⟩
  have hg : (g:GaussianInt) ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hd
    exact gaussProd_ne_zero n hd
  let a (k : ℕ) := (k:GaussianInt)+1-gaussianI
  let b (k : ℕ) := (k:GaussianInt)+1+gaussianI
  have ha : (g:GaussianInt) ∣ ∏ k ∈ range n, a k := by
    rw [show (∏ k ∈ range n, a k) = _ from (shifted_products n).1]
    exact dvd_mul_of_dvd_right hd _
  have hb : (g:GaussianInt) ∣ ∏ k ∈ range n, b k := by
    rw [show (∏ k ∈ range n, b k) = _ from (shifted_products n).2]
    exact dvd_mul_of_dvd_right hd' _
  let L := (Icc 1 (2*n)).lcm id
  have hG : (g:GaussianInt) ∣ ((n-1).factorial:GaussianInt) * (L:GaussianInt) := by
    apply two_products_dvd (nonempty_range_iff.mpr hn.ne') hg ha hb
    · intro j hj
      simpa only [a, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub] using factorial_diffs (R := GaussianInt) n j hj
    · intro j hj
      simpa only [b, add_sub_add_right_eq_sub] using factorial_diffs (R := GaussianInt) n j hj
    · intro j hj k hk
      have hj' := mem_range.mp hj
      have hk' := mem_range.mp hk
      have he : a j + b k = ((j+k+2:ℕ):GaussianInt) := by
        dsimp [a,b]; push_cast; ring
      rw [he]
      have hNat : j+k+2 ∣ L := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨z,hz⟩ := hNat
      exact ⟨z, by rw [hz, Nat.cast_mul]⟩
  apply Int.natCast_dvd_natCast.mp
  apply (Zsqrtd.intCast_dvd_intCast (d := -1) _ _).mp
  simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using hG

end ArctanPole

-- InertBlock

namespace ArctanPole
open Finset

/-- Product of the norms of the first Gaussian factors. -/
def normBlock : ℕ → ℕ
  | 0 => 1
  | k+1 => normBlock k * (1+(k+1)^2)

theorem normBlock_eq (n : ℕ) :
    normBlock n = ∏ k ∈ range n, (1+(k+1)^2) := by
  induction n with
  | zero => simp [normBlock]
  | succ n ih => simp [normBlock, prod_range_succ, ih]

private theorem factor_dvd_normBlock {b k : ℕ} (hk : 1 ≤ k) (hb : k ≤ b) :
    1+k^2 ∣ normBlock b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [normBlock_eq]
  exact dvd_prod_of_mem (fun i => 1+(i+1)^2) (mem_range.mpr (by omega : j < b))

/-- A divisor of 1024! supported on its primes congruent to 3 modulo 4.
The exponent of each listed prime is its exponent in 1024!. -/
def blockDivisor : ℕ :=
  3^508 * 7^168 * 11^101 * 19^55 * 23^45 * 31^34 * 43^23 * 47^21 * 59^17 * 67^15 *
  71^14 * 79^12 * 83^12 * 103^9 * 107^9 * 127^8 * 131^7 * 139^7 * 151^6 * 163^6 *
  167^6 * 179^5 * 191^5 * 199^5 * 211^4 * 223^4 * 227^4 * 239^4 * 251^4 * 263^3 *
  271^3 * 283^3 * 307^3 * 311^3 * 331^3 * 347^2 * 359^2 * 367^2 * 379^2 * 383^2 *
  419^2 * 431^2 * 439^2 * 443^2 * 463^2 * 467^2 * 479^2 * 487^2 * 491^2 * 499^2 *
  503^2 * 523 * 547 * 563 * 571 * 587 * 599 * 607 * 619 * 631 *
  643 * 647 * 659 * 683 * 691 * 719 * 727 * 739 * 743 * 751 *
  787 * 811 * 823 * 827 * 839 * 859 * 863 * 883 * 887 * 907 *
  911 * 919 * 947 * 967 * 971 * 983 * 991 * 1019

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem block_check :
    2^4361 ≤ blockDivisor ∧ blockDivisor ∣ Nat.factorial 1024 ∧
      blockDivisor.Coprime (normBlock 1024) := by decide +kernel

private theorem prime_le_of_dvd_fac {p : ℕ} (hp : p.Prime) :
    ∀ n, p ∣ Nat.factorial n → p ≤ n := by
  intro n
  induction n with
  | zero => simp [Nat.factorial_zero, hp.not_dvd_one]
  | succ n ih =>
    intro h
    rw [Nat.factorial_succ, hp.dvd_mul] at h
    rcases h with h|h
    · exact Nat.le_of_dvd (by omega) h
    · exact (ih h).trans (Nat.le_succ _)

theorem blockDivisor_coprime_factor (k : ℕ) : blockDivisor.Coprime (1+k^2) := by
  by_contra h
  obtain ⟨p,hp,hd,hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hb := prime_le_of_dvd_fac hp _ (hd.trans block_check.2.1)
  let r := k%p
  have hr : r < p := Nat.mod_lt k hp.pos
  have hm : p ∣ 1+r^2 := by
    have H : r ≡ k [MOD p] := Nat.mod_modEq k p
    exact Nat.modEq_zero_iff_dvd.mp (((H.pow 2).add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr hk))
  have hr' : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this,hp.not_dvd_one] at hm
  have hz := hm.trans (factor_dvd_normBlock hr' (by omega : r ≤ 1024))
  exact (hp.coprime_iff_not_dvd.mp (block_check.2.2.coprime_dvd_left hd)) hz

theorem blockDivisor_coprime (n : ℕ) : blockDivisor.Coprime (normBlock n) := by
  rw [normBlock_eq]
  exact Nat.coprime_prod_right_iff.mpr (fun k _ => blockDivisor_coprime_factor (k+1))

/-- The fixed certified divisor occurs once in every full factorial block. -/
theorem blockDivisor_pow_dvd (n : ℕ) : blockDivisor ^ (n/1024) ∣ n.factorial := by
  have h (q : ℕ) : blockDivisor^q ∣ (1024*q).factorial := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_dvd_mul ih block_check.2.1).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  exact (h _).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le n 1024))

/-- Simultaneous divisibility by both the common divisor and the inert factorial part. -/
theorem blockDivisor_joint {n g L : ℕ} (hg : g ∣ normBlock n) (hf : g ∣ n.factorial*L) :
    g * blockDivisor^(n/1024) ∣ n.factorial*L :=
  ((blockDivisor_coprime n).symm.coprime_dvd_left hg).pow_right _ |>.mul_dvd_of_dvd_of_dvd hf
    ((blockDivisor_pow_dvd n).trans (Nat.dvd_mul_right ..))

theorem blockDivisor_lower : 2^4361 ≤ blockDivisor := block_check.1


end ArctanPole

-- SlopeGrowth

namespace ArctanPole
open Real Filter

/-- The fixed factorial block has enough exponential growth to absorb Chebyshev's
LCM estimate and every fixed power of the index. -/
theorem block_growth (r : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : ℕ, 0 < L →
      log (L:ℝ) ≤ log 4 * (2*n) + 2 * sqrt (2*n) * log (2*n) →
      (L:ℝ) * (n:ℝ)^r < (2:ℝ)^(4361*(n/1024)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let e := log 2 / 256
  have he : 0 < e := by dsimp [e]; positivity
  have hlog := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).bound he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 hlog
  obtain ⟨b,hb⟩ := exists_nat_gt (max T (max ((r:ℝ)^2) 100000))
  use b
  intro n hn L hL hLc
  have hnR : (b:ℝ) ≤ n := by exact_mod_cast hn
  have hTn : T ≤ n := (le_max_left _ _).trans (hb.le.trans hnR)
  have hbase := (le_max_right T (max ((r:ℝ)^2) 100000)).trans (hb.le.trans hnR)
  have hrn : (r:ℝ)^2 ≤ n := (le_max_left _ _).trans hbase
  have hnlarge : (100000:ℝ) ≤ n := (le_max_right _ _).trans hbase
  have hn0 : 0 < (n:ℝ) := by linarith
  have hsmall (x : ℝ) (hx : T ≤ x) (hx' : 1 ≤ x) : log x ≤ e*sqrt x := by
    have h := hT x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx'), ←Real.sqrt_eq_rpow,
                abs_of_nonneg (sqrt_nonneg _)] using h
  have h1 := hsmall n hTn (by linarith)
  have h2n := hsmall (2*n) (by linarith) (by linarith)
  have hrr : (r:ℝ) ≤ sqrt n := (Real.le_sqrt (by positivity) (by positivity)).mpr hrn
  have herr : 2 * sqrt (2*n) * log (2*n) ≤ 4*e*n := by
    have H := mul_le_mul_of_nonneg_left h2n (sqrt_nonneg (2*n))
    nlinarith only [H,Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity),
      congrArg (fun t => e*t) (Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity))]
  have hpoly : (r:ℝ)*log n ≤ e*n := by
    calc
      _ ≤ sqrt n * (e*sqrt n) := mul_le_mul hrr h1 (log_nonneg (by linarith)) (sqrt_nonneg _)
      _ = _ := by rw [←mul_left_comm,Real.mul_self_sqrt hn0.le]
  have hdiv : (n:ℝ)-1024 ≤ 1024*((n/1024:ℕ):ℝ) := by
    have : n ≤ 1024*(n/1024)+1024 := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
  have hd := mul_le_mul_of_nonneg_right hdiv h2.le
  have hmargin : 4361*log 2 < (n:ℝ)*log 2/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hnlarge h2.le, h2]
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast hL
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hL0.ne' (pow_ne_zero _ hn0.ne'), Real.log_pow, Real.log_pow]
  push_cast
  dsimp only [e] at herr hpoly
  rw [h4] at hLc
  have hnc := mul_nonneg hn0.le h2.le
  ring_nf at hLc herr hpoly hd hmargin hnc ⊢
  linarith only [hLc,herr,hpoly,hd,hmargin,hnc]


end ArctanPole

-- SlopeFactorial

namespace ArctanPole
open Real Chebyshev

/-- A joint bound on Gaussian content and a large fixed divisor of each factorial
block gives more than any fixed polynomial saving in the normalized product. -/
theorem factorial_saving (r : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g D : ℕ, 2^4361 ≤ D →
      g*D^(n/1024) ∣ n.factorial*Nat.lcmUpto (2*n) →
      g*n^r < n.factorial := by
  obtain ⟨b,hb⟩ := block_growth r
  use max 1 b
  intro n hn g D hD hd
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn' : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hc := psi_le hn'
  rw [psi_eq_log_lcmUpto] at hc
  push_cast at hc
  have hl := hb n ((le_max_right _ _).trans hn) (Nat.lcmUpto (2*n)) (Nat.lcmUpto_pos _) hc
  have hN : Nat.lcmUpto (2*n) * n^r < 2^(4361*(n/1024)) := by exact_mod_cast hl
  rw [pow_mul] at hN
  have hdN := hN.trans_le (Nat.pow_le_pow_left hD _)
  have hsize := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos n) (Nat.lcmUpto_pos _)) hd
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [Nat.factorial_pos]
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.lcmUpto (2*n))
  calc
    (g*n^r)*Nat.lcmUpto (2*n) = g*(Nat.lcmUpto (2*n)*n^r) := by ac_rfl
    _ < g*D^(n/1024) := Nat.mul_lt_mul_of_pos_left hdN hg
    _ ≤ _ := hsize


end ArctanPole

-- GaussianAngle

namespace ArctanPole
open MollRigidity Finset Real

private theorem gauss_step (n : ℕ) :
    gaussProd (n+1) = gaussProd n * ⟨1, ((n+1:ℕ):ℤ)⟩ :=
  prod_Icc_succ_top (by omega) _

/-- The squared modulus of the product is the product of the squared moduli. -/
theorem normBlock_coordinates (n : ℕ) :
    (normBlock n : ℤ) = (gaussProd n).re^2 + (gaussProd n).im^2 := by
  induction n with
  | zero => simp [normBlock, gaussProd]
  | succ n ih =>
    simp [normBlock,gauss_step,Zsqrtd.re_mul,Zsqrtd.im_mul, ih]
    ring

theorem factorial_sq_le_normBlock (n : ℕ) : n.factorial^2 ≤ normBlock n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [normBlock, Nat.factorial_succ, mul_pow, Nat.mul_comm]
    exact Nat.mul_le_mul ih (by omega)

/-- At any integer slope, the real coordinate is nonzero and the norm gives the height
identity with the literal coordinate gcd. -/
theorem normBlock_integer_slope {n : ℕ} {m : ℤ} (hm : (gaussProd n).im = (gaussProd n).re*m) :
    (gaussProd n).re ≠ 0 ∧
    normBlock n = (Int.gcd (gaussProd n).re (gaussProd n).im)^2 * (1+m.natAbs^2) := by
  have h := normBlock_coordinates n
  rw [hm] at h
  constructor
  · intro hz
    rw [hz] at h
    have hn := factorial_sq_le_normBlock n
    have hp := Nat.factorial_pos n
    simp at h
    rw [h] at hn
    simp_all
  · rw [Int.gcd_eq_natAbs_left ⟨m,hm⟩]
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    simp only [sq_abs, h]
    ring

private theorem aligned (n : ℕ) :
    ((gaussProd n).im:ℝ)*cos (angle n) = ((gaussProd n).re:ℝ)*sin (angle n) := by
  induction n with
  | zero => simp [gaussProd, angle]
  | succ n ih =>
    let x : ℝ := n+1
    have hc := (cos_arctan_pos x).ne'
    have hs : sin (arctan x) = x * cos (arctan x) := by
      exact (div_eq_iff hc).mp ((tan_eq_sin_div_cos _).symm.trans (tan_arctan x))
    have ha : angle (n+1) = angle n + arctan x := by simp [angle, x, sum_range_succ]
    rw [gauss_step, ha, cos_add, sin_add, hs]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    dsimp [x] at *
    linear_combination (1+((n:ℝ)+1)^2) * cos (arctan ((n:ℝ)+1)) * ih

/-- A divisibility witness gives the actual tangent of the original sum. -/
theorem tangent_of_integer_slope {n : ℕ} {m : ℤ}
    (hm : (gaussProd n).im = (gaussProd n).re*m) : tan (angle n) = (m : ℝ) := by
  have h := aligned n
  rw [hm, Int.cast_mul] at h
  have hA : ((gaussProd n).re : ℝ) ≠ 0 := by exact_mod_cast (normBlock_integer_slope hm).1
  rw [mul_assoc] at h
  have hr := mul_left_cancel₀ hA h
  have hc : cos (angle n) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    have hsc := sin_sq_add_cos_sq (angle n)
    rw [hz,←hr] at hsc
    norm_num at hsc
  exact (tan_eq_sin_div_cos _).trans ((div_eq_iff hc).mpr hr.symm)


end ArctanPole

namespace ArctanPole
open Real Finset MollRigidity Chebyshev

/-- Integrality eventually forces the literal tangent past every fixed power. -/
theorem integral_slope_height (r : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (gaussProd n).re ∣ (gaussProd n).im → (n:ℝ)^r ≤ |tan (angle n)| := by
  obtain ⟨b,hb⟩ := factorial_saving r
  use max 1 b
  intro n hn h
  have hn0 : 0 < n := (le_max_left 1 b).trans hn
  let P := gaussProd n
  let g := Int.gcd P.re P.im
  obtain ⟨m,hm⟩ := h
  have he := (normBlock_integer_slope hm).2
  change normBlock n = g^2 * (1+m.natAbs^2) at he
  have hg : g ∣ normBlock n := by rw [he, pow_two, mul_assoc]; exact dvd_mul_right _ _
  have hF : g ∣ n.factorial*Nat.lcmUpto (2*n) := (gaussian_content n hn0).trans
    (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (Nat.sub_le n 1)) (Nat.lcmUpto (2*n)))
  have hsmall := hb n ((le_max_right _ _).trans hn) g blockDivisor blockDivisor_lower
    (blockDivisor_joint hg hF)
  have hbig : n.factorial ≤ g*(1+m.natAbs) := by
    have H := factorial_sq_le_normBlock n
    rw [he] at H
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    exact H.trans (Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le m.natAbs]))
  have hnat : n^r ≤ m.natAbs := by
    have hu := Nat.lt_of_mul_lt_mul_left (hsmall.trans_le hbig)
    omega
  rw [tangent_of_integer_slope hm]
  calc
    _ ≤ (m.natAbs:ℝ) := by exact_mod_cast hnat
    _ = _ := by simp


#print axioms integral_slope_height
end ArctanPole
