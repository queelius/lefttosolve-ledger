/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
A two-sided finite gap at the harmonic crossing. The square tests are from
the Cantrell proof. The column thresholds below use the whole odd lattice.
-/
import BBands
import BScale

namespace HarmonicWindow
open Real
noncomputable section

def gapFactor (n : ℕ) : ℝ := min (√(n:ℝ)) 5000000000000

lemma le_gapFactor {n : ℕ} {a : ℝ} (ha : a^2 ≤ n) (hb : a ≤ 5000000000000) :
    a ≤ gapFactor n :=
  le_min (le_sqrt_of_sq_le ha) hb

private theorem q_mass (k : ℕ) (hk : 10 ≤ k) :
    2*(60000*X k)^2 ≤ (col k).q := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have hx : 46 ≤ X k := by unfold X; omega
    have he : X (k+1) = X k+4 := by unfold X; omega
    rw [he, q_step]
    have step := mul_le_mul_of_nonneg_right (show 4 ≤ X k by omega) (col_growth k).2.1.le
    have aux : (X k+4)^2 ≤ (2*X k)^2 := by gcongr; omega
    linarith only [aux,ih,step,(col_growth k).1]

private theorem mass (n k : ℕ) (hk : 10 ≤ k) (hu : k < 17000000)
    (h : (col k).q ≤ 2*(n:ℤ)-1) :
    60000*(X k:ℝ) ≤ gapFactor n ∧ 4000000*(X k:ℝ) ≤ 2*(n:ℝ)-1 := by
  have hx : 46 ≤ X k := by unfold X; omega
  have hq := (q_mass _ hk).trans h
  have hv : (60000*X k)^2 ≤ (n:ℤ) := by omega
  have hw : 4000000*X k ≤ 2*(n:ℤ)-1 := by
    linarith only [hq, mul_le_mul_of_nonneg_right hx (show 0 ≤ X k by omega),hx]
  refine ⟨le_gapFactor ?_ ?_,?_⟩
  · exact_mod_cast hv
  · exact_mod_cast (show 60000*X k ≤ 5000000000000 by unfold X; omega)
  · exact_mod_cast hw

private theorem scale_separation (k : ℕ) (hk : 10 ≤ k) (hu : k < 17000000)
    (d : ℤ) (hd : 0 < d) (ho : d%2 = 1) :
    (sg k:ℝ)*((d:ℝ)^2)+1/10000 < (scale k)*c ∨
    (scale k)*c+1/10000 < (sg k:ℝ)*((d:ℝ)^2) := by
  have hx : (46:ℝ) ≤ X k := by exact_mod_cast (show 46 ≤ X k by unfold X; omega)
  obtain ⟨hp,_,hl,hr⟩ := scale_bounds k (by omega)
  have hs : 46 < scale k := by linarith only [hx,hp,hl]
  have hs' : 0 < scale k := by linarith
  have h₁ := mul_lt_mul_of_pos_left cbound.2 hs'
  have h₂ := mul_lt_mul_of_pos_left c_digits.1 hs'
  rcases sg_cases k with h|h
  · obtain ⟨j,rfl⟩ := (sg_pos_iff k).mp h
    let i := (d.toNat-1)/2
    have he : d = mult i := by unfold mult i; omega
    rw [he,h,Int.cast_one,one_mul]
    by_cases hi : i < 2000
    · have hg := mul_lt_mul_of_pos_right (show (X (2*j):ℝ) < scale (2*j) by
        linarith only [hl,hp]) cbound.1
      by_cases hj : X (2*j) ≤ 2000
      · rcases (square_bands i j hi).2 (by exact_mod_cast hj) with hb|hb
        · left; linarith only [hg,hb]
        · right
          linarith only [hb,c_digits.2,mul_lt_mul_of_pos_right hr cbound.1]
      · rcases (square_bands i j hi).1 with hb|hb
        · left; linarith only [hg,hb]
        · right
          linarith only [hb,cbound.2,
            mul_lt_mul_of_pos_right (scale_tight _ (lt_of_not_ge hj)) cbound.1]
    · have ha : (4001:ℝ) ≤ mult i := by
        exact_mod_cast (show 4001 ≤ mult i by unfold mult; omega)
      have hb : (4001:ℝ)^2 ≤ (mult i:ℝ)^2 := by gcongr
      have hh : (X (2*j):ℝ) ≤ 68000006 := by
        exact_mod_cast (show X (2*j) ≤ 68000006 by unfold X; omega)
      right
      linarith only [hb,h₁,hh,hr]
  · left
    rw [h, Int.cast_neg, Int.cast_one]
    linarith only [h₂,hs,sq_nonneg (d:ℝ)]

private theorem late (n k : ℕ) (hk : 10 ≤ k) (hu : k < 17000000)
    (d : ℤ) (hd : 0 < d) (ho : d%2 = 1)
    (hv : (col k).q ≤ 2*(n:ℤ)-1)
    (z : ℝ) (hz : |z-c| * gapFactor n ≤ 2719/500)
    (ha : |z - (sg k:ℝ)*((d:ℝ)^2/scale k)| < 4/(2*(n:ℝ)-1)) : False := by
  let x := (X k:ℝ)
  let r := (sg k:ℝ)*((d:ℝ)^2/scale k)
  have hx : 46 ≤ x := by unfold x; exact_mod_cast (show 46 ≤ X k by unfold X; omega)
  have hx0 : 0 < x := by linarith
  obtain ⟨hf,hm⟩ := mass n k hk hu hv
  change 60000*x ≤ _ at hf
  change 4000000*x ≤ _ at hm
  have hp : 0 < 2*(n:ℝ)-1 := by linarith
  have h₁ : |z-c| * x ≤ 91/1000000 := by
    linarith only [hz, mul_le_mul_of_nonneg_left hf (abs_nonneg (z-c))]
  have h₂ : |z-r| * x ≤ 1/1000000 := by
    have ht : |z-r| * (2*(n:ℝ)-1) < 4 := (lt_div_iff₀ hp).mp ha
    linarith only [ht, mul_le_mul_of_nonneg_left hm (abs_nonneg (z-r))]
  have h₃ : |r-c| * x ≤ 92/1000000 := by
    have ht : |r-c| ≤ |z-c|+|z-r| := by
      rw [abs_sub_comm z r,add_comm]; exact abs_sub_le r z c
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht hx0.le]
  obtain ⟨hb,_,hl,hr⟩ := scale_bounds k (by omega)
  change scale k < x+1/5 at hr
  have hs : 0 < scale k := by unfold x at *; linarith only [hx,hb,hl]
  have ht : scale k ≤ (101/100)*x := by linarith only [hx,hr]
  have hdif : |(sg k:ℝ)*((d:ℝ)^2)-scale k*c| < 1/10000 := by
    rw [show (sg k:ℝ)*((d:ℝ)^2)-scale k*c = (r-c)*scale k by
          unfold r; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hs.ne', mul_comm c],
        abs_mul, abs_of_pos hs]
    linarith only [h₃,mul_le_mul_of_nonneg_left ht (abs_nonneg (r-c))]
  obtain ⟨h₄,h₅⟩ := abs_lt.mp hdif
  rcases scale_separation k hk hu d hd ho with h|h <;> linarith only [h₄,h₅,h]

private lemma close_to_c {n : ℕ} {z r : ℝ}
    (hz : |z-c| * gapFactor n ≤ 2719/500)
    (ha : |z-r| < 4/(2*(n:ℝ)-1))
    {v t : ℝ} (hv : v ≤ 2*(n:ℝ)-1) (ht : t ≤ gapFactor n) (hv0 : 0 < v) (ht0 : 0 < t) :
    |r-c| < 4/v+(2719/500)/t := by
  have hh : |z-c| ≤ (2719/500)/t := (le_div_iff₀ ht0).mpr
    ((mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans hz)
  rw [abs_sub_comm] at ha
  exact lt_of_le_of_lt (abs_sub_le r z c) (add_lt_add_of_lt_of_le
    (ha.trans_le (by gcongr)) hh)

private theorem first_two (n k : ℕ) (hn : 37 ≤ n) (hk : 2 ≤ k) (hk' : k < 4)
    (d : ℤ) (_hd : 0 < d) (ho : d%2 = 1)
    (hv : 2*(n:ℤ)-1 = d*(col k).q)
    (z : ℝ) (hz : |z-c| * gapFactor n ≤ 2719/500)
    (ha : |z - (sg k:ℝ)*((d:ℝ)^2/scale k)| < 4/(2*(n:ℝ)-1))
    (hu : z ≤ c ∨ 108 ≤ n) : False := by
  obtain ⟨hp,_,hl,hr⟩ := scale_bounds k hk
  have hc := c_digits
  rcases show k = 2 ∨ k = 3 by omega with h|h <;> subst k
  · rw [show (col 2).q = 71 by decide] at hv
    have h₁ : 73 ≤ 2*(n:ℝ)-1 := by
      exact_mod_cast (show 73 ≤ 2*(n:ℤ)-1 by omega)
    have h₂ : (6:ℝ) ≤ gapFactor n :=
      le_gapFactor (by exact_mod_cast (show 6^2 ≤ n by omega)) (by norm_num)
    have h₃ : 4/(2*(n:ℝ)-1) ≤ 4/73 := by gcongr
    rw [show sg 2 = 1 by decide,Int.cast_one,one_mul] at ha
    rw [show X 2 = 14 by decide] at hl hr
    norm_num at hl hr
    have hs : 0 < scale 2 := by linarith
    have high : z ≤ c+1 := by
      have ht := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (z-c))
      linarith only [hz,ht,le_abs_self (z-c)]
    have low := (abs_lt.mp ha).1
    rcases hu with hu|hu
    · have hd' : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      have hx : (3:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
      have hh : 1/2 < (d:ℝ)^2/scale 2 :=
        (lt_div_iff₀ hs).mpr (by linarith only [hx,hr])
      linarith only [hh,low,hu,h₃,cbound.2]
    · have hd' : (5:ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
      have hx : (5:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
      have hh : 3/2 < (d:ℝ)^2/scale 2 :=
        (lt_div_iff₀ hs).mpr (by linarith only [hx,hr])
      linarith only [hh,low,high,h₃,cbound.2]
  · rw [show (col 3).q = 1001 by decide] at hv
    have h₁ : 1001 ≤ 2*(n:ℝ)-1 := by
      exact_mod_cast (show 1001 ≤ 2*(n:ℤ)-1 by omega)
    have hn' : (501:ℝ) ≤ n := by exact_mod_cast (show 501 ≤ n by omega)
    have h₂ : (223:ℝ)/10 ≤ gapFactor n := le_gapFactor (by linarith only [hn']) (by norm_num)
    have h := (abs_lt.mp (close_to_c hz ha h₁ h₂ (by norm_num) (by norm_num))).1
    rw [show sg 3 = -1 by decide,Int.cast_neg,Int.cast_one] at h
    rw [show X 3 = 18 by decide] at hl hr
    norm_num at hl hr
    have hs : 0 < scale 3 := by linarith
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hx : (1:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
    have hh : 5/91 < (d:ℝ)^2/scale 3 :=
      (lt_div_iff₀ hs).mpr (by linarith only [hx,hr])
    linarith only [hh,h,hc.1]

private theorem middle (n k : ℕ) (hk : 4 ≤ k) (hk' : k < 10)
    (d : ℤ) (hd : 0 < d) (ho : d%2 = 1)
    (hv : (col k).q ≤ 2*(n:ℤ)-1)
    (z : ℝ) (hz : |z-c| * gapFactor n ≤ 2719/500)
    (ha : |z - (sg k:ℝ)*((d:ℝ)^2/scale k)| < 4/(2*(n:ℝ)-1)) : False := by
  obtain ⟨hp,_,hl,hr⟩ := scale_bounds k (by omega)
  have hx : (22:ℝ) ≤ X k := by exact_mod_cast (show 22 ≤ X k by unfold X; omega)
  have hs : 22 < scale k := by linarith only [hx,hp,hl]
  have hs0 : 0 < scale k := by linarith
  have hm := (q_strict.monotone hk).trans hv
  change (col 4).q ≤ _ at hm
  rw [show (col 4).q = 18089 by decide] at hm
  have h₁ : 18089 ≤ 2*(n:ℝ)-1 := by exact_mod_cast hm
  have h₂ : (95:ℝ) ≤ gapFactor n :=
    le_gapFactor (by exact_mod_cast (show 95^2 ≤ n by omega)) (by norm_num)
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp (close_to_c hz ha h₁ h₂ (by norm_num) (by norm_num))
  have hsg : sg k = 1 := by
    rcases sg_cases k with e|e
    · exact e
    · rw [e,Int.cast_neg,Int.cast_one] at ha₁
      linarith only [ha₁,c_digits.1,show 0 ≤ (d:ℝ)^2/scale k by positivity]
  rw [hsg,Int.cast_one,one_mul] at ha₁ ha₂ ha
  have hd' : (3:ℝ) ≤ d := by
    by_cases hh : d = 1
    · rw [hh,Int.cast_one,one_pow] at ha₁
      have hu : 1 / scale k < 1/22 := by gcongr
      linarith only [ha₁,c_digits.1,hu]
    exact_mod_cast (show 3 ≤ d by omega)
  have hd'' : (3:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
  by_cases h : 6 ≤ k
  · have hq := (q_strict.monotone h).trans hv
    change (col 6).q ≤ _ at hq
    rw [show (col 6).q = 10391023 by decide] at hq
    have h₃ : (2000:ℝ) ≤ gapFactor n :=
      le_gapFactor (by exact_mod_cast (show 2000^2 ≤ n by omega)) (by norm_num)
    have hh := (abs_lt.mp (close_to_c hz ha h₁ h₃ (by norm_num) (by norm_num))).2
    have h₄ : (X k:ℝ) ≤ 42 := by exact_mod_cast (show X k ≤ 42 by unfold X; omega)
    have hu : 21/100 < (d:ℝ)^2/scale k :=
      (lt_div_iff₀ hs0).mpr (by linarith only [hd'',hr,h₄])
    linarith only [hh,hu,cbound.2]
  · have h₄ : (X k:ℝ) ≤ 26 := by exact_mod_cast (show X k ≤ 26 by unfold X; omega)
    have hu : 3/10 < (d:ℝ)^2/scale k :=
      (lt_div_iff₀ hs0).mpr (by linarith only [hd'',hr,h₄])
    linarith only [ha₂,hu,cbound.2]

theorem harmonic_gap {n l : ℕ} (hn : 37 ≤ n) (hl : n ≤ l)
    (hu : block n l ≤ 1 ∨ 108 ≤ n)
    (hc : ∀ k : ℕ, (col k).q ≤ 2*(n:ℤ)-1 → k < 17000000) :
    1 < |block n l - 1| * (n:ℝ)^2 * gapFactor n := by
  have hn₁ : (6:ℝ) ≤ gapFactor n :=
    le_gapFactor (by exact_mod_cast (show 6^2 ≤ n by omega)) (by norm_num)
  by_contra! he
  have hz : |Z n l-c| * gapFactor n ≤ 2719/500 := by
    unfold Z
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*exp 1*(n:ℝ)^2)]
    linarith only [ehigh, mul_le_mul_of_nonneg_left he (show 0 ≤ 2*exp 1 by positivity)]
  have hh : |Z n l-c| ≤ 1 := by
    linarith only [hz,mul_le_mul_of_nonneg_left hn₁ (abs_nonneg (Z n l-c))]
  have he' : Z n l ≤ c ∨ 108 ≤ n := by
    rcases hu with h|h
    · left
      unfold Z
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
    · exact Or.inr h
  have hb := harmonic_bridge_centered n l (by omega) hl
  let u := 2*(l:ℤ)+1
  let v := 2*(n:ℤ)-1
  have hw : |offset u v| ≤ 3 := by
    unfold offset u v
    push_cast
    exact hb.1 (abs_le.mp hh)
  have ha : |Z n l-offset u v/2| < 4/(2*(n:ℝ)-1) := by
    unfold offset u v at hw ⊢
    push_cast at hw ⊢
    exact hb.2 hw
  obtain ⟨k,hk,d,hd,ho,hp,hq⟩ := column_only u v (by unfold u; omega)
    (by unfold v; omega) (by unfold v; omega) hw
  rw [hp,hq,single_offset] at ha
  rw [show (sg k:ℝ)*(2*(d:ℝ)^2/scale k)/2 = (sg k:ℝ)*((d:ℝ)^2/scale k) by ring] at ha
  have hm : (col k).q ≤ v :=
    (le_mul_of_one_le_left (col_growth k).2.1.le (show 1 ≤ d by omega)).trans hq.ge
  by_cases h : k < 4
  · exact first_two n k hn hk h d hd ho hq _ hz ha he'
  by_cases h' : k < 10
  · exact middle n k (by omega) h' d hd ho hm _ hz ha
  exact late n k (by omega) (hc k hm) d hd ho hm _ hz ha

theorem root_gap {n l : ℕ} (hn : 37 ≤ n) (hl : n ≤ l)
    (hu : block n l ≤ 1 ∨ 108 ≤ n) (hc : n ≤ 10^100000000) :
    1 < |(∑ j ∈ Finset.Icc n l, (j:ℝ)⁻¹)-1| * (n:ℝ)^2 *
      min (√(n:ℝ)) 5000000000000 :=
  harmonic_gap hn hl hu fun _ h => column_cutoff le_rfl hc h

end
end HarmonicWindow
