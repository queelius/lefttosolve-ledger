import Rectangle

/-! Uniform inversion of the midpoint expansion at a nearby pole.
Use t = 1 / z² and Y = z / T. The inverse scale required at the end
is t Y². All formal series through degree four carry the full tail. -/

namespace AMMSidon
noncomputable section
open Real Five

def logarithm (h : ℝ) : Five := (0,5/24,-19/192,755/8064,-2537/18432,h)

def taylor (w : ℝ) : ℝ := 1 - w + w^2/2 - w^3/6 + w^4/24

def ex (t h r : ℝ) : Five :=
  let w := logarithm h
  let w2 := Five.sq t w
  plus (plus (minus (con 1) w) (sc (1/2) w2))
    (plus (minus (sc (1/24) (Five.sq t w2)) (sc (1/6) (mix t w w2))) (0,0,0,0,0,r))

def correction (t : ℝ) (Y : Five) : Five :=
  let s := sh t (Five.sq t Y)
  plus (con 1) (mix t s (plus (con a) (mix t s (plus (con b)
    (mix t s (plus (con c) (sc d s)))))))

def residual (t h r : ℝ) : Five := minus (ex t h r) (correction t (ex t h r))

lemma eval_ex (t h r : ℝ) :
    ev t (ex t h r) = taylor (ev t (logarithm h)) + t^5*r := by
  have he : ev t (0,0,0,0,0,r) = t^5*r := by simp only [ev]; ring
  simp only [ex,ev_plus,ev_minus,ev_con,ev_sq,ev_sc,ev_mix,he,taylor]
  ring

lemma eval_correction (t : ℝ) (Y : Five) :
    ev t (correction t Y) = expansion (t * (ev t Y)^2) 0 := by
  simp only [correction,ev_plus,ev_mix,ev_con,ev_sh,ev_sq,ev_sc,expansion]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma residual_zero (t h r : ℝ) :
    let R := residual t h r
    R.1 = 0 ∧ R.2.1 = 0 ∧ R.2.2.1 = 0 ∧ R.2.2.2.1 = 0 ∧ R.2.2.2.2.1 = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [residual,correction,ex,logarithm,minus,plus,mix,sc,sh,con,Five.sq,a,b,c,d] <;> ring

def tail5 (p : ℝ × ℝ × ℝ) := (residual p.1 p.2.1 p.2.2).2.2.2.2.2

set_option maxHeartbeats 1200000 in
lemma cont_tail5 : Continuous tail5 := by
  unfold tail5 residual correction ex logarithm
  fun_prop

theorem inverse_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t h r : ℝ, 0 < t → t ≤ 1 →
       |h| ≤ 100000000 → |r| ≤ 1000000000^5 →
       let Y := taylor (ev t (logarithm h)) + t^5*r
       |Y - expansion (t*Y^2) 0| ≤ t^5*M := by
  let A : ℝ × ℝ × ℝ := (0,-100000000,-(1000000000^5))
  let B : ℝ × ℝ × ℝ := (1,100000000,1000000000^5)
  obtain ⟨m,hm⟩ := isCompact_Icc (a:=A) (b:=B) |>.bddAbove_image cont_tail5.abs.continuousOn
  refine ⟨max 1 m,le_max_left ..,?_⟩
  intro t h r ht ht' hh hr
  have hz : (t,h,r) ∈ Set.Icc A B :=
    ⟨⟨ht.le,(abs_le.mp hh).1,(abs_le.mp hr).1⟩,⟨ht',(abs_le.mp hh).2,(abs_le.mp hr).2⟩⟩
  have hb : |tail5 (t,h,r)| ≤ max 1 m := (hm (Set.mem_image_of_mem _ hz)).trans (le_max_right ..)
  dsimp only
  rw [← eval_ex, ← eval_correction, ← ev_minus]
  change |ev t (residual t h r)| ≤ _
  obtain ⟨h0,h1,h2,h3,h4⟩ := residual_zero t h r
  have he : ev t (residual t h r) = t^5 * tail5 (t,h,r) := by
    simp only [ev,h0,h1,h2,h3,h4,tail5]
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < t^5)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem logarithm_small {t h : ℝ} (ht : 0 < t) (ht' : 1000000000*t ≤ 1)
    (hh : |h| ≤ 100000000) :
    |ev t (logarithm h)| ≤ 1000000000*t := by
  have hu : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have add (c x m : ℝ) (hc : |c| ≤ 1) (hx : |x| ≤ m) :
      |c+t*x| ≤ 1+m := by
    apply (abs_add_le ..).trans
    apply add_le_add hc
    rw [abs_mul]
    exact (mul_le_mul hu hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₄ := add (-2537/18432) _ _ (by norm_num) hh
  have h₃ := add (755/8064) _ _ (by norm_num) h₄
  have h₂ := add (-19/192) _ _ (by norm_num) h₃
  have h₁ := add (5/24) _ _ (by norm_num) h₂
  simp only [ev,logarithm,zero_add,abs_mul,abs_of_pos ht]
  rw [mul_comm (1000000000:ℝ)]
  exact mul_le_mul_of_nonneg_left (h₁.trans (by norm_num)) ht.le

lemma taylor_error {w : ℝ} (hw : |w| ≤ 1) : |exp (-w) - taylor w| ≤ |w|^5 := by
  have hb := Real.exp_bound (x := -w) (n:=5) (by rwa [abs_neg]) (by decide)
  rw [abs_neg] at hb
  have he : (∑ m ∈ Finset.range 5, (-w)^m / (m.factorial:ℝ)) = taylor w := by
    norm_num [Finset.sum_range_succ,Nat.factorial,taylor]
    ring
  rw [he] at hb
  apply hb.trans
  exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])

theorem inverse_fit : ∃ K : ℝ, 1 ≤ K ∧ ∀ t h : ℝ,
    0 < t → 1000000000*t ≤ 1 → |h| ≤ 100000000 →
    let Y := exp (-ev t (logarithm h))
    ∃ e : ℝ, |e| ≤ K ∧ Y = expansion (t*Y^2) e := by
  obtain ⟨M,hM,H⟩ := inverse_bound
  refine ⟨3^10*M, by linarith,?_⟩
  intro t h ht hu hh
  let w := ev t (logarithm h)
  let Y := exp (-w)
  have hw : |w| ≤ 1000000000*t := logarithm_small ht hu hh
  have hw' : |w| ≤ 1 := hw.trans hu
  have ht5 : 0 < t^5 := by positivity
  let r := (Y - taylor w)/t^5
  have hr : |r| ≤ 1000000000^5 := by
    unfold r
    rw [abs_div,abs_of_pos ht5,div_le_iff₀ ht5,←mul_pow]
    exact (taylor_error hw').trans (pow_le_pow_left₀ (abs_nonneg _) hw _)
  have htay : taylor (ev t (logarithm h)) + t^5*r = Y := by
    dsimp only [r,w]
    field_simp
    ring
  have heb := H t h r ht (by linarith) hh hr
  dsimp only at heb
  rw [htay] at heb
  have hx : exp w ≤ 3 := by linarith [(abs_le.mp (Real.abs_exp_sub_one_le hw')).2]
  have hy : 1/3 ≤ Y := by
    dsimp only [Y]
    rw [exp_neg, ←one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hx
  have hy' : 0 < Y := exp_pos _
  let u := t*Y^2
  have hu5 : 0 < u^5 := by unfold u; positivity
  have hm : 0 < M := by linarith
  change ∃ e : ℝ, |e| ≤ 3^10*M ∧ Y = expansion u e
  use (Y-expansion u 0)/u^5
  constructor
  · rw [abs_div,abs_of_pos hu5,div_le_iff₀ hu5]
    apply heb.trans
    have hu' : t ≤ 9*u := by
      unfold u
      nlinarith only [mul_le_mul_of_nonneg_left (show 1/9 ≤ Y^2 by nlinarith) ht.le]
    calc
      _ ≤ (9*u)^5*M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hu' 5) hm.le
      _ = _ := by ring
  · have he (e : ℝ) : expansion u e = expansion u 0 + u^5*e := by unfold expansion; ring
    rw [he ((Y-expansion u 0)/u^5),mul_div_cancel₀ _ hu5.ne']
    ring

#print axioms inverse_fit
end
end AMMSidon
