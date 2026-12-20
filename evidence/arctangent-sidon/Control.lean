import Rectangle

namespace AMMSidon
noncomputable section
open Five

theorem lead_bounds (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ax : x ≤ 1/4) (ay : y ≤ 1/4) :
    -10 ≤ leading x y ∧ leading x y ≤ -1/1000 := by
  let u := (1-x)*(1-y)
  let v := (1+x)*(1+y)
  have ul : 1/2 ≤ u := by dsimp [u]; nlinarith [mul_nonneg hx hy]
  have uh : u ≤ 1 := by dsimp [u]; nlinarith [mul_nonneg hx (show 0 ≤ 1-y by linarith)]
  have vl : 1 ≤ v := by dsimp [v]; nlinarith [mul_nonneg hx hy]
  have vh : v ≤ 2 := by
    dsimp [v]
    nlinarith [mul_le_mul ax ay hy (by norm_num : (0:ℝ) ≤ 1/4)]
  have u2l : 1/4 ≤ u^2 := by nlinarith
  have u2h : u^2 ≤ 1 := by nlinarith
  have v2l : 1 ≤ v^2 := by nlinarith
  have v2h : v^2 ≤ 4 := by nlinarith
  let p := 53275*u^2+19692*v^2-385200*x*y
  have pl : 8000 ≤ p := by
    dsimp [p]
    nlinarith only [u2l,v2l,mul_le_mul ax ay hy (by norm_num : (0:ℝ) ≤ 1/4)]
  have ph : p ≤ 140000 := by
    dsimp [p]
    nlinarith only [u2h,v2h,mul_nonneg hx hy]
  have ul' : 1/4 ≤ u^2*v := by nlinarith
  have uh' : u^2*v ≤ 2 := by nlinarith
  change -10 ≤ -13*u^2*v*p/5644800 ∧ -13*u^2*v*p/5644800 ≤ -1/1000
  constructor <;> nlinarith only [mul_le_mul ul' pl (by norm_num) (by positivity),
      mul_le_mul uh' ph (by linarith only [pl] : 0 ≤ p) (by norm_num)]

abbrev Inputs := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def error (p : Inputs) : ℝ :=
  rem3 p.1 (box p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma continuous_error : Continuous error := by
  unfold error box rect composite avgP avgQ del dif shifted sample
  fun_prop

theorem box_bound (K : ℝ) : ∃ H : ℝ, 1 ≤ H ∧
    ∀ t x y h i j k : ℝ, 0 < t → t ≤ 1 → 0 ≤ x → 0 ≤ y → x ≤ 1/4 → y ≤ 1/4 →
      |h| ≤ K → |i| ≤ K → |j| ≤ K → |k| ≤ K → 2000*H*t < 1 →
      -(11*t^2) ≤ ev t (box t x y h i j k) ∧ ev t (box t x y h i j k) < 0 := by
  let A : Inputs := (0,0,0,-K,-K,-K,-K)
  let B : Inputs := (1,1,1,K,K,K,K)
  obtain ⟨m,hm⟩ := isCompact_Icc (a:=A) (b:=B) |>.bddAbove_image continuous_error.abs.continuousOn
  refine ⟨max 1 m, le_max_left .., ?_⟩
  intro t x y h i j k ht ht' hx hy ax ay uh ui uj uk hsmall
  let z : Inputs := (t,x,y,h,i,j,k)
  have hz : z ∈ Set.Icc A B :=
    ⟨⟨ht.le,hx,hy,(abs_le.mp uh).1,(abs_le.mp ui).1,(abs_le.mp uj).1,(abs_le.mp uk).1⟩,
     ⟨ht',show x ≤ 1 by linarith,show y ≤ 1 by linarith,
       (abs_le.mp uh).2,(abs_le.mp ui).2,(abs_le.mp uj).2,(abs_le.mp uk).2⟩⟩
  have hb : |error z| ≤ max 1 m := (hm (Set.mem_image_of_mem _ hz)).trans (le_max_right ..)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht.le
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht.le
  have l := lead_bounds x y hx hy ax ay
  have h1 : -11 ≤ leading x y + t*error z := by nlinarith only [hl,hsmall,l.1]
  have h2 : leading x y + t*error z < 0 := by nlinarith only [hu,hsmall,l.2]
  obtain ⟨l0,l1,l2⟩ := low t x y h i j k
  rw [ev_prefix, l0,l1,l2]
  change - (11*t^2) ≤ 0+t*0+t^2*leading x y+t^3*error z ∧
      0+t*0+t^2*leading x y+t^3*error z < 0
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  · nlinarith only [mul_lt_mul_of_pos_left h2 (by positivity : 0 < t^2)]

end
end AMMSidon
