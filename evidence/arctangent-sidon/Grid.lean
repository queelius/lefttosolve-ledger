import Control

/-! The polynomial tested on a single rectangle takes values on a fixed
lattice. Its normalized expansion then excludes every such rectangle
at sufficiently small inverse scale. -/

namespace AMMSidon
noncomputable section
open Five

def poly (D F P Q : ℝ) : ℝ :=
  D^2 * Q - 1/2*D*F*P - (117/560*F^2 + 5/63*(D^2)^2 - 25/14*D^2)

def statD (A B C E : ℝ) := (-24/5)*(A*E - B*C)
def statF (A B C E : ℝ) := 9*((A^2-2*a)*(E^2-2*a)-(B^2-2*a)*(C^2-2*a))
def statP (A B C E : ℝ) := (A*E+B*C)/2
def statQ (A B C E : ℝ) := (A^2+B^2+C^2+E^2)/2

def value (A B C E : ℝ) :=
  poly (statD A B C E) (statF A B C E) (statP A B C E) (statQ A B C E)

set_option maxHeartbeats 1200000 in
theorem lattice (m n p w : ℤ) :
    ∃ z : ℤ, 3584000*value (m/2) (n/2) (p/2) (w/2) = (z:ℝ) := by
  let u : ℤ := m*w-n*p
  let v : ℤ := (3*m^2+5)*(3*w^2+5)-(3*n^2+5)*(3*p^2+5)
  let s : ℤ := m*w+n*p
  let t : ℤ := m^2+n^2+p^2+w^2
  use 645120*u^2*t+16800*u*v*s-2925*v^2-589824*u^4+9216000*u^2
  dsimp only [u,v,s,t,value,poly,statD,statF,statP,statQ,a]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
theorem evaluate (l r s A B C E : ℝ) (p q u v : Five) (hl : 0 < l)
    (hp : ev (l^2) p = A*l) (hq : ev (l^2) q = B*(l*r))
    (hu : ev (l^2) u = C*(l*s)) (hv : ev (l^2) v = E*(l*r*s))
    (hz0 : (del (l^2) p q u v).1 = 0)
    (hz1 : (dif (l^2) (r^2) (s^2) p q u v).1 = 0)
    (hz2 : (dif (l^2) (r^2) (s^2) p q u v).2.1 = 0) :
    ev (l^2) (rect (l^2) (r^2) (s^2) p q u v) =
      l^2*(r^2)^2*(s^2)^2 * value A B C E := by
  have hd : ev (l^2) (drop (del (l^2) p q u v)) = r*s*statD A B C E := by
    apply mul_left_cancel₀ (show l^2 ≠ 0 by positivity)
    rw [ev_drop _ _ hz0]
    simp only [del,ev_sc,ev_minus,ev_mix,hp,hq,hu,hv,statD]
    ring
  have hf : ev (l^2) (drop (drop (dif (l^2) (r^2) (s^2) p q u v))) =
      r^2*s^2*statF A B C E := by
    apply mul_left_cancel₀ (show l^2 ≠ 0 by positivity)
    rw [ev_drop _ _ (show (drop (dif (l^2) (r^2) (s^2) p q u v)).1 = 0 from hz2)]
    apply mul_left_cancel₀ (show l^2 ≠ 0 by positivity)
    rw [ev_drop _ _ hz1]
    simp only [dif,shifted,ev_sc,ev_minus,ev_mix,ev_sq,ev_sh,ev_con,hp,hq,hu,hv,statF]
    ring
  have hP : ev (l^2) (avgP (l^2) p q u v) = l^2*r*s*statP A B C E := by
    simp only [avgP,ev_sc,ev_plus,ev_mix,hp,hq,hu,hv,statP]
    ring
  have hQ : ev (l^2) (avgQ (l^2) (r^2) (s^2) p q u v) = l^2*r^2*s^2*statQ A B C E := by
    simp only [avgQ,ev_sc,ev_plus,ev_sq,hp,hq,hu,hv,statQ]
    ring
  simp only [rect,composite,ev_minus,ev_plus,ev_mix,ev_sq,ev_sc,ev_sh,hd,hf,hP,hQ,value,poly]
  ring

/-- A half-integer represented with bounded fifth-order error in the inverse square. -/
def Fits (K l : ℝ) : Prop :=
  ∃ (m : ℤ) (h : ℝ), |h| ≤ K ∧ (m:ℝ)/2 * l = expansion (l^2) h

set_option maxHeartbeats 1200000 in
theorem no_rectangle (K : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ l r s : ℝ,
      0 < l → 0 < r → 0 < s → r ≤ 1/2 → s ≤ 1/2 →
      2000*H*l^2 < 1 → 40000000*l^2 < (r^2)^2*(s^2)^2 →
      Fits K l → Fits K (l*r) → Fits K (l*s) → Fits K (l*r*s) → False := by
  obtain ⟨H,hH,hb⟩ := box_bound K
  refine ⟨H,hH,?_⟩
  intro l r s hl hr hs hr' hs' ht ht'
  rintro ⟨m,h,ah,hh⟩ ⟨n,i,ai,hi⟩ ⟨p,j,aj,hj⟩ ⟨w,k,ak,hk⟩
  have tl : 0 < l^2 := by positivity
  have tu : l^2 ≤ 1 := by nlinarith only [ht,mul_le_mul_of_nonneg_right hH tl.le,tl]
  have br := hb (l^2) (r^2) (s^2) h i j k tl tu (sq_nonneg _) (sq_nonneg _)
    (by nlinarith) (by nlinarith) ah ai aj ak ht
  obtain ⟨z0,z1,z2⟩ := zeros (l^2) (r^2) (s^2) h i j k
  have he := evaluate l r s (m/2) (n/2) (p/2) (w/2)
    (sample 1 h) (sample (r^2) i) (sample (s^2) j) (sample (r^2*s^2) k) hl
    (by rw [sample_value,mul_one,hh]) (by rw [sample_value,hi,mul_pow])
    (by rw [sample_value,hj,mul_pow]) (by rw [sample_value,hk,mul_pow,mul_pow,mul_assoc])
    z0 z1 z2
  unfold box at br
  rw [he] at br
  obtain ⟨z,hz⟩ := lattice m n p w
  have pos : 0 < l^2*(r^2)^2*(s^2)^2 := by positivity
  have zn : (z:ℝ) < 0 := by
    rw [← hz]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_of_mul_neg_right br.2 pos.le)
  have zb : (-1:ℝ) < (z:ℝ) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← hz]
    nlinarith only [br.1, mul_lt_mul_of_pos_left ht' tl, sq_nonneg (l^2)]
  have za : (-1:ℤ) < z := by exact_mod_cast zb
  have zc : z < 0 := by exact_mod_cast zn
  omega

#print axioms no_rectangle

end
end AMMSidon
