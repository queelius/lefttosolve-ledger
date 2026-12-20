/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The positive integral and recurrence underlie Euler's continued fraction for e.
See Lim and Steinerberger, Mathematika 71 (2025), and the earlier Lean proof
of the zero liminf by Aristotle and Wouter van Doorn. The argument here uses
one family of moments and a second derivative identity.
-/
import Mathlib

namespace HarmonicWindow
open Real Set MeasureTheory
noncomputable section

private def f (n : ℕ) (t : ℝ) : ℝ := (t*(1-t))^n * exp t
private def raw (n : ℕ) : ℝ := ∫ t in (0:ℝ)..1, f n t

def moment (n : ℕ) : ℝ := raw n / (n.factorial : ℝ)

private lemma fc (n : ℕ) : Continuous (f n) := by unfold f; fun_prop

lemma moment_pos (n : ℕ) : 0 < moment n := by
  refine div_pos ?_ (by exact_mod_cast Nat.factorial_pos n)
  refine intervalIntegral.integral_pos zero_lt_one (fc n).continuousOn ?_ ?_
  · intro t ht
    exact mul_nonneg (pow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) _) (exp_pos t).le
  · exact ⟨1/2, ⟨by norm_num, by norm_num⟩, by unfold f; positivity⟩

@[simp] lemma moment_zero : moment 0 = exp 1 - 1 := by
  simp [moment, raw, f, integral_exp]

@[simp] lemma moment_one : moment 1 = 3 - exp 1 := by
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => (3*x-x^2-3)*exp x) (f 1 t) t := by
    have h := hasDerivAt_id' t
    convert! (((h.const_mul 3).sub (h.pow 2)).sub_const 3).mul (hasDerivAt_exp t) using 1
    unfold f
    norm_num
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((fc 1).intervalIntegrable _ _)
  simp only [moment, raw, eq]
  norm_num
  ring

private def primitive (n : ℕ) (t : ℝ) : ℝ :=
  (((n:ℝ)+2)*(t*(1-t))^(n+1)*(1-2*t) - (t*(1-t))^(n+2))*exp t

private lemma elementary (n : ℕ) (t : ℝ) :
    HasDerivAt (primitive n) ((((n:ℝ)+2)*(n+1))*f n t -
      (((n:ℝ)+2)*(4*n+6))*f (n+1) t - f (n+2) t) t := by
  have h := hasDerivAt_id' t
  have dh := h.mul (h.const_sub 1)
  have h1 := ((dh.pow (n+1)).const_mul ((n:ℝ)+2)).mul ((h.const_mul 2).const_sub 1)
  convert! (h1.sub (dh.pow (n+2))).mul (hasDerivAt_exp t) using 1
  unfold f
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show n+2-1 = n+1 by omega]
  simp only [pow_succ]
  ring

private lemma fi (n : ℕ) : IntervalIntegrable (f n) volume 0 1 :=
  (fc n).intervalIntegrable _ _

private lemma raw_step (n : ℕ) :
    raw (n+2) = ((n:ℝ)+2)*(n+1)*raw n - ((n:ℝ)+2)*(4*n+6)*raw (n+1) := by
  let a : ℝ := ((n:ℝ)+2)*(n+1)
  let b : ℝ := ((n:ℝ)+2)*(4*n+6)
  have hi := ((fi n).const_mul a).sub ((fi (n+1)).const_mul b)
  have step := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := primitive n) (f' := fun t => a*f n t-b*f (n+1) t-f (n+2) t)
      (fun t _ => elementary n t) (hi.sub (fi (n+2)))
  rw [intervalIntegral.integral_sub hi (fi (n+2)),
    intervalIntegral.integral_sub ((fi n).const_mul a) ((fi (n+1)).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at step
  simp [primitive] at step
  exact sub_eq_zero.mp step |>.symm

lemma moment_step (n : ℕ) :
    moment (n+2) = moment n - (4*(n:ℝ)+6)*moment (n+1) := by
  simp only [moment, raw_step, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp
  ring

end
end HarmonicWindow
