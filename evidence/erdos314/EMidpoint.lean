/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
A two-sided midpoint estimate for consecutive harmonic sums.
-/
import Mathlib

namespace HarmonicWindow
open Real Set Finset
noncomputable section

def block (n l : ℕ) : ℝ := ∑ j ∈ Icc n l, (j : ℝ)⁻¹

private def err (s : ℝ) : ℝ :=
  (2*s)/(1+s) - log (1+2*s) + (s^2 - s^2/(1+2*s)^2)/6

private def cap (s : ℝ) : ℝ := (s^4 - s^4/(1+2*s)^4)/4

private lemma grows {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) {s : ℝ} (hs : 0 ≤ s) : f 0 ≤ f s := by
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(h t ht').deriv]
      exact hg t ht'
  exact mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs

private lemma errDeriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt err (2*s^4*(4*s^2+14*s+7)/(3*(s+1)^2*(2*s+1)^3)) s := by
  have h := hasDerivAt_id' s
  have h1 := (h.const_mul 2).const_add 1
  have h2 := (h.const_mul 2).div (h.const_add 1) (by positivity)
  have h3 := h1.log (by positivity)
  have h4 := ((h.fun_pow 2).sub ((h.fun_pow 2).div (h1.fun_pow 2) (by positivity))).div_const 6
  convert! (h2.sub h3).add h4 using 1
  try dsimp
  field_simp
  ring

private lemma capDeriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s => cap s-err s)
      (2*s^4*(48*s^6+216*s^5+392*s^4+348*s^3+167*s^2+48*s+8)/
      (3*(s+1)^2*(2*s+1)^5)) s := by
  have h := hasDerivAt_id' s
  have h1 := (h.const_mul 2).const_add 1
  have hc := ((h.fun_pow 4).sub ((h.fun_pow 4).div (h1.fun_pow 4) (by positivity))).div_const 4
  convert! hc.sub (errDeriv hs) using 1
  try dsimp
  field_simp
  ring

private lemma estimates {s : ℝ} (hs : 0 ≤ s) : 0 ≤ err s ∧ err s ≤ cap s := by
  have lo := grows (f := err)
    (g := fun t => 2*t^4*(4*t^2+14*t+7)/(3*(t+1)^2*(2*t+1)^3))
    (fun _ ht => errDeriv ht) (by intro t ht; positivity) hs
  have hi := grows (f := fun t => cap t-err t)
    (g := fun t => 2*t^4*(48*t^6+216*t^5+392*t^4+348*t^3+167*t^2+48*t+8)/
      (3*(t+1)^2*(2*t+1)^5))
    (fun _ ht => capDeriv ht) (by intro t ht; positivity) hs
  have h0 : err 0 = 0 := by simp [err]
  have h1 : cap 0 = 0 := by simp [cap]
  rw [h0] at lo
  rw [h0, h1, sub_zero] at hi
  exact ⟨lo, sub_nonneg.mp hi⟩

private def primitive2 (x : ℝ) := log x + (1/x^2)/6
private def primitive4 (x : ℝ) := (1/x^4)/4
private def before (j : ℕ) := 2*(j : ℝ)-1

private lemma one_bound (j : ℕ) (hj : 1 ≤ j) :
    let v := before j
    let u := before (j+1)
    0 ≤ (j:ℝ)⁻¹ - (primitive2 u-primitive2 v) ∧
    (j:ℝ)⁻¹ - (primitive2 u-primitive2 v) ≤ primitive4 v-primitive4 u := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hv : 0 < before j := by unfold before; linarith
  have hu : 0 < before (j+1) := by unfold before; push_cast; linarith
  have eq : 1+2*(before j)⁻¹ = before (j+1)/before j := by
    field_simp
    unfold before
    push_cast
    ring
  have h := estimates (inv_nonneg.mpr hv.le)
  have he : err (before j)⁻¹ = (j:ℝ)⁻¹ - (primitive2 (before (j+1))-primitive2 (before j)) := by
    unfold err primitive2
    rw [eq, log_div hu.ne' hv.ne']
    have hdiv : 1+(before j)⁻¹ = (2*(j:ℝ))/before j := by
      field_simp
      unfold before
      ring
    rw [hdiv]
    have hj0 : 0 < (j:ℝ) := by linarith
    field_simp
    ring
  have hc : cap (before j)⁻¹ = primitive4 (before j) - primitive4 (before (j+1)) := by
    unfold cap primitive4
    rw [eq]
    field_simp
  rw [he,hc] at h
  exact h

private lemma telescope (g : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    ∑ j ∈ Ico n m, (g (j+1)-g j) = g m - g n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [sum_Ico_succ_top hi, ih]
    ring

theorem midpoint (n l : ℕ) (hn : 1 ≤ n) (hl : n ≤ l) :
    let v := 2*(n:ℝ)-1
    let u := 2*(l:ℝ)+1
    let d := block n l - log (u/v) - (1/u^2-1/v^2)/6
    0 ≤ d ∧ d ≤ (1/v^4)/4 := by
  have hv : 0 < before n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold before
    linarith
  let e (j : ℕ) := (j:ℝ)⁻¹ - (primitive2 (before (j+1))-primitive2 (before j))
  have lo : 0 ≤ ∑ j ∈ Ico n (l+1), e j := by
    exact sum_nonneg fun j hj => (one_bound j (hn.trans (mem_Ico.mp hj).1)).1
  have hi : ∑ j ∈ Ico n (l+1), e j ≤ ∑ j ∈ Ico n (l+1),
      (primitive4 (before j)-primitive4 (before (j+1))) := by
    exact sum_le_sum fun j hj => (one_bound j (hn.trans (mem_Ico.mp hj).1)).2
  have eEq : ∑ j ∈ Ico n (l+1), e j =
      block n l - (primitive2 (before (l+1))-primitive2 (before n)) := by
    unfold e block
    rw [sum_sub_distrib, telescope (fun i => primitive2 (before i)) (Nat.le.step hl),
      show Finset.Ico n (l+1) = Finset.Icc n l by ext i; simp]
  rw [eEq] at lo hi
  have ht := telescope (fun i => -primitive4 (before i)) (Nat.le.step hl)
  simp only [neg_sub_neg] at ht
  rw [ht] at hi
  have last : 0 ≤ primitive4 (before (l+1)) := by unfold primitive4; positivity
  have hu' : 0 < 2*(l:ℝ)+1 := by positivity
  have w : before (l+1) = 2*(l:ℝ)+1 := by unfold before; push_cast; ring
  dsimp only
  unfold before at hv
  rw [log_div hu'.ne' hv.ne']
  simp only [Nat.succ_eq_add_one, w] at lo hi last
  unfold primitive2 at lo hi
  unfold primitive4 at hi last
  unfold before at lo hi
  constructor <;> linarith only [lo,hi,last]

end
end HarmonicWindow
