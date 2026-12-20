/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The odd columns, their signed errors, and the integral lattice they span.
-/
import EMoment

namespace HarmonicWindow
open Real

structure Columns where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
deriving DecidableEq

def X (k : ℕ) : ℤ := 4*(k:ℤ)+6
def col : ℕ → Columns
  | 0 => ⟨3,1,1,1⟩
  | k+1 =>
    let c := col k
    ⟨X k*c.p+c.r, X k*c.q+c.s, c.p, c.q⟩

def sg (k : ℕ) : ℤ := (-1)^k

lemma sg_step (k : ℕ) : sg (k+1) = -sg k := by simp [sg, pow_succ]

lemma sg_cases (k : ℕ) : sg k = 1 ∨ sg k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rw [sg_step]; rcases ih with h|h <;> simp [h]

lemma signed_one (k : ℕ) : sg k * sg k = 1 := by
  rcases sg_cases k with h|h <;> simp [h]

lemma sg_even (k : ℕ) : sg (2*k) = 1 := by simp [sg, pow_mul]

lemma sg_pos_iff (k : ℕ) : sg k = 1 ↔ ∃ j, k = 2*j := by
  constructor
  · intro h
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨j, by omega⟩
    · rw [hj, sg_step, sg_even] at h
      contradiction
  · rintro ⟨j,rfl⟩
    exact sg_even j

lemma col_det (k : ℕ) :
    (col k).p*(col k).s - (col k).q*(col k).r = 2*sg k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sg_step, col]
    dsimp
    linarith only [ih]

lemma col_odd (k : ℕ) : (col k).p%2 = 1 ∧ (col k).q%2 = 1 ∧
    (col k).r%2 = 1 ∧ (col k).s%2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : X k % 2 = 0 := by unfold X; omega
    rw [col]
    dsimp
    exact ⟨by rw [Int.add_emod, Int.mul_emod, h]; omega,
           by rw [Int.add_emod, Int.mul_emod, h]; omega, ih.1, ih.2.1⟩

lemma col_growth (k : ℕ) :
    0 < (col k).s ∧ 0 < (col k).q ∧ (k:ℤ) ≤ (col k).q ∧
    (col k).q < (col k).p ∧ (col k).s ≤ (col k).r := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hs,hq,hk,hp,hr⟩ := ih
    have hx : 6 ≤ X k := by unfold X; omega
    have h1 : (col k).q ≤ X k*(col k).q :=
      le_mul_of_one_le_left hq.le (by omega)
    have h2 := mul_lt_mul_of_pos_left hp (show 0 < X k by omega)
    simp only [col, Nat.cast_succ]
    omega

lemma q_step (k : ℕ) : (col (k+1)).q = X k*(col k).q + (col k).s := rfl

lemma col_big (k : ℕ) (hk : 2 ≤ k) : 5*X k ≤ (col k).q ∧ 10*(col k).s < (col k).q := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hx : 14 ≤ X k := by unfold X; omega
    have hh : X (k+1) = X k + 4 := by unfold X; omega
    have hs := (col_growth k).1
    have hq := (col_growth k).2.1
    have h := mul_le_mul_of_nonneg_right hx hq.le
    rw [q_step, hh]
    change _ ∧ 10*(col k).q < _
    omega

lemma locate (v : ℤ) (hv : 71 ≤ v) : ∃ k : ℕ, 2 ≤ k ∧
    (col k).q ≤ v ∧ v < (col (k+1)).q := by
  let P (k : ℕ) := (col k).q ≤ v
  let K := Nat.findGreatest P v.toNat
  have h₂ : P 2 := by change (71:ℤ) ≤ v; exact hv
  have lower : 2 ≤ K := Nat.le_findGreatest (by omega) h₂
  have top : P K := Nat.findGreatest_spec (by omega : 2 ≤ v.toNat) h₂
  refine ⟨K,lower,top,?_⟩
  by_contra! h
  have hg := (col_growth (K+1)).2.2.1
  have hc : K+1 ≤ K := Nat.le_findGreatest (by omega) (show P (K+1) from h)
  omega

lemma lattice {u v : ℤ} (hu : u%2=1) (hv : v%2=1) (k : ℕ) :
    ∃ a b : ℤ, (a+b)%2=1 ∧ u=a*(col k).p+b*(col k).r ∧
      v=a*(col k).q+b*(col k).s := by
  let c := col k
  have hp : c.p%2=1 := (col_odd k).1
  have hq : c.q%2=1 := (col_odd k).2.1
  have hr : c.r%2=1 := (col_odd k).2.2.1
  have hs : c.s%2=1 := (col_odd k).2.2.2
  have e1 : 2 ∣ u*c.s-v*c.r := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, Int.mul_emod, hu, hs, Int.mul_emod v, hv, hr]
    decide
  have e2 : 2 ∣ v*c.p-u*c.q := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, Int.mul_emod, hv, hp, Int.mul_emod u, hu, hq]
    decide
  obtain ⟨A,hA⟩ := e1
  obtain ⟨B,hB⟩ := e2
  let a := sg k*A
  let b := sg k*B
  have hd : c.p*c.s-c.q*c.r = 2*sg k := col_det k
  have h1 : u=a*c.p+b*c.r := by
    unfold a b
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination
      sg k*c.p * hA + sg k*c.r * hB - u*sg k * hd - 2*u * signed_one k
  have h2 : v=a*c.q+b*c.s := by
    unfold a b
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination
      sg k*c.q * hA + sg k*c.s * hB - v*sg k * hd - 2*v * signed_one k
  refine ⟨a,b,?_,h1,h2⟩
  rw [h1, Int.add_emod, Int.mul_emod a, hp, Int.mul_emod b, hr] at hu
  simpa only [mul_one, Int.emod_emod, ← Int.add_emod] using hu

noncomputable section

lemma sign_identity (k : ℕ) :
    ((col k).p:ℝ) - exp 1*(col k).q = (sg k:ℝ)*moment (k+1) ∧
    ((col k).r:ℝ) - exp 1*(col k).s = -(sg k:ℝ)*moment k := by
  induction k with
  | zero =>
    change ((3:ℤ):ℝ) - exp 1*((1:ℤ):ℝ) = ((1:ℤ):ℝ)*moment 1 ∧ _
    norm_num [col, sg]
  | succ k ih =>
    rw [col, sg_step, moment_step]
    dsimp
    push_cast
    have hx : (X k:ℝ) = 4*(k:ℝ)+6 := by simp [X]
    rw [hx]
    constructor
    · linear_combination (4*(k:ℝ)+6)*ih.1 + ih.2
    · simpa using ih.1

lemma conserved (k : ℕ) :
    (col k).q * moment k + (col k).s * moment (k+1) = 2 := by
  have h := sign_identity k
  have d := congrArg (fun i : ℤ => (i : ℝ)) (col_det k)
  push_cast at d
  have hn : (sg k:ℝ) ≠ 0 := by rcases sg_cases k with hs|hs <;> simp [hs]
  apply mul_left_cancel₀ hn
  linear_combination d - ((col k).s:ℝ)*h.1 + ((col k).q:ℝ)*h.2

def scale (k : ℕ) : ℝ := 2/((col k).q * moment (k+1))

def base (k : ℕ) : ℝ := ((col k).s:ℝ)/(col k).q

lemma q_pos (k : ℕ) : (0:ℝ) < (col k).q := by
  exact_mod_cast (col_growth k).2.1

lemma scale_identity (k : ℕ) :
    scale k = (X k:ℝ)+base k+moment (k+2)/moment (k+1) := by
  have q := q_pos k
  have m := moment_pos (k+1)
  unfold scale base
  rw [moment_step k]
  have hx : (X k:ℝ) = 4*(k:ℝ)+6 := by simp [X]
  rw [hx]
  field_simp
  linarith only [conserved k]

lemma scale_bounds (k : ℕ) (hk : 2 ≤ k) :
    0 < base k ∧ base k < 1/10 ∧ (X k:ℝ)+base k < scale k ∧ scale k < (X k:ℝ)+1/5 := by
  have hq := q_pos k
  have m := moment_pos (k+1)
  have t := moment_pos (k+2)
  have h₁ : 0 < base k := div_pos (by exact_mod_cast (col_growth k).1) hq
  have h₂ : base k < 1/10 := by
    apply (div_lt_div_iff₀ hq (by norm_num : (0:ℝ)<10)).mpr
    have g : (10:ℝ)*(col k).s < (col k).q := by exact_mod_cast (col_big k hk).2
    linarith
  have h₃ : moment (k+2)/moment (k+1) < 1/10 := by
    apply (div_lt_div_iff₀ m (by norm_num : (0:ℝ)<10)).mpr
    have f := moment_step (k+1)
    push_cast at f
    have s := moment_pos (k+3)
    have h : (0:ℝ) ≤ k := by positivity
    nlinarith only [f,s,mul_nonneg h t.le]
  rw [scale_identity]
  exact ⟨h₁,h₂,lt_add_of_pos_right _ (div_pos t m),by linarith⟩

def offset (u v : ℤ) : ℝ := (v:ℝ)*((u:ℝ)-exp 1*v)

lemma lattice_offset (u v a b : ℤ) (k : ℕ)
    (hp : u=a*(col k).p+b*(col k).r) (hq : v=a*(col k).q+b*(col k).s) :
    let w := (v:ℝ)/(col k).q
    offset u v = (sg k:ℝ)*w*(2*w/scale k-2*b) := by
  have q := q_pos k
  have h := moment_pos (k+1)
  have a1 := sign_identity k
  have a2 := conserved k
  have e : 2/scale k=(col k).q*moment (k+1) := by unfold scale; field_simp
  dsimp only
  rw [show 2*((v:ℝ)/(col k).q)/scale k = (v:ℝ)*moment (k+1) by
    calc
      _ = (v:ℝ)/(col k).q * (2 / scale k) := by ring
      _ = _ := by rw [e]; field_simp]
  unfold offset
  field_simp
  rw [hp,hq]
  push_cast
  have h3 : (a:ℝ)*(col k).p + b*(col k).r - (a*(col k).q + b*(col k).s)*exp 1 =
      sg k*(a*moment (k+1)-b*moment k) := by
    linear_combination (a:ℝ)*a1.1 + (b:ℝ)*a1.2
  rw [h3]
  linear_combination -((sg k:ℝ)*b*((a:ℝ)*(col k).q + b*(col k).s)) * a2

end
end HarmonicWindow
