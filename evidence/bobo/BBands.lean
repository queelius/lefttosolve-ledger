/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Close square tests for the finite Cantrell theorem.
-/
import EWindow

namespace HarmonicWindow
open Real

private def y (i : ℕ) : ℤ := 100000000000 * mult i ^ 2

private def splitIndex (i : ℕ) : ℤ :=
  (y i - 6*19586686559) / (8*19586686559)

private def outside (i : ℕ) (l r : ℤ) : Prop :=
  (8*splitIndex i+6)*19586686563 + r < y i ∧
  y i + l < (8*splitIndex i+14)*19586686559

private instance (i : ℕ) (l r : ℤ) : Decidable (outside i l r) := by
  unfold outside
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem wide : ∀ i : Fin 2000, outside i.val 50000000 50000000 := by
  decide +kernel

private theorem short : ∀ i : Fin 11, outside i.val 200000000 4000000000 := by
  decide +kernel

private lemma excludes (i j : ℕ) (l r : ℤ) (h : outside i l r) :
    y i + l < X (2*j) * 19586686559 ∨ X (2*j) * 19586686563 + r < y i := by
  unfold X
  obtain ⟨h₁,h₂⟩ := h
  by_cases hj : (j:ℤ) ≤ splitIndex i
  · right; omega
  · left; omega

lemma c_digits :
    (19586686559:ℝ)/100000000000 < c ∧ c < (19586686563:ℝ)/100000000000 := by
  have h := exp_pos 1
  have hu : 1/exp 1 < 1/(2.7182818283:ℝ) := by gcongr; exact exp_one_gt_d9
  have hl : 1/(2.7182818286:ℝ) < 1/exp 1 := by gcongr; exact exp_one_lt_d9
  unfold c
  constructor <;> linarith only [exp_one_gt_d9,exp_one_lt_d9,hu,hl]

private lemma to_real (i j : ℕ) (l r : ℤ) (h : outside i l r) :
    (mult i:ℝ)^2 + (l:ℝ)/100000000000 < (X (2*j):ℝ)*c ∨
    (X (2*j):ℝ)*c + (r:ℝ)/100000000000 < (mult i:ℝ)^2 := by
  have hx : (0:ℝ) < X (2*j) := by
    exact_mod_cast (show 0 < X (2*j) by unfold X; omega)
  rcases excludes i j l r h with e|e
  · have h₁ := Int.cast_lt (R:=ℝ) |>.mpr e
    unfold y at h₁
    push_cast at h₁
    left
    linarith only [h₁, mul_lt_mul_of_pos_left c_digits.1 hx]
  · have h₁ := Int.cast_lt (R:=ℝ) |>.mpr e
    unfold y at h₁
    push_cast at h₁
    right
    linarith only [h₁, mul_lt_mul_of_pos_left c_digits.2 hx]

theorem square_bands (i j : ℕ) (hi : i < 2000) :
    let x := (X (2*j):ℝ)
    let t := (mult i:ℝ)^2
    (t + 1/2000 < x*c ∨ x*c + 1/2000 < t) ∧
    (x ≤ 2000 → t + 1/500 < x*c ∨ x*c + 1/25 < t) := by
  dsimp only
  constructor
  · have h := to_real i j _ _ (wide ⟨i,hi⟩)
    norm_num at h ⊢
    exact h
  · intro hx
    by_cases h : i < 11
    · have r := to_real i j _ _ (short ⟨i,h⟩)
      norm_num at r ⊢
      exact r
    · right
      have hm : (23:ℝ) ≤ mult i := by
        exact_mod_cast (show 23 ≤ mult i by unfold mult; omega)
      nlinarith [mul_le_mul_of_nonneg_right hx cbound.1.le, cbound.2]
end HarmonicWindow

namespace HarmonicWindow

def firstColumn (i : ℕ) : ℕ := (splitIndex i + 1).toNat

theorem firstColumn_iff (i j : ℕ) (hi : i < 2000) :
    firstColumn i ≤ j ↔ (mult i:ℝ)^2 < (X (2*j):ℝ)*c := by
  obtain ⟨ha,hb⟩ := wide ⟨i,hi⟩
  change (8*splitIndex i+6)*19586686563 + 50000000 < y i at ha
  change y i + 50000000 < (8*splitIndex i+14)*19586686559 at hb
  have hx : (0:ℝ) < X (2*j) := by
    exact_mod_cast (show 0 < X (2*j) by unfold X; omega)
  unfold firstColumn
  constructor
  · intro h
    have he : y i < X (2*j)*19586686559 := by unfold X; omega
    have hh := Int.cast_lt (R:=ℝ) |>.mpr he
    unfold y at hh
    push_cast at hh
    linarith only [hh, mul_lt_mul_of_pos_left c_digits.1 hx]
  · intro h
    by_contra! he
    have hq : X (2*j)*19586686563 < y i := by unfold X; omega
    have hh := Int.cast_lt (R:=ℝ) |>.mpr hq
    unfold y at hh
    push_cast at hh
    linarith only [h,hh, mul_lt_mul_of_pos_left c_digits.2 hx]

end HarmonicWindow
