/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
An exact triangular cutoff in the signed harmonic window.
-/
import ESmall
import ELattice

namespace HarmonicWindow
noncomputable section

def tri (i : ℕ) := i*(i+1)/2
def mult (i : ℕ) : ℤ := 2*(i:ℤ)+1

lemma tri_twice (i : ℕ) : 2*tri i = i*(i+1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)

lemma mult_sq (i : ℕ) : mult i ^ 2 = 8*(tri i:ℤ)+1 := by
  have h : 2*(tri i:ℤ) = (i:ℤ)*(i+1) := by exact_mod_cast tri_twice i
  unfold mult
  linarith only [h]

lemma column_large (k : ℕ) (hk : 2 ≤ k) (d : ℤ) (hd : 0 < d) :
    71 ≤ d*(col k).q ∧ 0 < scale k ∧ 4/((d*(col k).q:ℤ):ℝ) < 1/scale k := by
  have hx : 14 ≤ X k := by unfold X; omega
  have hq := (col_big k hk).1
  have hodd := (col_odd k).2.1
  have h := le_mul_of_one_le_left (col_growth k).2.1.le (show 1 ≤ d by omega)
  have hv : 71 ≤ d*(col k).q := by omega
  have hv' : (71:ℝ) ≤ (↑(d*(col k).q:ℤ):ℝ) := by exact_mod_cast hv
  have hv'' : (5:ℝ)*(X k:ℝ) ≤ (↑(d*(col k).q:ℤ):ℝ) := by exact_mod_cast hq.trans h
  have hx' : (14:ℝ) ≤ X k := by exact_mod_cast hx
  obtain ⟨hb,_,hl,hu⟩ := scale_bounds k hk
  have hs : 0 < scale k := by linarith
  refine ⟨hv,hs,?_⟩
  apply (div_lt_div_iff₀ (by linarith) hs).mpr
  linarith

private lemma window_bridge (n l : ℕ) (hn : 36 ≤ n) (hl : n ≤ l) (u v : ℤ)
    (hu : u = 2*(l:ℤ)+1) (hv : v = 2*(n:ℤ)-1) :
    (0 < Z n l ∧ Z n l ≤ 1 → |offset u v| ≤ 3) ∧
    (|offset u v| ≤ 3 → |Z n l-offset u v/2| < 4/(v:ℝ)) := by
  rw [hu,hv]
  unfold offset
  push_cast
  exact harmonic_bridge n l hn hl

private lemma signs {z w S t : ℝ} (hs : 0 < S)
    (hw : |z-w/2| < 1/S) (ht : 1 ≤ t) :
    (0 < z → w = -(2*t/S) → False) ∧
    (z ≤ 1 → w = 2*t/S → S+1 < t → False) ∧
    (w = 2*t/S → t+1 ≤ S → 0 < z ∧ z ≤ 1) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hw
  have hlo := div_le_div_of_nonneg_right ht hs.le
  refine ⟨?_,?_,?_⟩
  · intro hz h
    rw [h,mul_div_assoc] at hb
    linarith
  · intro hz h he
    rw [h,mul_div_assoc] at ha
    have hc := div_lt_div_of_pos_right he hs
    rw [add_div, div_self hs.ne'] at hc
    linarith
  · intro h he
    rw [h,mul_div_assoc] at ha hb
    have hc := div_le_div_of_nonneg_right he hs.le
    rw [add_div, div_self hs.ne'] at hc
    constructor <;> linarith

/-- The exact parametrization, including the smallest eligible n. -/
theorem triangular_window (n l : ℕ) (hn : 2 ≤ n) (hl : n ≤ l) :
    0 < Z n l ∧ Z n l ≤ 1 ↔
      ∃ i j : ℕ, 1 ≤ j ∧ tri i ≤ j ∧
        2*(l:ℤ)+1 = mult i * (col (2*j)).p ∧
        2*(n:ℤ)-1 = mult i * (col (2*j)).q := by
  constructor
  · intro hz
    have hn' := window_start n l hn hz
    have hb := window_bridge n l hn' hl _ _ rfl rfl
    have hw := hb.1 hz
    obtain ⟨k,hk,d,hd,ho,hu,hv⟩ := column_only _ _ (by omega) (by omega) (by omega) hw
    obtain ⟨_,hs,he⟩ := column_large k hk d hd
    have hh := hb.2 hw
    rw [hu,hv,single_offset] at hh
    have ht : (1:ℝ) ≤ (d:ℝ)^2 := by
      have : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
      nlinarith
    have h := signs hs (hh.trans he) ht
    have hsg : sg k = 1 := by
      rcases sg_cases k with e|e
      · exact e
      · exact (h.1 hz.1 (by simp [e])).elim
    obtain ⟨j,rfl⟩ := (sg_pos_iff k).mp hsg
    let i := (d.toNat-1)/2
    have hi : d = mult i := by unfold mult i; omega
    refine ⟨i,j,by omega,?_,by rw [← hi]; exact hu,by rw [← hi]; exact hv⟩
    by_contra! hh'
    apply h.2.1 hz.2 (by simp [hsg])
    have hint : X (2*j)+3 ≤ d^2 := by rw [hi,mult_sq]; unfold X; omega
    have hreal : (X (2*j):ℝ)+3 ≤ (d:ℝ)^2 := by exact_mod_cast hint
    linarith [(scale_bounds (2*j) hk).2.2.2]
  · rintro ⟨i,j,hj,hi,hu,hv⟩
    have hk : 2 ≤ 2*j := by omega
    have hd : 0 < mult i := by unfold mult; omega
    obtain ⟨hq,hs,he⟩ := column_large _ hk _ hd
    have hb := window_bridge n l (by omega) hl _ _ hu.symm hv.symm
    rw [single_offset,sg_even, Int.cast_one, one_mul] at hb
    obtain ⟨hpos,_,hs',_⟩ := scale_bounds (2*j) hk
    have ht : (1:ℝ) ≤ (mult i:ℝ)^2 := by
      have : (1:ℝ) ≤ (mult i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ mult i by omega)
      nlinarith
    have h₁ : mult i^2+1 ≤ X (2*j) := by rw [mult_sq]; unfold X; omega
    have h₂ : (mult i:ℝ)^2+1 ≤ (X (2*j):ℝ) := by exact_mod_cast h₁
    have h₃ : (mult i:ℝ)^2+1 ≤ scale (2*j) := by linarith
    have h₄ : |2*(mult i:ℝ)^2/scale (2*j)| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ hs).mpr (by linarith)
    exact (signs hs ((hb.2 h₄).trans he) ht).2.2 rfl h₃

end
end HarmonicWindow
