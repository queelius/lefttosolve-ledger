/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Cantrell's formula on a long initial interval.
-/
import BLast
import BSeparate

namespace HarmonicWindow
open Real
noncomputable section

def covered (n : ℕ) : Prop := ∀ k : ℕ, (col k).q ≤ 2*(n:ℤ)-1 → k < 17000000

theorem covered_power {n d : ℕ} (hd : d ≤ 100000000) (hn : n ≤ 10^d) : covered n :=
  fun _ hq => column_cutoff hd hn hq

theorem finite_sides {n l i j : ℕ} (hj : 1 ≤ j) (hn : covered n)
    (hu : 2*(l:ℤ)+1 = mult i*(col (2*j)).p)
    (hv : 2*(n:ℤ)-1 = mult i*(col (2*j)).q) :
    let v := 2*(n:ℝ)-1
    let t := v*(2*(l:ℝ)+1-exp 1*v)/2
    let a := (X (2*j):ℝ)*c
    let y := (mult i:ℝ)^2
    (y < a ∧ t < c-1/(2*v^2)) ∨ (a < y ∧ c < t) := by
  have hm := V_min j i
  unfold V at hm
  have hk := hn _ (hm.trans hv.ge)
  have hl := ((col_big (2*j) (by omega)).1.trans hm).trans hv.ge
  have h : 5*(X (2*j):ℝ) ≤ 2*(n:ℝ)-1 := by
    have h' := Int.cast_le (R:=ℝ) |>.mpr hl
    push_cast at h'
    exact h'
  have ho : (2*(n:ℝ)-1)*(2*(l:ℝ)+1-exp 1*(2*(n:ℝ)-1))/2 =
      (mult i:ℝ)^2/scale (2*j) := by
    have ho := single_offset (2*j) (mult i)
    rw [← hu, ← hv, sg_even] at ho
    unfold offset at ho
    push_cast at ho
    rw [ho]
    ring
  dsimp only
  rw [ho]
  exact separate_square i j hj hk _ h

theorem cantrell_finite {n : ℕ} (ha : 2 ≤ n) (hn : covered n) :
    endpoint n = ⌊cantrell n⌋₊ := by
  by_contra he
  obtain ⟨hm,_,_,h1,h2,h3,h4⟩ := failure_window n ha he
  obtain ⟨i,j,hj,_,hu,hv⟩ := (triangular_window n _ ha hm).mp ⟨h1,h2⟩
  rcases finite_sides hj hn hu hv with h|h
  · exact (not_lt_of_ge h3.le) h.2
  · exact (not_lt_of_ge h4) h.2

theorem cantrell_initial (n : ℕ) (ha : 2 ≤ n) (hn : n ≤ 10^100000000) :
    IsGreatest {l : ℕ | (∑ j ∈ Finset.Icc n l, (j : ℝ)⁻¹) ≤ 1}
      ⌊(exp 1*(2*(n:ℝ)-1)-1)/2+(exp 1-1/exp 1)/12/(2*(n:ℝ)-1)⌋₊ := by
  have h := endpoint_spec n ha
  rw [cantrell_finite ha (covered_power le_rfl hn)] at h
  exact h

end
end HarmonicWindow
