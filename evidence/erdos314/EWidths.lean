/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Count the completed columns in the other order, then sum triangular numbers.
-/
import EIndex

namespace HarmonicWindow
open Finset

theorem sum_tri (m : ℕ) : ∑ i ∈ range m, tri i = (m-1)*m*(m+1)/6 := by
  have h : (m-1)*m*(m+1) = (∑ i ∈ range m, tri i)*6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.succ_sub_one]
      cases m with
      | zero => decide
      | succ n =>
        rw [Nat.succ_sub_one] at ih
        nlinarith only [ih,tri_twice (n+1)]
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 6)]

private lemma count_width (m j : ℕ) (hj : width j ≤ m) :
    (∑ i ∈ range m, if tri i ≤ j then (1:ℕ) else 0) = width j := by
  have h : (range m).filter (fun i => tri i ≤ j) = range (width j) := by
    ext i
    simp only [mem_filter,mem_range,← width_iff]
    omega
  rw [sum_boole,h,card_range,Nat.cast_id]

private lemma count_tri (J i : ℕ) (hi : tri i ≤ J) :
    (∑ j ∈ range J, if tri i ≤ j then (1:ℕ) else 0) + tri i = J := by
  have h : (range J).filter (fun j => tri i ≤ j) = Ico (tri i) J := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    tauto
  rw [sum_boole,h,Nat.card_Ico,Nat.cast_id]
  omega

theorem sum_width (J : ℕ) (hJ : 1 ≤ J) :
    let m := width (J-1)
    (∑ j ∈ Ico 1 J, width j) = J*m - (m-1)*m*(m+1)/6 - 1 := by
  let m := width (J-1)
  have small : ∀ j ∈ range J, width j ≤ m := by
    intro j hj
    have hj' := mem_range.mp hj
    by_contra! h
    have ht := (width_iff m j).mp h
    have hx : m < m := (width_iff m (J-1)).mpr (by omega)
    omega
  have h : (∑ j ∈ range J, width j) + (∑ i ∈ range m, tri i) = J*m := by
    calc
      _ = (∑ j ∈ range J, ∑ i ∈ range m, if tri i ≤ j then (1:ℕ) else 0) +
            (∑ i ∈ range m, tri i) := by
        congr 1
        exact sum_congr rfl fun j hj => (count_width m j (small j hj)).symm
      _ = ∑ _i ∈ range m, J := by
        rw [sum_comm, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have ht := (width_iff i (J-1)).mp (mem_range.mp hi)
        exact count_tri J i (by omega)
      _ = _ := by simp [mul_comm]
  have r : range J = insert 0 (Ico 1 J) := by
    ext j
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  rw [r,sum_insert (by simp),show width 0 = 1 by decide,sum_tri] at h
  change _ = J*m - (m-1)*m*(m+1)/6 - 1
  omega

end HarmonicWindow
