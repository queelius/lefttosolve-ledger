import OMAReductions.R_oeis_a336744_R1

open OMA.S_oeis_a336744

namespace OMA.Proof_oeis_a336744_R1_H1

private lemma ssq_zero (b : ℕ) : Ssq b 0 = 0 := by
  simp [Ssq]

private lemma ssq_rec {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) :
    Ssq b m = (m % b) ^ 2 + Ssq b (m / b) := by
  unfold Ssq
  rw [Nat.digits_def' (by omega) hm]
  simp

private lemma ssq_pos {b : ℕ} (hb : 2 ≤ b) : ∀ m : ℕ, 1 ≤ m → 1 ≤ Ssq b m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rw [ssq_rec hb (by omega)]
    by_cases hmod : m % b = 0
    · have hdiv : 1 ≤ m / b := by
        have h1 : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
        by_contra h0
        have hz : m / b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hz, mul_zero, hmod, add_zero] at h1
        omega
      have hlt : m / b < m := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (m / b) hlt hdiv
      omega
    · have hpos : 1 ≤ m % b := by omega
      have hsq : 1 ≤ (m % b) ^ 2 := by nlinarith
      omega

private lemma ssq_two_le : ∀ m : ℕ, Ssq 2 m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Ssq]
    · rw [ssq_rec (by omega) (Nat.pos_of_ne_zero hm0)]
      have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      have hih := ih (m / 2) hlt
      have hmod : m % 2 < 2 := Nat.mod_lt m (by omega)
      have hsq : (m % 2) ^ 2 = m % 2 := by
        interval_cases (m % 2) <;> rfl
      rw [hsq]
      omega

private lemma ssq_two_lt {m : ℕ} (hm : 2 ≤ m) : Ssq 2 m < m := by
  rw [ssq_rec (by omega) (by omega)]
  have hih := ssq_two_le (m / 2)
  have hmod : m % 2 < 2 := Nat.mod_lt m (by omega)
  have hsq : (m % 2) ^ 2 = m % 2 := by
    interval_cases (m % 2) <;> rfl
  rw [hsq]
  omega

private lemma reach_two : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq 2)^[t] m = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · have hlt : Ssq 2 m < m := ssq_two_lt (by omega)
      have hpos : 1 ≤ Ssq 2 m := ssq_pos (by omega) m hm
      obtain ⟨t, ht⟩ := ih (Ssq 2 m) hlt hpos
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

private lemma ssq_four_small : ∀ m : Fin 25, Ssq 4 m.1 ≤ 12 + m.1 / 2 := by
  decide

private lemma ssq_four_bound : ∀ m : ℕ, Ssq 4 m ≤ 12 + m / 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hsmall : m < 25
    · exact ssq_four_small ⟨m, hsmall⟩
    · rw [ssq_rec (by omega) (by omega)]
      have hlt : m / 4 < m := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (m / 4) hlt
      have hmod : m % 4 < 4 := Nat.mod_lt m (by omega)
      have hsq : (m % 4) ^ 2 ≤ 9 := by
        interval_cases (m % 4) <;> decide
      omega

private lemma reach_four_small :
    ∀ m : Fin 25, 1 ≤ m.1 → ∃ t : Fin 7, (Ssq 4)^[t.1] m.1 = 1 := by
  decide

private lemma reach_four : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq 4)^[t] m = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hsmall : m < 25
    · obtain ⟨t, ht⟩ := reach_four_small ⟨m, hsmall⟩ hm
      exact ⟨t.1, ht⟩
    · have hbd : Ssq 4 m ≤ 12 + m / 2 := ssq_four_bound m
      have hlt : Ssq 4 m < m := by omega
      have hpos : 1 ≤ Ssq 4 m := ssq_pos (by omega) m hm
      obtain ⟨t, ht⟩ := ih (Ssq 4 m) hlt hpos
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

end OMA.Proof_oeis_a336744_R1_H1

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := by
  intro b hb
  rcases hb with rfl | rfl
  · exact ⟨by decide, OMA.Proof_oeis_a336744_R1_H1.reach_two⟩
  · exact ⟨by decide, OMA.Proof_oeis_a336744_R1_H1.reach_four⟩
