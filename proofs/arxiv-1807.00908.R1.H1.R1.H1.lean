import OMAReductions.R_arxiv_1807_00908_R1_H1_R1

open OMA.S_arxiv_1807_00908

private def symStep (st : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (a, b) := st
  if b % 2 = 0 then
    if a % 2 = 0 then some (a / 2, b / 2) else none
  else if a % 4 = 0 then
    if b % 4 = 1 then some (7 * a, 7 * b + 1)
    else some (7 * a, 7 * b - 1)
  else none

private theorem symStep_sound (a b a' b' : ℕ) (h : symStep (a, b) = some (a', b')) (q : ℕ) :
    f (a * q + b) = a' * q + b' := by
  unfold symStep at h
  dsimp at h
  by_cases hb2 : b % 2 = 0
  · rw [if_pos hb2] at h
    by_cases ha2 : a % 2 = 0
    · rw [if_pos ha2] at h
      cases h
      set c := a / 2
      have ha : a = 2 * c := by omega
      have hmul : a * q = 2 * (c * q) := by rw [ha, mul_assoc]
      set m := c * q
      rw [hmul]
      unfold f
      have hm1 : (2 * m + b) % 4 ≠ 1 := by omega
      have hm3 : (2 * m + b) % 4 ≠ 3 := by omega
      rw [if_neg hm1, if_neg hm3]
      omega
    · rw [if_neg ha2] at h
      cases h
  · rw [if_neg hb2] at h
    by_cases ha4 : a % 4 = 0
    · rw [if_pos ha4] at h
      set c := a / 4
      have ha : a = 4 * c := by omega
      have hmul : a * q = 4 * (c * q) := by rw [ha, mul_assoc]
      have h7 : 7 * a * q = 28 * (c * q) := by rw [ha]; ring
      set m := c * q
      by_cases hb4 : b % 4 = 1
      · rw [if_pos hb4] at h
        cases h
        rw [hmul, h7]
        unfold f
        have hm1 : (4 * m + b) % 4 = 1 := by omega
        rw [if_pos hm1]
        omega
      · rw [if_neg hb4] at h
        cases h
        rw [hmul, h7]
        unfold f
        have hm1 : (4 * m + b) % 4 ≠ 1 := by omega
        have hm3 : (4 * m + b) % 4 = 3 := by omega
        rw [if_neg hm1, if_pos hm3]
        omega
    · rw [if_neg ha4] at h
      cases h

private def dropsAux : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a0, r, a, b =>
    match symStep (a, b) with
    | none => false
    | some (a', b') =>
      if a' ≤ a0 && b' < r then true
      else dropsAux fuel a0 r a' b'

private theorem dropsAux_sound :
    ∀ (fuel a0 r a b : ℕ), dropsAux fuel a0 r a b = true →
      ∀ (q k : ℕ), f^[k] (a0 * q + r) = a * q + b →
        ∃ k' : ℕ, f^[k'] (a0 * q + r) < a0 * q + r
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | fuel + 1, a0, r, a, b, h, q, k, hk => by
    unfold dropsAux at h
    cases hs : symStep (a, b) with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨a', b'⟩
      simp only [hs] at h
      have hstep : f^[k + 1] (a0 * q + r) = a' * q + b' := by
        rw [Function.iterate_succ_apply', hk]
        exact symStep_sound a b a' b' hs q
      split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨k + 1, ?_⟩
        rw [hstep]
        have hmul : a' * q ≤ a0 * q := Nat.mul_le_mul_right q hcond.1
        omega
      · exact dropsAux_sound fuel a0 r a' b' h q (k + 1) hstep

private def targetList : List ℕ :=
  [3, 27, 99, 139, 227, 339, 355, 363, 403, 475, 483, 515, 539, 587, 651, 715, 739, 771, 795, 851, 875, 899, 915, 923, 987, 1027, 1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163]

private theorem allDrop_eq_true :
    targetList.all (fun r => dropsAux 20 8192 r 8192 r) = true := by
  decide

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hr
  have hdrop : dropsAux 20 8192 (n % 8192) 8192 (n % 8192) = true :=
    List.all_eq_true.mp allDrop_eq_true (n % 8192) hr
  have hq : 8192 * (n / 8192) + n % 8192 = n := Nat.div_add_mod n 8192
  rw [← hq]
  exact dropsAux_sound 20 8192 (n % 8192) 8192 (n % 8192) hdrop (n / 8192) 0 rfl
