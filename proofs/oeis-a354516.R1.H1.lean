import OMAReductions.R_oeis_a354516_R1

open OMA.S_oeis_a354516

namespace OMA.Proof_oeis_a354516_R1_H1

private lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  unfold gpf
  rw [hp.primeFactors]
  simp

private lemma gpf_mem_primeFactors {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup m.primeFactors hne id
  change m.primeFactors.sup id ∈ m.primeFactors
  rw [hp_eq]
  exact hp_mem

private lemma numSol_zero : numSol 0 = ⊤ := by
  unfold numSol
  apply Set.Infinite.encard_eq
  refine Nat.infinite_setOfPred_prime.mono ?_
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hg : gpf p = p := gpf_prime hp
  exact ⟨hp2, by rw [hg]; simp⟩

private lemma numSol_pos {k : ℕ} (_hk : k ≠ 0) :
    numSol k = {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p}.encard := by
  unfold numSol
  have himg :
      (fun p : ℕ => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} =
      {m : ℕ | 2 ≤ m ∧ m - gpf m = k} := by
    ext m
    constructor
    · rintro ⟨p, ⟨hp, _, hg⟩, rfl⟩
      dsimp only
      exact ⟨by have := hp.two_le; omega, by rw [hg]; omega⟩
    · rintro ⟨hm2, hsub⟩
      have hmem : gpf m ∈ m.primeFactors := gpf_mem_primeFactors hm2
      have hp : (gpf m).Prime := Nat.prime_of_mem_primeFactors hmem
      have hdvd_m : gpf m ∣ m := Nat.dvd_of_mem_primeFactors hmem
      have hle : gpf m ≤ m := Nat.le_of_dvd (by omega) hdvd_m
      have hm_eq : k + gpf m = m := by omega
      have hdvd_k : gpf m ∣ k := by
        have hdvd_m' : gpf m ∣ k + gpf m := hm_eq.symm ▸ hdvd_m
        exact (Nat.dvd_add_left (dvd_refl (gpf m))).mp hdvd_m'
      exact ⟨gpf m, ⟨hp, hdvd_k, by rw [hm_eq]⟩, hm_eq⟩
  rw [← himg]
  exact (add_right_injective k).encard_image _

end OMA.Proof_oeis_a354516_R1_H1

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp [OMA.Proof_oeis_a354516_R1_H1.numSol_zero]
  · simp [hk, OMA.Proof_oeis_a354516_R1_H1.numSol_pos hk]
