import Mathlib

/- A bounded trial division test for the finite Robin certificate.
Alexander Richard Towell with Shannon (Codex, GPT-6).
Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The decision predicate and proof below also occur in the H1 solution.
-/

namespace LagariasTrial

/-- One trial division test for the part of the certificate above 316.
Every composite up to 100000 has a nontrivial divisor at most 316. -/
def trialProduct : ℕ := 2056410584625275766114028688447474898050031704140968880610463735137473228595357640756197482760266023554168997586263919592886961249203349409557483536185374089092162349203260295131995580244836442680530520584901224764154954784360196586343451176126732634017946352199073308615878945685598982935022304287390316815402451985028639469728043315654079013700475646408464715509484032392283497998462422163717482998384498259564343998428185026720745307477933434532173854771549240804120160837896163757248489877840750268102837798901571619347642477742032446259650901942078749554461423850941631692800000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
theorem trialProduct_eq : trialProduct = Nat.factorial 316 := by
  decide +kernel

def RobinPrimeTrial (n : Nat) : Prop :=
  if n ≤ 316 then Nat.Prime n else Nat.gcd n trialProduct = 1

instance (n : Nat) : Decidable (RobinPrimeTrial n) := by
  unfold RobinPrimeTrial
  split <;> infer_instance

theorem robinPrimeTrial_iff {n : Nat} (hn : n ≤ 100000) :
    RobinPrimeTrial n ↔ Nat.Prime n := by
  unfold RobinPrimeTrial
  split
  · exact Iff.rfl
  · rename_i hnLarge
    rw [trialProduct_eq]
    constructor
    · intro hg
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, ?_⟩
      intro d hd hdroot hdvd
      have hs : Nat.sqrt n < 317 := Nat.sqrt_lt.mpr (by omega)
      have ht : d ∣ Nat.factorial 316 := Nat.dvd_factorial (by omega) (by omega)
      have h := Nat.dvd_gcd hdvd ht
      rw [hg] at h
      have := Nat.eq_one_of_dvd_one h
      omega
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun h => hnLarge (hp.dvd_factorial.mp h))

-- Include both sides of the cutoff, a large square and a prime near 100000.
example : ¬ RobinPrimeTrial 316 ∧ RobinPrimeTrial 317 ∧
    ¬ RobinPrimeTrial (313^2) ∧ RobinPrimeTrial 99991 ∧
    ¬ RobinPrimeTrial 100000 := by
  decide +kernel

#print axioms robinPrimeTrial_iff

end LagariasTrial
