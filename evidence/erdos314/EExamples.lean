/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Only adjacent columns are required to certify a cutoff.
-/
import ECount

namespace HarmonicWindow

theorem last_eq {N J : ℕ} (hn : 1 ≤ N)
    (hl : (col (2*J)).q ≤ 2*(N:ℤ)-1)
    (hu : 2*(N:ℤ)-1 < (col (2*(J+1))).q) : last N = J := by
  have a := (last_iff N J hn).mpr hl
  have b : ¬J+1 ≤ last N := fun h => hu.not_ge ((last_iff N (J+1) hn).mp h)
  omega

theorem certified_count {N J : ℕ} (hn : 1 ≤ N)
    (hl : (col (2*J)).q ≤ 2*(N:ℤ)-1)
    (hu : 2*(N:ℤ)-1 < (col (2*(J+1))).q) :
    (hits N).ncard =
      let m := width (J-1)
      if J = 0 then 0 else J*m-(m-1)*m*(m+1)/6-1 + partialWidth N J := by
  rw [hits_count _ hn, count, last_eq hn hl hu]

theorem first_jump :
    (hits 35).ncard = 0 ∧ (hits 36).ncard = 1 ∧
    (hits 106).ncard = 1 ∧ (hits 107).ncard = 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [certified_count (J:=0) (by decide) (by decide) (by decide)]
    rfl
  all_goals
    rw [certified_count (J:=1) (by decide) (by decide) (by decide)]
    decide +kernel

set_option maxRecDepth 8192 in
theorem googol_count : (hits (10^100)).ncard = 126 := by
  rw [certified_count (J:=26) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
theorem thousand_count : (hits (10^1000)).ncard = 2336 := by
  rw [certified_count (J:=182) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem ten_thousand_count : (hits (10^10000)).ncard = 48600 := by
  rw [certified_count (J:=1384) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 131072
set_option maxHeartbeats 20000000
theorem hundred_thousand_count : (hits (10^100000)).ncard = 1099321 := by
  rw [certified_count (J:=11077) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
end HarmonicWindow
