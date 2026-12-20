/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Two kernel-checked counts for exceptional Bobo numbers.
-/
import BCount

namespace HarmonicWindow

def completeCut (J : ℕ) := (((col (2*J+1)).q+1)/2).toNat

lemma completeCut_eq (J : ℕ) : 2*(completeCut J:ℤ)-1 = (col (2*J+1)).q := by
  have h := (col_odd (2*J+1)).2.1
  have hp := (col_growth (2*J+1)).2.1
  unfold completeCut
  omega

theorem all_complete (J : ℕ) (hJ : 2*(J+1) ≤ 17000000) :
    (rareStarts (completeCut J)).ncard = sumStarts J 2000 := by
  refine count_complete hJ (completeCut_eq J).ge ?_
  rw [completeCut_eq]
  exact q_strict (by omega)

set_option maxRecDepth 131072
set_option maxHeartbeats 20000000

theorem exceptional_long :
    (rareStarts (completeCut 8499999)).ncard = 10340288061 := by
  rw [all_complete _ (by decide +kernel)]
  decide +kernel

theorem exceptional_decimal :
    (rareStarts (10^100000)).ncard = 486543 := by
  rw [count_complete (J:=11077) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

end HarmonicWindow
