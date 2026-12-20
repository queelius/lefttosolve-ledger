/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The ten-billionth exceptional Bobo number in recurrence notation.
-/
import BSelect

namespace HarmonicWindow

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem ten_billionth :
    let n := position 8312478 508
    2*(n:ℤ)-1 = 1017*(col 16624956).q ∧
    exceptional n ∧ (rareStarts n).ncard = 10000000000 := by
  have h := position_rank 8312478 508 (by decide) (by decide)
    ((firstColumn_iff 508 8312478 (by decide)).mp (by decide +kernel))
  refine ⟨pos_code _ _ (by decide), h.1, h.2.trans ?_⟩
  decide +kernel

end HarmonicWindow
