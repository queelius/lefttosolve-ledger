import Integral
import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-! Compare with the exact predicate in the pinned Formal Conjectures problem. -/

namespace AMMSidon
open Finset Real Asymptotics Filter Arxiv.«2607.05739»

/-- Check the count against the predicate in the pinned Formal Conjectures file. -/
theorem upstream_sqrt :
    (fun N : ℕ => (((Icc 5 N).filter IsIntegerValue).card : ℝ)) =O[atTop]
      (fun N : ℕ => √(log (N:ℝ))) := by
  exact integral_count_isBigO

#print axioms upstream_sqrt

end AMMSidon
