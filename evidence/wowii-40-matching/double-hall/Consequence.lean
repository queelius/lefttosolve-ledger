import Matched
import Quadrangular

/-!
A path version of Gutin, Rafiey, Severini and Yeo's conjecture implies
Written on the Wall II, Conjecture 40. Both directions of the lifting
edges matter. Directions from columns to rows form the fixed matching.
No unproved assertion is imported as an axiom.

Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
-/

namespace Repeated.Quadrangular
open OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3

theorem from_paths (h : Universal @Traceable) :
    type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40 :=
  from_double_hall (of_paths h)

theorem from_cycles (h : GRSY) :
    type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40 :=
  from_double_hall (of_grsy h)

end Repeated.Quadrangular

#print axioms Repeated.Quadrangular.from_paths
#print axioms Repeated.Quadrangular.from_cycles
