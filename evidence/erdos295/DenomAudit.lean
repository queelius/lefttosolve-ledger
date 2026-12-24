import EDenominators

open Lean HarmonicWindow in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``sum_inv_le_Ico, ``sum_inv_le_block, ``large_denominators_le,
      ``first_length_denom_lt, ``second_length_denom_lt, ``large_denominators_sqrt_le] do
    let deps ← Lean.collectAxioms name
    unless deps.all (permitted.contains ·) do
      throwError "unexpected dependencies of {name}: {deps}"
    logInfo m!"checked {name} with {deps}"
