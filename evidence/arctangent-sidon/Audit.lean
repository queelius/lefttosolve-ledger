import Upstream

/-! Verify that every listed proof has precisely the standard axiom dependencies. -/

open Lean in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ArctanPole.integral_slope_height, ``ArctanPole.phase_midpoint,
      ``AMMSidon.low, ``AMMSidon.box_bound, ``AMMSidon.lattice,
      ``AMMSidon.no_rectangle, ``AMMSidon.inverse_fit, ``AMMSidon.phase_pole_fits,
      ``AMMSidon.local_sidon, ``AMMSidon.aggregate_blocks, ``AMMSidon.large_tangent_count,
      ``AMMSidon.integral_count_isBigO, ``AMMSidon.upstream_sqrt] do
    let deps ← Lean.collectAxioms name
    unless deps.all (permitted.contains ·) && permitted.all (deps.contains ·) do
      throwError "unexpected dependencies of {name}: {deps}"
    logInfo m!"checked {name} with {deps}"
