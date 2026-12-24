import ERootGaps

open Lean HarmonicWindow in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``harmonic_bridge_centered, ``harmonic_bridge, ``triangular_window,
      ``square_bands, ``scale_tight, ``column_cutoff, ``harmonic_gap, ``root_gap] do
    let deps ← Lean.collectAxioms name
    unless deps.all (permitted.contains ·) do
      throwError "unexpected dependencies of {name}: {deps}"
    logInfo m!"checked {name} with {deps}"
