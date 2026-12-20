import EExamples

/-! Check the dependencies of the main theorems. All modules import Mathlib only
    through the moment and midpoint files. -/

open Lean HarmonicWindow in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``moment_pos, ``moment_step, ``sign_identity, ``scale_bounds,
      ``column_only, ``HarmonicWindow.midpoint, ``harmonic_bridge, ``window_start,
      ``triangular_window, ``index_unique, ``unique_end, ``sum_width, ``hits_eq,
      ``hits_count, ``starts_count, ``certified_count, ``first_jump, ``googol_count,
      ``thousand_count, ``ten_thousand_count, ``hundred_thousand_count] do
    let deps ← Lean.collectAxioms name
    unless deps.all (permitted.contains ·) do
      throwError "unexpected dependencies of {name}: {deps}"
    logInfo m!"checked {name} with {deps}"
