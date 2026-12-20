import BTenBillion

/-! Reject any dependency outside the three standard Lean axioms. -/
open Lean HarmonicWindow in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``strong_midpoint, ``cantrell_scalar, ``cantrell_bridge, ``endpoint_bounds,
      ``endpoint_spec, ``failure_window, ``column_cutoff, ``scale_tight, ``square_bands,
      ``firstColumn_iff, ``separate_square, ``finite_sides, ``cantrell_finite,
      ``cantrell_initial, ``first_crossing, ``ordinary_rule, ``exceptional_offset,
      ``close_window, ``exceptional_window, ``exceptional_rule, ``count_complete,
      ``all_complete, ``exceptional_long, ``exceptional_decimal,
      ``position_rank, ``ten_billionth] do
    let deps ← Lean.collectAxioms name
    unless deps.all (permitted.contains ·) do
      throwError "unexpected dependencies of {name}: {deps}"
    logInfo m!"checked {name} with {deps}"
