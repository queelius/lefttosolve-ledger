import OMAStatements.S_mo_199031

/-!
Sharpness control for `mo-199031`:
For `n = 1`, `gProd 1 = gAlt 1` pointwise, so `total 1 (gProd 1) = total 1 (gAlt 1)`.
Thus `n = 1` satisfies the claimed identity, confirming that the refutation
(using `n = 2` and `n = 3`) is sharp.
-/

theorem mo_199031_control_n1 :
    OMA.S_mo_199031.total 1 (OMA.S_mo_199031.gProd 1) =
    OMA.S_mo_199031.total 1 (OMA.S_mo_199031.gAlt 1) := by
  congr 1
  funext s
  simp [OMA.S_mo_199031.gProd, OMA.S_mo_199031.gAlt, Finset.sum_range_succ, sub_eq_add_neg]
