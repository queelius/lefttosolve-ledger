#!/usr/bin/env python3
"""Assemble standalone proofs/oeis-a282175.R1.H3.R1.H1.lean under 512 KiB."""
import pathlib
import re

WORK = pathlib.Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/a282175/work")
BV = WORK / "BVCore.lean"
H1 = WORK / "H1Dev.lean"
OUT = WORK / "proofs" / "oeis-a282175.R1.H3.R1.H1.lean"

bv_text = BV.read_text(encoding="utf-8")
h1_text = H1.read_text(encoding="utf-8")

def strip_imports(s: str) -> str:
    return "\n".join(l for l in s.splitlines() if not l.startswith("import "))

bv_body = strip_imports(bv_text)
h1_body = strip_imports(h1_text)

# Strip pure single-line `--` comments (preserve docstrings/code)
def strip_line_comments(s: str) -> str:
    out = []
    for l in s.splitlines():
        if l.lstrip().startswith("--"):
            continue
        out.append(l.rstrip())
    return "\n".join(out)

bv_body = strip_line_comments(bv_body)
h1_body = strip_line_comments(h1_body)

# Merge consecutive `end X` followed by optional blank lines and `namespace X`
def merge_same_namespaces(s: str) -> str:
    pat = re.compile(r"\nend ([A-Za-z0-9_.]+)\n(?:\s*\n)*namespace \1\n")
    prev = None
    while prev != s:
        prev = s
        s = pat.sub("\n", s)
    return s

bv_body = merge_same_namespaces(bv_body)

# Token-boundary renames of purely internal identifiers (none of these exist in Mathlib!)
RENAMES = [
    ("R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1", "R_E687"),
    ("Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_case1Proof", "e687_c1"),
    ("Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case2Proof", "e687_c2"),
    ("R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1", "R_EHBV1"),
    ("R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1", "R_EHBV"),
    ("ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case1Proof", "ehbv_h1_c1"),
    ("ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case2Proof", "ehbv_h1_c2"),
    ("ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case1Proof", "ehbv_c1"),
    ("ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case2Proof", "ehbv_c2"),
    ("OMACombCase1", "C1"),
    ("OMACombCase2", "C2"),
    ("OMAA282175H1", "H1M"),
    ("BombieriVinogradov", "BV"),
    ("WeightedBombieriVinogradov", "WBV"),
    ("PrimeCountingConversion", "PCC"),
    ("RealAnalysis", "RA"),
    ("LargeSieve", "LS"),
    ("maximalWeightedDiscrepancy", "mWD"),
    ("primitiveConductorMean", "pCM"),
    ("averageWeightedDiscrepancy", "aWD"),
    ("psiProgression", "psiP"),
    ("psiGlobal", "psiG"),
    ("centeredPsiCoefficient", "cPC"),
    ("primitiveCharacters", "pCh"),
    ("primitiveMaximalCharacterSum", "pMCS"),
    ("maximalCharacterSum", "mCS"),
    ("conductor_log_envelopes", "cLE"),
    ("conductor_log_range", "cLR"),
    ("sum_Ioc_div_le_of_scaled_quadratic_partial_sums", "sIocSQ"),
    ("sum_Ioc_div_le_of_quadratic_partial_sums", "sIocQ"),
    ("sum_quadratic_div_reciprocal_kernel_le", "sQDRK"),
    ("quadratic_div_reciprocal_kernel_le", "qDRK"),
    ("quadratic_div_boundary_le", "qDB"),
    ("polylog_floor_cutoff_bounds", "pFCB"),
    ("eventually_log_rpow_le_rpow", "eLRP"),
    ("exists_bounded_half_power_gap", "eBHPG"),
    ("sum_reciprocal_product_Ico_le", "sRPIL"),
    ("sum_reciprocal_product_Ico", "sRPI"),
    ("sum_one_div_Icc_le_one_add_log", "s1dLog"),
    ("sum_one_div_add_one_Ico_le", "s1d1Ico"),
    ("sum_Ioc_mul_eq_abel", "sIocMA"),
    ("sum_Ioc_div_eq_abel", "sIocDA"),
    ("sum_Icc_div_log_eq_abel", "sIccDLA"),
    ("abs_sum_Icc_div_log_le", "aSIccDL"),
    ("abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive", "aPsiMP"),
    ("abs_psiProgression_sub_psiGlobal_div_totient_le_primitive", "aPsiP"),
    ("abs_psiProgression_sub_psiGlobal_div_totient_le", "aPsi"),
    ("maximalWeightedDiscrepancy_le_primitive", "mWD_p"),
    ("averageWeightedDiscrepancy_le_primitiveConductorMean", "aWD_pCM"),
    ("abs_sum_centeredPsiCoefficient_le_maximal", "aScPC_m"),
    ("sum_centeredPsiCoefficient", "scPC"),
    ("norm_totient_mul_residue_sub_sum_le", "nTMRes"),
    ("totient_mul_residue_eq_nonprincipal_add_principal", "tMResNP"),
    ("sum_characters_weighted_eq_totient_mul_residue", "sCW_tMR"),
    ("principal_natCast_eq_indicator", "pNC_ind"),
    ("sum_sub_principal_eq_sum_filter", "sSP_sf"),
    ("norm_psiGlobal_sub_principal_le_log_mul_log", "nPsiSP"),
    ("sum_Icc_le_sum_Icc_add_sum_Ioc", "sIccAdd"),
    ("mul_sub_reciprocal_eq_div_mul", "mSubRec"),
    ("log_mul_nat_nonneg", "lmn_nn"),
    ("log_mul_nat_pow_le", "lmnp_le"),
    ("two_mul_div_le_of_half_le", "tmd_h"),
    ("floor_half_bounds", "fhb"),
    ("log_reciprocal_difference_nonneg", "lrd_nn"),
    ("sum_log_reciprocal_differences", "slrd"),
    ("ofReal_psiGlobal", "oR_psiG"),
    ("ofReal_psiProgression", "oR_psiP"),
    ("abs_sub_div_le_of_abs_mul_sub_le", "asdl_ams"),
    ("sum_div_add_error_div_le_sum_div_add_error", "sdaed"),
    ("e2_pointwise_bound", "e2_pt"),
    ("e2_small_d_bound", "e2_sd"),
    ("e2_large_d_bound", "e2_ld"),
    ("e2_p1_corr_bound", "e2_p1c"),
    ("e2_prim_shell_sum_eq", "e2_psh"),
    ("e2_char_induction_eq", "e2_cind"),
    ("complex_prime_sum_of_mangoldt", "cps_m"),
    ("prim_mean_half", "pm_h"),
    ("prime_bv_proof", "pbv_p"),
    ("e2_bv_proof", "e2bv_p"),
    ("sum_mul_eq_abel", "sMEA"),
    ("psi_sub_theta_nonneg", "pst_nn"),
    ("V_u_le_card", "Vu_lc"),
    ("e2_count_eq_sum_primes", "e2_csp"),
    ("e2_coprime_count_eq_sum_primes", "e2_ccsp"),
    ("log_pow_div_rpow_tendsto_zero", "lpdr_tz"),
    ("dyadic_shell_bounds", "dsb"),
    ("dyadic_cover_Ioc", "dci"),
    ("card_primes_in_shell_le", "cpisl"),
    ("h_exact_low", "hel"),
    ("hM_lam_pt", "hMlp"),
    ("hM_lam_sum", "hMls"),
    ("hcop_prime", "hcp"),
    ("hcard_pi", "hcpi"),
    ("hshell_sub", "hss"),
    ("hMj_le_S", "hMS"),
    ("hNj_pow", "hNp"),
    ("hL_val_nn", "hLn"),
    ("hG_sh_nn", "hGn"),
    ("hsum_rhs", "hsr"),
    ("hE_sh_eq", "hEs"),
    ("hlogX_ge", "hlXg"),
    ("hXpos", "hXp"),
    ("hLpos", "hLp"),
    ("hQ_le", "hQl"),
    ("hR0_le", "hRl"),
    ("hlog_pos", "hlp"),
    ("hchi_prim", "hcp1"),
    ("hcond_dvd", "hcd"),
]

# Also remove block comments `/- ... -/` inside BVCore (keeping our attribution header!)
def strip_block_comments(s: str) -> str:
    return re.sub(r"/-.*?-\/", "", s, flags=re.DOTALL)

bv_body = strip_block_comments(bv_body)
h1_body = strip_block_comments(h1_body)

combined = bv_body + "\n\n" + h1_body
for old, new in RENAMES:
    combined = re.sub(rf"\b{re.escape(old)}\b", new, combined)

# Remove only truly dead ehbv_c1
combined = re.sub(r"theorem ehbv_c1 :.*?\n  OMA\.R_EHBV1\.main[^\n]*\n", "", combined)

# Merge namespaces again after stripping comments
combined = merge_same_namespaces(combined)

# Drop all blank lines and strip trailing spaces
compact = [l.rstrip() for l in combined.splitlines() if l.strip()]

header = """import OMAReductions.R_oeis_a282175_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a282175_R1_H3_R1.H1`: level-1/2 maximal Bombieri-Vinogradov
for primes and E2(Y, S) numbers.

Upstream Apache-2.0 credits:
- Bombieri-Vinogradov infrastructure (`BV`, `V`, `C1`, `C2`) from
  `lefttosolve2/open-math-agents` (`proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.lean`),
  incorporating `kimihiro64/bombieri-vinogradov-lean` by Jonas Whidden (@kimihiro64)
  and Lean 4.33.1 adaptations on LTS Wiki.
- E2(Y, S) level-1/2 maximal Bombieri-Vinogradov reduction (`H1M`) by @queelius.
-/
"""

footer = """
theorem OMA.solution : OMA.R_oeis_a282175_R1_H3_R1.H1 := H1M.H1_holds
"""

final = header + "\n".join(compact) + footer
assert '"' not in final, f"Found double quote in output! Count={final.count(chr(34))}"

OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text(final, encoding="utf-8")
sz = len(final.encode("utf-8"))
print(f"Wrote {OUT}: {sz} bytes ({sz/1024:.1f} KiB), limit 524288 bytes ({524288 - sz} bytes spare)")
