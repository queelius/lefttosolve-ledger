#!/usr/bin/env python3
"""Build clean 2-way split of H1.R1.H1 at live7 (with pruned fTab per half!):
  - reductions/<K7_H1_R1>.H1.R1.lean  (H1: -> live7, H2: live7 -> live14; both < 2000 chars, 0 extra defs!)
  - proofs/<K7_H1_R1>.H1.R1.H1.lean   (InitCert + Rounds 0..6 -> live7, pruned fTab)
  - proofs/<K7_H1_R1>.H1.R1.H2.lean   (Rounds 7..13: live7 -> live14, pruned fTab)
"""
from pathlib import Path
import re

SCRATCH = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/c199-k7")
DATA_M0 = (SCRATCH / "data_out" / "out" / "data_m_r0_13.lean").read_text(encoding="utf-8")
ORIG_H1 = (SCRATCH / "oma_tree" / "proofs" / "WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean").read_text(encoding="utf-8")

K6_RED = "WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1"
K7_R1 = K6_RED + ".H1.R1"
K7_H1_R1 = K7_R1 + ".H1.R1"
K7_H1_H1_R1 = K7_H1_R1 + ".H1.R1"

def mod_of(rid: str) -> str:
    return "OMAReductions.R_" + rid.replace(".", "_")

def ns_of(rid: str) -> str:
    return "OMA.R_" + rid.replace(".", "_")

lines = DATA_M0.splitlines()
def extract_live(k: int) -> str:
    pat = f"  | {k} => " if k < 14 else "  | _ => "
    for ln in lines:
        if ln.startswith(pat):
            return ln[len(pat):].strip()
    raise ValueError(f"liveSeeds {k} not found")

LIVE7 = extract_live(7)
LIVE14 = extract_live(14)

# Compact seed clause (< 2000 chars even with LIVE7 + LIVE14 in H2!)
def sc(live_str: str) -> str:
    return (
        "∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V), Function.Injective v → "
        "(∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) → "
        "(∀ i : Fin 5, ¬ G.Adj x (v i)) → Function.Injective w → "
        "(∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) → "
        f"∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ({live_str} : List (List ℕ)), "
        "∀ (p : Fin 7) (i : Fin 5), G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true"
    )

H1_BODY = (
    "∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], "
    "(∀ x : V, 7 ≤ (G.neighborFinset x).card) → largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 → "
    + sc(LIVE7)
)
H2_BODY = (
    "∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], "
    "(∀ x : V, 7 ≤ (G.neighborFinset x).card) → largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 → ("
    + sc(LIVE7) + ") → " + sc(LIVE14)
)
print(f"H1 len={len(H1_BODY)}, H2 len={len(H2_BODY)} (cap=2000)")
assert len(H1_BODY) <= 1995 and len(H2_BODY) <= 1995

RED_CODE = f"""import {mod_of(K7_H1_R1)}

/-!
Splitting H1.R1.H1 (missed-pentagon InitCert + Rounds 0..13 -> 12 live seeds) at live7
into two smaller sub-steps so each leaf compiles comfortably within GitHub Actions' 7 GB RAM cap:
  H1: Initial 10-tree exclusion + Rounds 0..6 reduce all missed-pentagon 7-tuples to live7.
  H2: Rounds 7..13 reduce live7 to the 12 live14 seeds.

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

-- Reduction {K7_H1_H1_R1} of step {K7_H1_R1}.H1
-- Credit: @queelius

namespace {ns_of(K7_H1_H1_R1)}

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

/-- Initial 10-tree exclusion + Rounds 0..6: every missed-pentagon 7-tuple matches a seed in live7. -/
def H1 : Prop :=
  {H1_BODY}

/-- Rounds 7..13: from live7 down to the 12 live14 seeds. -/
def H2 : Prop :=
  {H2_BODY}

theorem main : H1 → H2 → {ns_of(K7_H1_R1)}.H1 := by
  intro h1 h2 V _ _ G _ hdeg ht htf
  exact h2 G hdeg ht htf (h1 G hdeg ht htf)

end {ns_of(K7_H1_H1_R1)}
"""

# Parse original FTree from line 1 of DATA_M0 so we can prune/remap indices cleanly for each half!
ftab_line = lines[0]
assert ftab_line.startswith("private def fTab : FTree := ")
ftab_expr = ftab_line[len("private def fTab : FTree := "):].strip()

# Evaluate FTree leaves into a list indexed by i (using LSB-first binary branching of FTree.get!)
# FTree.get (.N l r) i = if i % 2 == 0 then l.get (i/2) else r.get (i/2)
def parse_ftree(s: str):
    pos = 0
    def parse():
        nonlocal pos
        while pos < len(s) and s[pos] == ' ': pos += 1
        if s.startswith("(.L ", pos):
            pos += 4
            j = s.index(")", pos)
            val = s[pos:j].strip()
            pos = j + 1
            return ("L", val)
        elif s.startswith("(.N ", pos):
            pos += 4
            l = parse()
            r = parse()
            while pos < len(s) and s[pos] == ' ': pos += 1
            assert s[pos] == ')', f"Expected ) at {pos}: {s[pos:pos+20]}"
            pos += 1
            return ("N", l, r)
        else:
            raise ValueError(f"Bad FTree at {pos}: {s[pos:pos+30]}")
    return parse()

def ftree_get(node, idx: int):
    while node[0] == "N":
        if idx % 2 == 0:
            node = node[1]
        else:
            node = node[2]
        idx //= 2
    return node[1]

def build_ftree_expr(vals: list[str]) -> str:
    if len(vals) == 0:
        return "(.L 0)"
    if len(vals) == 1:
        return f"(.L {vals[0]})"
    evens = vals[0::2]
    odds = vals[1::2]
    return f"(.N {build_ftree_expr(evens)} {build_ftree_expr(odds)})"

def split_ftab_expr(expr: str, split_depth: int = 4) -> str:
    if expr.count(".L ") <= 500:
        return f"private def fTab : FTree := {expr}\n"
    def split_node(s: str):
        assert s.startswith("(.N ") and s.endswith(")")
        body = s[4:-1]
        depth = 0
        for i, ch in enumerate(body):
            if ch == "(": depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return body[:i+1], body[i+2:]
        raise ValueError("Unbalanced")
    defs = []
    def build(s: str, d: int) -> str:
        if d == 0 or not s.startswith("(.N "):
            name = f"fTab_{len(defs)}"
            defs.append(f"private def {name} : FTree := {s}")
            return name
        l, r = split_node(s)
        return f"(.N {build(l, d - 1)} {build(r, d - 1)})"
    top = build(expr, split_depth)
    return "\n".join(defs) + f"\nprivate def fTab : FTree := {top}\n"

orig_tree = parse_ftree(ftab_expr)

def remap_cert_block(block: str):
    """Find every `.A u [i0,i1,...]` forest-index list in block, remap indices densely to 0..M-1!"""
    used = {}
    vals = []
    def repl(m):
        prefix = m.group(1)
        nums_str = m.group(2)
        if not nums_str.strip():
            return m.group(0)
        new_nums = []
        for tok in nums_str.split(","):
            idx = int(tok.strip())
            if idx not in used:
                used[idx] = len(vals)
                vals.append(ftree_get(orig_tree, idx))
            new_nums.append(str(used[idx]))
        return f"{prefix}[{','.join(new_nums)}]"
    new_block = re.sub(r'(\.A\s+\d+\s+)\[([0-9,\s]*)\]', repl, block)
    ftab_lean = split_ftab_expr(build_ftree_expr(vals), split_depth=4)
    return new_block, ftab_lean, len(vals)

# Slice ORIG_H1
idx_ftab = ORIG_H1.index("private def fTab_0 : FTree :=")
idx_liveseeds = ORIG_H1.index("private def liveSeeds : ℕ → List (List ℕ)")
idx_init = ORIG_H1.index("private def initSingCert : InitCert :=")
idx_r0_start = ORIG_H1.index("private abbrev Vr0")
idx_r7_start = ORIG_H1.index("private def roundCerts7 : List (List ℕ × Cert) :=")
idx_r0_inv = ORIG_H1.index("private lemma round0_inv")
idx_solve = ORIG_H1.index("private theorem solve_target")

prefix_with_init = ORIG_H1[:idx_ftab].replace(
    f"import {mod_of(K7_H1_R1)}",
    f"import {mod_of(K7_H1_H1_R1)}",
    1,
)
idx_vinit = prefix_with_init.index("omit [DecidableRel G.Adj] in\nprivate lemma verifyInit_sound")
prefix_no_init = prefix_with_init[:idx_vinit]

init_block = ORIG_H1[idx_init:idx_r0_start]
r0_6_raw = ORIG_H1[idx_r0_start:idx_r7_start]
r7_13_raw = ORIG_H1[idx_r7_start:idx_r0_inv]
round0_inv_block = ORIG_H1[idx_r0_inv:idx_solve]

r0_6_remapped, ftab_h1, n_f1 = remap_cert_block(r0_6_raw)
r7_13_remapped, ftab_h2, n_f2 = remap_cert_block(r7_13_raw)
print(f"Pruned fTab: H1 uses {n_f1} forests ({len(ftab_h1)}B), H2 uses {n_f2} forests ({len(ftab_h2)}B)")

# Sanity-check round-trip on first 5 remapped indices
live_0_7_lines = ["private def liveSeeds : ℕ → List (List ℕ)"] + [f"  | {k} => {extract_live(k)}" for k in range(7)] + [f"  | _ => {LIVE7}"]
LIVE_0_7_DEF = "\n".join(live_0_7_lines) + "\n\n"
H1_CHAIN = "\n".join(f"  have r{k+1} := round_step hdeg htf ht round{k}_ok r{k}" for k in range(7))

H1_CODE = (
    prefix_with_init
    + ftab_h1 + "\n"
    + LIVE_0_7_DEF
    + init_block
    + r0_6_remapped
    + round0_inv_block
    + f"""private theorem solve_target : {ns_of(K7_H1_H1_R1)}.H1 := by
  intro V _ _ G _ hdeg ht htf
  have r0 := round0_inv htf ht
{H1_CHAIN}
  exact seedClause_of_roundInv htf r7

end

end OMA

theorem OMA.solution : {ns_of(K7_H1_H1_R1)}.H1 := by
  exact OMA.solve_target
"""
)

live_7_14_lines = ["private def liveSeeds : ℕ → List (List ℕ)"] + [f"  | {k} => {extract_live(k)}" for k in range(7, 14)] + [f"  | _ => {LIVE14}"]
LIVE_7_14_DEF = "\n".join(live_7_14_lines) + "\n\n"
H2_CHAIN = "\n".join(f"  have r{k+1} := round_step hdeg htf ht round{k}_ok r{k}" for k in range(7, 14))

H2_CODE = (
    prefix_no_init
    + ftab_h2 + "\n"
    + LIVE_7_14_DEF
    + r7_13_remapped
    + f"""private theorem solve_target : {ns_of(K7_H1_H1_R1)}.H2 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 7, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r7 : RoundInv G (liveSeeds 7) := roundInv_of_seedClause htf hcan hsc
{H2_CHAIN}
  exact seedClause_of_roundInv htf r14

end

end OMA

theorem OMA.solution : {ns_of(K7_H1_H1_R1)}.H2 := by
  exact OMA.solve_target
"""
)

for p, code in [
    (SCRATCH / "oma_tree" / "reductions" / f"{K7_H1_H1_R1}.lean", RED_CODE),
    (SCRATCH / "oma_tree" / "proofs" / f"{K7_H1_H1_R1}.H1.lean", H1_CODE),
    (SCRATCH / "oma_tree" / "proofs" / f"{K7_H1_H1_R1}.H2.lean", H2_CODE),
]:
    assert '"' not in code and "sorry" not in code
    p.write_text(code, encoding="utf-8")
    print(f"WROTE {p.name}: {len(code):6d} bytes ({len(code)/1024:5.1f} KiB)")
