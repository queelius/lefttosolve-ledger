"""Assemble all 8 Lean 4.33.1 leaf proof files for Conjecture 199 at connectivity k = 7.

Reuses the verified k = 6 core lemmas from ../c199-k6/build_c199_k6_lean.py with exact
k = 6 -> k = 7 parameter upgrades (delta >= 7, deg <= 8, t <= 9, 10-trees, 9-vertex
forests, 5-bit packing, FTree binary forest tables, and verifyInitDom).

Files emitted into oma_tree/proofs/:
  1. <K7>.R1.H2.lean             (dom inter=1, 90 asks)
  2. <K7>.R1.H3.lean             (dom inter=2 non-extremal, 422 asks)
  3. <K7>.R1.H4.R1.H1.lean       (dom inter=2 BIG1 mask=1765, 830 asks)
  4. <K7>.R1.H4.R1.H2.lean       (dom inter=2 BIG1 other 23 masks, 673 asks)
  5. <K7>.R1.H1.R1.H1.lean       (missed InitCert + R0..13 -> live14, 1012 asks)
  6. <K7>.R1.H1.R1.H2.lean       (missed R14..16: live14 -> live17, 624 asks)
  7. <K7>.R1.H1.R1.H3.lean       (missed R17: live17 -> live18, 1138 asks)
  8. <K7>.R1.H1.R1.H4.lean       (missed R18: live18 -> False, 932 asks)
"""
import json
from pathlib import Path

SCRATCH = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/c199-k7")
K6_BUILDER = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/c199-k6/build_c199_k6_lean.py")
DATA_DIR = SCRATCH / "data_out" / "out"
OUT_PROOFS = SCRATCH / "oma_tree" / "proofs"
OUT_PROOFS.mkdir(parents=True, exist_ok=True)

MANIFEST = json.loads((DATA_DIR / "k7_manifest.json").read_text())

K6_RED = "WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1"
K7_R1 = K6_RED + ".H1.R1"
K7_H4_R1 = K7_R1 + ".H4.R1"
K7_H1_R1 = K7_R1 + ".H1.R1"

def mod_of(rid: str) -> str:
    return "OMAReductions.R_" + rid.replace(".", "_")

def ns_of(rid: str) -> str:
    return "OMA.R_" + rid.replace(".", "_")

def fmt_seeds(ss) -> str:
    return "[" + ",".join("[" + ",".join(str(x) for x in s) + "]" for s in ss) + "]"

LIVE14 = fmt_seeds(MANIFEST["live14"])
LIVE17 = fmt_seeds(MANIFEST["live17"])
LIVE18 = fmt_seeds(MANIFEST["live18"])

# ------------------------------------------------------------------------------
# Extract verified Lean blocks directly from build_c199_k6_lean.py!
# ------------------------------------------------------------------------------
k6_src = K6_BUILDER.read_text(encoding="utf-8")
k6_hdr = k6_src.split('HEADER = r"""')[1].split('"""\n\nVALID_MASKS')[0]

def slice_between(text: str, start_marker: str, end_marker: str) -> str:
    i = text.index(start_marker)
    j = text.index(end_marker, i)
    return text[i:j]

def must_replace(text: str, old: str, new: str) -> str:
    assert old in text, f"Missing target snippet:\n{old[:200]}"
    return text.replace(old, new, 1)

def must_replace_all(text: str, old: str, new: str) -> str:
    assert old in text, f"Missing target snippet:\n{old[:200]}"
    return text.replace(old, new)

# 1. Graph base: singleton_isTree .. isTree_union_bridge (with deg_le_seven -> deg_le_eight!)
GRAPH_BASE_RAW = slice_between(
    k6_hdr,
    "private theorem singleton_isTree",
    "/- Weighted path double-count at k = 6"
)
GRAPH_BASE_K7 = "omit [Fintype V] [DecidableEq V] in\n" + GRAPH_BASE_RAW
# Drop unused induced_p2/p4 and exists_induced_c5 to save ~5 KB per file!
p_no_tri = GRAPH_BASE_K7.index("private lemma no_triangle")
p_p2 = GRAPH_BASE_K7.index("private theorem induced_p2_isTree")
GRAPH_BASE_K7 = GRAPH_BASE_K7[:p_p2] + GRAPH_BASE_K7[p_no_tri:]
p_c5 = GRAPH_BASE_K7.index("private theorem exists_induced_c5")
p_bridge = GRAPH_BASE_K7.index("/- Joining two disjoint induced trees")
GRAPH_BASE_K7 = GRAPH_BASE_K7[:p_c5] + GRAPH_BASE_K7[p_bridge:]
GRAPH_BASE_K7 = must_replace(
    GRAPH_BASE_K7,
    "private lemma deg_le_seven [DecidableRel G.Adj] (htf : G.CliqueFree 3)\n"
    "    (ht : largestInducedTreeSize G ≤ 8) (v : V) :\n"
    "    (G.neighborFinset v).card ≤ 7 := by",
    "private lemma deg_le_eight [DecidableRel G.Adj] (htf : G.CliqueFree 3)\n"
    "    (ht : largestInducedTreeSize G ≤ 9) (v : V) :\n"
    "    (G.neighborFinset v).card ≤ 8 := by",
)

# 2. Dihedral + sorting + SWAR (validMasks .. subKey_of_count_le)
DIH_BASE_RAW = slice_between(
    k6_hdr,
    "/- Dihedral action on C5 contact masks",
    "/- 44-bit packed histogram keys"
)
DIH_BASE_K7 = must_replace(
    DIH_BASE_RAW,
    "private def domMasks   : List ℕ := [2, 8, 10, 16, 18]",
    "private def dom1Masks  : List ℕ := [2, 4, 8, 10, 16, 18, 20]\n"
    "private def dom2Masks  : List ℕ := [2, 8, 10, 16, 18]",
)
DIH_LEMMAS_RAW = slice_between(
    k6_hdr,
    "private lemma pullMask_inv",
    "private lemma maskKey_eq_sum"
)
SWAR_DEFS_RAW = slice_between(
    k6_hdr,
    "/- 44-bit packed histogram keys",
    "private lemma pullMask_inv"
)
SWAR_LEMMAS_RAW = slice_between(
    k6_hdr,
    "private lemma maskKey_eq_sum",
    "/- Finite labelled graphs, trees, forests"
)
SWAR_LEMMAS_K7 = must_replace(
    SWAR_LEMMAS_RAW,
    "(hle : ∀ m ∈ validMasks, a.count m ≤ b.count m) (hblen : b.length ≤ 6) :",
    "(hle : ∀ m ∈ validMasks, a.count m ≤ b.count m) (hblen : b.length ≤ 7) :",
)
SWAR_LEMMAS_K7 = must_replace(
    SWAR_LEMMAS_K7,
    "have h2 : b.count (validMasks.getD i 0) ≤ 6 := (List.count_le_length).trans hblen",
    "have h2 : b.count (validMasks.getD i 0) ≤ 7 := (List.count_le_length).trans hblen",
)

# 3. Verifier defs + soundness proofs (upgraded to k = 7: 5-bit packing, 9-forests, 10-trees, FTree, <= 8!)
VERIFIER_RAW = slice_between(
    k6_hdr,
    "/- Finite labelled graphs, trees, forests",
    "/- Initial seed constructors, prefix-tree soundness"
)

def upgrade_verifier_k7(raw: str) -> str:
    t = raw
    # 5-bit unpack5
    t = must_replace(
        t,
        "private def unpack : ℕ → ℕ → List ℕ\n"
        "  | 0, _ => []\n"
        "  | d + 1, w => (w % 16) :: unpack d (w / 16)\n\n"
        "private lemma length_unpack (d w : ℕ) : (unpack d w).length = d := by\n"
        "  induction d generalizing w with\n"
        "  | zero => rfl\n"
        "  | succ d ih => simp [unpack, ih]",
        "private def unpack5 : ℕ → ℕ → List ℕ\n"
        "  | 0, _ => []\n"
        "  | d + 1, w => (w % 32) :: unpack5 d (w / 32)\n\n"
        "private lemma length_unpack5 (d w : ℕ) : (unpack5 d w).length = d := by\n"
        "  induction d generalizing w with\n"
        "  | zero => rfl\n"
        "  | succ d ih => simp [unpack5, ih]",
    )
    # unpackForest9 (45 bits = 35184372088832 = 2^45)
    t = must_replace(
        t,
        "private def unpackForest (code : ℕ) : List (List ℕ) :=\n"
        "  splitByMask (code / 2 ^ 32) 0 (unpack 8 (code % 2 ^ 32)) []",
        "private def unpackForest9 (code : ℕ) : List (List ℕ) :=\n"
        "  splitByMask (code / 35184372088832) 0 (unpack5 9 (code % 35184372088832)) []",
    )
    t = must_replace(
        t,
        "private lemma length_flatten_unpackForest (code : ℕ) :\n"
        "    (unpackForest code).flatten.length = 8 := by\n"
        "  unfold unpackForest\n"
        "  rw [flatten_splitByMask, length_unpack]\n"
        "  rfl",
        "private lemma length_flatten_unpackForest9 (code : ℕ) :\n"
        "    (unpackForest9 code).flatten.length = 9 := by\n"
        "  unfold unpackForest9\n"
        "  rw [flatten_splitByMask, length_unpack5]\n"
        "  rfl",
    )
    # masksFast & forbMaskFast: degree cap 7 -> 8
    t = must_replace(
        t,
        "if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []",
        "if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []",
    )
    t = must_replace(
        t,
        "if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then",
        "if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then",
    )
    t = must_replace(
        t,
        "if Nat.ble 7 (popCountAux n (nbs.getD i 0) 0) || nu.testBit i then acc ||| 2 ^ i else acc) 0",
        "if Nat.ble 8 (popCountAux n (nbs.getD i 0) 0) || nu.testBit i then acc ||| 2 ^ i else acc) 0",
    )
    # checkMissFast: 5-bit packing + nbs.length <= 7 / == 8
    t = must_replace(
        t,
        "private def checkMissFast (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) (r : Rows) (n pk : ℕ) : Bool :=\n"
        "  let c0 := pk % 16\n"
        "  let c1 := (pk / 16) % 16\n"
        "  let c2 := (pk / 256) % 16\n"
        "  let c3 := (pk / 4096) % 16\n"
        "  let c4 := (pk / 65536) % 16\n"
        "  let u  := (pk / 1048576) % 16\n"
        "  let dr := (pk / 16777216) % 16\n"
        "  let cyc := [c0, c1, c2, c3, c4]\n"
        "  cyc.all (fun x => Nat.ble (x + 1) n) &&\n"
        "  nodupB cyc &&\n"
        "  edge r c0 c1 && edge r c1 c2 && edge r c2 c3 && edge r c3 c4 && edge r c4 c0 &&\n"
        "  Nat.ble (u + 1) n &&\n"
        "  cyc.all (fun x => !edge r u x) &&\n"
        "  if dom then true\n"
        "  else\n"
        "    let nbs := neighbours r n u\n"
        "    if Nat.ble nbs.length 6 then\n"
        "      let M := nbs.map (contactOn r c0 c1 c2 c3 c4)\n"
        "      let mKeys := dihActions.map fun p => maskKey (M.map (pullMask p.1 p.2))\n"
        "      M.any (fun m => !Nat.beq m 0) && !mKeys.any fun mk => liveKeys.any fun sk => subKey mk sk\n"
        "    else if Nat.beq nbs.length 7 then\n"
        "      Nat.ble (dr + 1) 7 &&\n"
        "      let M := (nbs.eraseIdx dr).map (contactOn r c0 c1 c2 c3 c4)\n"
        "      M.any (fun m => !Nat.beq m 0) && !live.contains (canon6 M)\n"
        "    else false",
        "private def checkMissFast (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) (r : Rows) (n pk : ℕ) : Bool :=\n"
        "  let c0 := pk % 32\n"
        "  let c1 := (pk / 32) % 32\n"
        "  let c2 := (pk / 1024) % 32\n"
        "  let c3 := (pk / 32768) % 32\n"
        "  let c4 := (pk / 1048576) % 32\n"
        "  let u  := (pk / 33554432) % 32\n"
        "  let dr := (pk / 1073741824) % 32\n"
        "  let cyc := [c0, c1, c2, c3, c4]\n"
        "  cyc.all (fun x => Nat.ble (x + 1) n) &&\n"
        "  nodupB cyc &&\n"
        "  edge r c0 c1 && edge r c1 c2 && edge r c2 c3 && edge r c3 c4 && edge r c4 c0 &&\n"
        "  Nat.ble (u + 1) n &&\n"
        "  cyc.all (fun x => !edge r u x) &&\n"
        "  if dom then true\n"
        "  else\n"
        "    let nbs := neighbours r n u\n"
        "    if Nat.ble nbs.length 7 then\n"
        "      let M := nbs.map (contactOn r c0 c1 c2 c3 c4)\n"
        "      let mKeys := dihActions.map fun p => maskKey (M.map (pullMask p.1 p.2))\n"
        "      M.any (fun m => !Nat.beq m 0) && !mKeys.any fun mk => liveKeys.any fun sk => subKey mk sk\n"
        "    else if Nat.beq nbs.length 8 then\n"
        "      Nat.ble (dr + 1) 8 &&\n"
        "      let M := (nbs.eraseIdx dr).map (contactOn r c0 c1 c2 c3 c4)\n"
        "      M.any (fun m => !Nat.beq m 0) && !live.contains (canon6 M)\n"
        "    else false",
    )
    # FTree + compact Cert + verifyAux + verify + verify_ask_split + InitCert + verifyInit + verifyInitDom
    old_cert_block = slice_between(
        t,
        "private inductive Cert",
        "/- Soundness of Labelled embeddings"
    )
    new_cert_block = """private inductive FTree
  | L (v : ℕ)
  | N (l r : FTree)

private def FTree.get : FTree → ℕ → ℕ
  | .L v, _ => v
  | .N l r, i => if Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

private inductive Cert
  | M (pack : ℕ)
  | A (vertex : ℕ) (forests : List ℕ) (subtrees : List Cert)

private def covered {α : Type} (p : ℕ → α → Bool) : List ℕ → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | [m], c :: _ => p m c
  | m :: ms, c :: cs => p m c && covered p ms cs

private def verifyAux (ft : FTree) (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) :
    ℕ → Rows → ℕ → Cert → Bool
  | 0, _, _, _ => false
  | _ + 1, r, n, .M pk => checkMissFast dom live liveKeys r n pk
  | d + 1, r, n, .A u fs cs =>
    Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
    let fComps := fs.map fun idx => unpackForest9 (ft.get idx)
    fComps.all (validForest r n) &&
    let fMasks := fComps.map (·.map compMask)
    let surv := (validCanonMasks dom r n u).filter fun m =>
      !fMasks.any fun fm => forestKillsMask fm m
    covered (fun m c => verifyAux ft dom live liveKeys d (extend r n m) (n + 1) c) surv cs

private def verify (ft : FTree) (dom : Bool) (live : List (List ℕ)) (d : ℕ) (r : Rows) (n : ℕ) (c : Cert) : Bool :=
  verifyAux ft dom live (if dom then [] else live.map maskKey) d r n c

private lemma verify_ask_split {ft : FTree} {dom : Bool} {live : List (List ℕ)} {d : ℕ} {r : Rows} {n u : ℕ}
    {fs : List ℕ} {cs : List Cert} {surv : List ℕ}
    (hhead : (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
      (fs.map fun idx => unpackForest9 (ft.get idx)).all (validForest r n)) = true)
    (hsurv : ((validCanonMasks dom r n u).filter fun m =>
      !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) = surv)
    (hcov : covered (fun m c => verify ft dom live d (extend r n m) (n + 1) c) surv cs = true) :
    verify ft dom live (d + 1) r n (.A u fs cs) = true := by
  change (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
    ((fs.map fun idx => unpackForest9 (ft.get idx)).all (validForest r n) &&
     covered (fun m c => verify ft dom live d (extend r n m) (n + 1) c)
       ((validCanonMasks dom r n u).filter fun m =>
         !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) cs)) = true
  rw [hsurv, hcov, Bool.and_true]
  exact hhead

private inductive InitCert
  | T (order : ℕ)
  | S
  | B (cs : List InitCert)

private def verifyInitGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n (m + 32)) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitGo rec r n chosen ms cs
  | _, _ => false

private def verifyInit (live : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .T w => isTreeOrder r n (unpack5 10 w)
  | 0, _, _, chosen, _, .S => live.contains (canon6 chosen)
  | _ + 1, _, _, _, _, .S => false
  | 0, _, _, _, _, .B _ => false
  | rem + 1, r, n, chosen, alpha, .B cs =>
    verifyInitGo (verifyInit live rem) r n chosen alpha cs

private def verifyInitDomGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n m) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitDomGo rec r n chosen ms cs
  | _, _ => false

private def verifyInitDom (surv : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .T w => isTreeOrder r n (unpack5 10 w)
  | 0, _, _, chosen, _, .S => surv.contains chosen.reverse
  | _ + 1, _, _, _, _, .S => false
  | 0, _, _, _, _, .B _ => false
  | rem + 1, r, n, chosen, alpha, .B cs =>
    verifyInitDomGo (verifyInitDom surv rem) r n chosen alpha cs

"""
    t = must_replace(t, old_cert_block, new_cert_block)

    # forbMaskFast_testBit: 7 -> 8
    t = must_replace(
        t,
        "i < n ∧ (7 ≤ (neighbours r n i).length ∨ edge r u i = true)",
        "i < n ∧ (8 ≤ (neighbours r n i).length ∨ edge r u i = true)",
    )
    # make_twin_canon: add generic invariant P preserved by twin swaps (for H4.R1.H2!)
    t = must_replace(
        t,
        "omit [Fintype V] [DecidableEq V] in\n"
        "private lemma make_twin_canon {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}\n"
        "    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :\n"
        "    ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧\n"
        "      isTwinCanon r n u (observe G f' y n) = true := by\n"
        "  suffices ∀ (M : ℕ) (f : ℕ → V), observe G f y n ≤ M →\n"
        "      Labelled G r n f → Outside n f y → G.Adj (f u) y →\n"
        "      ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧\n"
        "        isTwinCanon r n u (observe G f' y n) = true by\n"
        "    exact this (observe G f y n) f le_rfl hl ho huy\n"
        "  intro M\n"
        "  induction M using Nat.strong_induction_on with\n"
        "  | h M ih =>\n"
        "    intro f hle hl ho huy\n"
        "    by_cases hc : isTwinCanon r n u (observe G f y n) = true\n"
        "    · exact ⟨f, hl, ho, huy, hc⟩",
        "omit [Fintype V] [DecidableEq V] in\n"
        "private lemma make_twin_canon_inv {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}\n"
        "    (P : (ℕ → V) → Prop)\n"
        "    (hP_swap : ∀ g i j, i < n → j < n → nbMask r n i = nbMask r n j → P g → P (swapFn g i j))\n"
        "    (hPf : P f)\n"
        "    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :\n"
        "    ∃ f' : ℕ → V, P f' ∧ Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧\n"
        "      isTwinCanon r n u (observe G f' y n) = true := by\n"
        "  suffices ∀ M : ℕ, ∀ f : ℕ → V, observe G f y n ≤ M → P f →\n"
        "      Labelled G r n f → Outside n f y → G.Adj (f u) y →\n"
        "      ∃ f' : ℕ → V, P f' ∧ Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧\n"
        "        isTwinCanon r n u (observe G f' y n) = true by\n"
        "    exact this (observe G f y n) f le_rfl hPf hl ho huy\n"
        "  intro M\n"
        "  induction M using Nat.strong_induction_on with\n"
        "  | h M ih =>\n"
        "    intro f hle hPf hl ho huy\n"
        "    by_cases hc : isTwinCanon r n u (observe G f y n) = true\n"
        "    · exact ⟨f, hPf, hl, ho, huy, hc⟩",
    )
    t = must_replace(
        t,
        "exact ih (observe G (swapFn f i j) y n) (hlt.trans_le hle) (swapFn f i j) le_rfl hl' ho' huy'",
        "exact ih (observe G (swapFn f i j) y n) (hlt.trans_le hle) (swapFn f i j) le_rfl (hP_swap f i j hi (by omega) hnb.symm hPf) hl' ho' huy'",
    )
    t = must_replace(
        t,
        "private def more (f : ℕ → V)",
        "omit [Fintype V] [DecidableEq V] in\n"
        "private lemma make_twin_canon {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}\n"
        "    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :\n"
        "    ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧\n"
        "      isTwinCanon r n u (observe G f' y n) = true := by\n"
        "  obtain ⟨f', _, h⟩ := make_twin_canon_inv (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) trivial hl ho hu huy\n"
        "  exact ⟨f', h⟩\n\n"
        "private def more (f : ℕ → V)",
    )
    # new_neighbour: 6 -> 7
    t = must_replace(
        t,
        "private lemma new_neighbour (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)\n"
        "    {r : Rows} {n u : ℕ} {f : ℕ → V}\n"
        "    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 6) :",
        "private lemma new_neighbour (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)\n"
        "    {r : Rows} {n u : ℕ} {f : ℕ → V}\n"
        "    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 7) :",
    )
    # masksFast_cover: <= 7 -> <= 8
    t = must_replace(
        t,
        "(hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 7)",
        "(hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8)",
    )
    t = must_replace_all(
        t,
        "((List.range k).filter fun i => G.Adj y (f i)).length < 7",
        "((List.range k).filter fun i => G.Adj y (f i)).length < 8",
    )
    t = must_replace(
        t,
        "if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []",
        "if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []",
    )
    t = must_replace(
        t,
        "if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then",
        "if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then",
    )
    t = must_replace_all(
        t,
        "have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 7 = true :=",
        "have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 8 = true :=",
    )
    # RoundInv: W.length = 6 -> 7
    t = must_replace(
        t,
        "∀ (W : List V), W.Nodup → W.length = 6 → (∀ w ∈ W, G.Adj x w) →",
        "∀ (W : List V), W.Nodup → W.length = 7 → (∀ w ∈ W, G.Adj x w) →",
    )
    # checkMiss_sound: 5-bit packing + 6->7 + 7->8
    t = must_replace(
        t,
        "private lemma checkMiss_sound (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)",
        "private lemma checkMiss_sound (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)",
    )
    t = must_replace(
        t,
        "  set c0 := pk % 16\n"
        "  set c1 := (pk / 16) % 16\n"
        "  set c2 := (pk / 256) % 16\n"
        "  set c3 := (pk / 4096) % 16\n"
        "  set c4 := (pk / 65536) % 16\n"
        "  set u  := (pk / 1048576) % 16\n"
        "  set dr := (pk / 16777216) % 16",
        "  set c0 := pk % 32\n"
        "  set c1 := (pk / 32) % 32\n"
        "  set c2 := (pk / 1024) % 32\n"
        "  set c3 := (pk / 32768) % 32\n"
        "  set c4 := (pk / 1048576) % 32\n"
        "  set u  := (pk / 33554432) % 32\n"
        "  set dr := (pk / 1073741824) % 32",
    )
    t = must_replace(
        t,
        "    by_cases hle6 : nbs.length ≤ 6\n"
        "    · rw [if_pos hle6] at hrest",
        "    by_cases hle6 : nbs.length ≤ 7\n"
        "    · rw [if_pos hle6] at hrest",
    )
    t = must_replace(
        t,
        "have hextra_card : 6 - nbs.length ≤ (G.neighborFinset (f u) \\ S).card := by",
        "have hextra_card : 7 - nbs.length ≤ (G.neighborFinset (f u) \\ S).card := by",
    )
    t = must_replace(
        t,
        "have hW_len : W.length = 6 := by",
        "have hW_len : W.length = 7 := by",
    )
    t = must_replace(
        t,
        "have hSeed_len : seed.length ≤ 6 := by",
        "have hSeed_len : seed.length ≤ 7 := by",
    )
    t = must_replace(
        t,
        "      by_cases h7 : nbs.length = 7\n"
        "      · rw [if_pos (Nat.beq_eq.mpr h7)] at hrest\n"
        "        simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, Bool.not_eq_true'] at hrest\n"
        "        obtain ⟨hdr', ⟨m0, hm0_mem, hm0_nz_b⟩, hnot_live⟩ := hrest\n"
        "        have hdr : dr < 7 := by omega",
        "      by_cases h7 : nbs.length = 8\n"
        "      · rw [if_pos (Nat.beq_eq.mpr h7)] at hrest\n"
        "        simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, Bool.not_eq_true'] at hrest\n"
        "        obtain ⟨hdr', ⟨m0, hm0_mem, hm0_nz_b⟩, hnot_live⟩ := hrest\n"
        "        have hdr : dr < 8 := by omega",
    )
    t = must_replace(
        t,
        "        have hW_len : W.length = 6 := by\n"
        "          rw [List.length_map, List.length_eraseIdx_of_lt (by omega), h7]",
        "        have hW_len : W.length = 7 := by\n"
        "          rw [List.length_map, List.length_eraseIdx_of_lt (by omega), h7]",
    )
    # verify_sound: ft + deg 7 + t <= 9 + .M/.A + unpackForest9
    old_vs = slice_between(t, "private theorem verify_sound", "exact ih (by omega) hc5' (labelled_more hl' ho') hc'") + "exact ih (by omega) hc5' (labelled_more hl' ho') hc'"
    new_vs = """private theorem verify_sound (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9)
    {ft : FTree} {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live) :
    ∀ {d : ℕ} {r : Rows} {n : ℕ} {f : ℕ → V},
      5 ≤ n →
      (∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1) →
      Labelled G r n f →
      ∀ {c : Cert}, verify ft dom live d r n c = true → False := by
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8 := deg_le_eight htf ht
  intro d
  induction d with
  | zero => intro r n f _ _ _ c hv; simp [verify, verifyAux] at hv
  | succ d ih =>
    intro r n f hn hc5 hl c hv
    unfold verify at hv
    cases c with
    | M pk =>
      rw [verifyAux] at hv
      exact checkMiss_sound hdeg htf hinv hl hv
    | A u fs cs =>
      simp only [verifyAux, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hv
      obtain ⟨⟨hu', hsmall'⟩, hfvalid, hcov⟩ := hv
      have hu : u < n := by omega
      have hsmall : (neighbours r n u).length < 7 := by omega
      obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
      obtain ⟨f', hl', ho', huy', htc⟩ := make_twin_canon hl ho hu huy
      set m := observe G f' y n
      have hdom_nz : dom = true → m % 32 ≠ 0 := by
        intro hd; subst hd
        simp only [↓reduceIte] at hinv
        exact observe_five_nonzero_of_dom hinv hn hl' hc5 y
      have hm_cand : m ∈ validCanonMasks dom r n u := by
        unfold validCanonMasks
        rw [List.mem_map]
        exact ⟨(m, ((List.range n).filter fun i => G.Adj y (f' i)).length),
          masksFast_cover htf hdeg_hi hn hl' ho' hu huy' htc hdom_nz n le_rfl, rfl⟩
      by_cases hkill : ((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
      · rw [List.any_eq_true] at hkill
        obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
        obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hfc_mem
        obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest9 (ft.get idx)) (hfvalid _ hfc_mem) hfm_kill
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hcard, length_flatten_unpackForest9] at h
        omega
      · have hsurv : m ∈ (validCanonMasks dom r n u).filter
            (fun m => !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
          rw [List.mem_filter]
          exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
        obtain ⟨c', hc'⟩ := covered_mem hcov hsurv
        have hc5' : ∀ i j : Fin 5, edge (extend r n m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
          intro i j
          rw [edge_extend_lt r (by omega) (by omega)]
          exact hc5 i j
        exact ih (by omega) hc5' (labelled_more hl' ho') hc'"""
    t = must_replace(t, old_vs, new_vs)
    return t

VERIFIER_K7 = upgrade_verifier_k7(VERIFIER_RAW)

# Common seed rows & prefix-tree helpers for k = 7!
SEED_HELPERS_K7 = r"""
private def baseRows : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | _ => 0

private def extendSeq (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeq (extend r n (m + 32)) (n + 1) xs

private def extendSeqDom (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeqDom (extend r n m) (n + 1) xs

private def seedRowsMissed (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9 | 5 => 0
  | 6 => s.getD 0 0 + 32 | 7 => s.getD 1 0 + 32 | 8 => s.getD 2 0 + 32
  | 9 => s.getD 3 0 + 32 | 10 => s.getD 4 0 + 32 | 11 => s.getD 5 0 + 32
  | 12 => s.getD 6 0 + 32 | _ => 0

private def seedRowsDom8 (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9
  | 5 => s.getD 0 0 | 6 => s.getD 1 0 | 7 => s.getD 2 0 | 8 => s.getD 3 0
  | 9 => s.getD 4 0 | 10 => s.getD 5 0 | 11 => s.getD 6 0 | 12 => s.getD 7 0 | _ => 0

private def seedRowsDom7 (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9
  | 5 => s.getD 0 0 | 6 => s.getD 1 0 | 7 => s.getD 2 0 | 8 => s.getD 3 0
  | 9 => s.getD 4 0 | 10 => s.getD 5 0 | 11 => s.getD 6 0 | _ => 0

private lemma seedRowsMissed_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsMissed s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsMissed] <;> decide

private lemma seedRowsDom8_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom8 s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom8] <;> decide

private lemma seedRowsDom7_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom7 s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom7] <;> decide

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeq_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeq r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeq] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n (m + 32)) (n + 1) f :=
      labelled_extendSeq_prefix xs (extend r n (m + 32)) (n + 1)
        (by simpa [extendSeq, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj (m + 32)]
    exact hl1.adj i (by omega) j (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeqDom_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeqDom r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeqDom] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n m) (n + 1) f :=
      labelled_extendSeqDom_prefix xs (extend r n m) (n + 1)
        (by simpa [extendSeqDom, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj m]
    exact hl1.adj i (by omega) j (by omega)
"""

FULL_CORE_K7 = (
    GRAPH_BASE_K7 + "\n"
    + "variable [DecidableRel G.Adj]\n\n"
    + DIH_BASE_K7 + "\n"
    + SWAR_DEFS_RAW + "\n"
    + DIH_LEMMAS_RAW + "\n"
    + SWAR_LEMMAS_K7 + "\n"
    + VERIFIER_K7 + "\n"
    + SEED_HELPERS_K7
)

def split_ftab_line(line: str, split_depth: int = 4) -> str:
    prefix = "private def fTab : FTree := "
    assert line.startswith(prefix)
    expr = line[len(prefix):].strip()
    if expr.count(".L ") <= 600:
        return line

    # Parse `(.N <left> <right>)` at balanced paren boundaries up to split_depth
    def split_node(s: str):
        assert s.startswith("(.N ") and s.endswith(")")
        body = s[4:-1]
        depth = 0
        for i, ch in enumerate(body):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    left = body[:i+1]
                    assert body[i+1] == " "
                    right = body[i+2:]
                    return left, right
        raise ValueError("Unbalanced FTree")

    defs = []
    def build(s: str, d: int) -> str:
        if d == 0 or not s.startswith("(.N "):
            name = f"fTab_{len(defs)}"
            defs.append(f"private def {name} : FTree := {s}")
            return name
        l, r = split_node(s)
        return f"(.N {build(l, d - 1)} {build(r, d - 1)})"

    top = build(expr, split_depth)
    return "\n".join(defs) + f"\nprivate def fTab : FTree := {top}"

def wrap_proof(parent_mod: str, target_stmt: str, comment: str, body: str) -> str:
    out_lines = []
    for ln in body.splitlines():
        if ln.startswith("private def fTab : FTree := "):
            out_lines.append(split_ftab_line(ln, split_depth=4))
        else:
            out_lines.append(ln)
    body = "\n".join(out_lines)
    return f"""import {parent_mod}

/-!
{comment}

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

namespace OMA

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {{V : Type}} [Fintype V] [DecidableEq V] {{G : SimpleGraph V}}

{FULL_CORE_K7}

{body}

end

end OMA

theorem OMA.solution : {target_stmt} := by
  exact OMA.solve_target
"""

# ------------------------------------------------------------------------------
# Helper snippets for DOM proofs (verifyInitDom_sound, labelled_dom8, labelled_dom7)
# ------------------------------------------------------------------------------
DOM_INIT_SOUND = r"""
omit [DecidableRel G.Adj] in
private lemma verifyInitDom_sound (ht : largestInducedTreeSize G ≤ 9) {surv : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInitDom surv rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeqDom r n xs) (n + rem) f →
      (chosen.reverse ++ xs) ∈ surv := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | T w =>
        rw [verifyInitDom] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeqDom] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack5] at h; omega
      | S =>
        rw [verifyInitDom] at hv
        simpa using List.contains_iff_mem.mp hv
      | B _ => simp [verifyInitDom] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | T w =>
      rw [verifyInitDom] at hv
      have hl0 : Labelled G r n f := labelled_extendSeqDom_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack5] at h; omega
    | S => simp [verifyInitDom] at hv
    | B cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInitDom] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitDomGo (verifyInitDom surv d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            (chosen.reverse ++ (a :: as)) ∈ surv := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitDomGo] at hgo
            | cons c cs'' =>
              rw [verifyInitDomGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : chosen.reverse ++ (a :: as) = (a :: chosen).reverse ++ as := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeqDom (extend r n a) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeqDom, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n a) (n + 1) (a :: chosen) (a :: ms) as c f
                  hgo.1 hal hlen_as hxs_cons.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hl'
              · have hsub_ms : ∀ y ∈ a :: as, y ∈ ms := by
                  intro y hy
                  rcases List.mem_cons.mp (hmem y hy) with rfl | hms
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact (ham rfl).elim
                    · have hle1 : a ≤ y := hxs_cons.1 y hy'
                      have ha_ms : a ∈ ms := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left ham
                      have hle2 : y ≤ a := (List.pairwise_cons.mp hal).1 a ha_ms
                      exact (ham (le_antisymm hle1 hle2)).elim
                  · exact hms
                exact ih_al cs'' hgo.2 (List.pairwise_cons.mp hal).2 hsub_ms
        exact aux alpha cs hv ha hsub
"""

# ------------------------------------------------------------------------------
# PROOF 1: K7.R1.H2 (dom inter=1, 90 asks)
# ------------------------------------------------------------------------------
DATA_DOM1 = (DATA_DIR / "data_dom1.lean").read_text(encoding="utf-8")
BODY_H2 = DOM_INIT_SOUND + "\n" + DATA_DOM1 + f"""
private lemma extendSeqDom_eq_seedRowsDom8 {{s : List ℕ}} (hs : s.length = 8) :
    ∀ i < 13, extendSeqDom baseRows 5 s i = seedRowsDom8 s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem solve_target : {ns_of(K7_R1)}.H2 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwn0
  let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  have hobs_dom1 : ∀ a : Fin 8, obs (w a) ∈ dom1Masks := by
    intro a
    have hvm := valid_c5_mask htf v ha (w a)
    have hnz : obs (w a) ≠ 0 := by
      obtain ⟨i, hwi⟩ := hdom v hv ha (w a)
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 i.val).mpr
        ⟨i.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i.isLt] using hwi⟩
      dsimp only [obs] at hz; rw [hz] at hb; simp at hb
    have hb0 : (obs (w a)).testBit 0 = false := by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 0).mp hb
      exact hwn0 a hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m ∈ dom1Masks := by decide +kernel
    exact hdec (obs (w a)) hvm hnz hb0
  let W := (List.finRange 8).map w
  have hW_nd : W.Nodup := (List.nodup_finRange 8).map hw
  have hW_len : W.length = 8 := by simp [W]
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 8 := by rw [hpermW.length_eq, hW_len]
  set s := sortList (W.map obs)
  have hW'_map : W'.map obs = s := map_sortByKey obs W
  have hs_len : s.length = 8 := by rw [← hW'_map, List.length_map, hW'_len]
  have hs_sorted : s.Pairwise (· ≤ ·) := sorted_sortList _
  have hs_mem : ∀ m ∈ s, m ∈ dom1Masks := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact hobs_dom1 a
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi13 : i < 13) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hW'_inW : ∀ u ∈ W', ∃ a : Fin 8, w a = u := fun u hu => by
    obtain ⟨a, _, ha'⟩ := List.mem_map.mp (hpermW.subset hu); exact ⟨a, ha'⟩
  have hs_get (j : ℕ) (hj : j < 8) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi13 : i < 13) : seedRowsDom8 s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hl : Labelled G (seedRowsDom8 s) 13 f := by
    constructor
    · intro i hi j hj hij
      by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
      · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
      · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj] at hij
        obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
        exact (hwout a _ (ha'.trans hij.symm)).elim
      · rw [hf_ge5 i (by omega) hi, hf_lt5 j hj5] at hij
        obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
        exact (hwout a _ (ha'.trans hij)).elim
      · rw [hf_ge5 i (by omega) hi, hf_ge5 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hW'_nd).mp hij; omega
    · intro i hi j hj
      by_cases hij : i = j
      · subst hij; simp [edge_self]
      wlog hlt : i < j generalizing i j
      · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
      by_cases hj5 : j < 5
      · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom8_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
      · rw [edge_of_lt _ hlt, hf_ge5 j (by omega) hj, hrow_ge5 j (by omega) hj, hs_get (j - 5) (by omega)]
        by_cases hi5 : i < 5
        · rw [hf_lt5 i hi5]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ := Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [hf_ge5 i (by omega) hi]
          have hlt32 : obs (W'[j - 5]'(by omega)) < 2 ^ 5 := observe_lt_two_pow _ _ 5
          rw [Nat.testBit_lt_two_pow (hlt32.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [Bool.false_eq_true, false_iff]
          intro hadj
          obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
          obtain ⟨b, hb'⟩ := hW'_inW _ (List.getElem_mem _)
          rw [← ha', ← hb'] at hadj
          exact hwind a b hadj
  have hl_ext : Labelled G (extendSeqDom baseRows 5 s) (5 + 8) f := by
    have heq := extendSeqDom_eq_seedRowsDom8 hs_len
    exact ⟨hl.inj, fun i hi j hj => by simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj⟩
  have hsurv : s ∈ dom1SurvSeeds := by
    have hd1 : dom1Masks.Pairwise (· ≤ ·) := by decide +kernel
    simpa using verifyInitDom_sound ht 8 baseRows 5 [] dom1Masks s initDom1Cert f
      initDom1_ok hd1 hs_len hs_sorted hs_mem hl_ext
  have hcases : s = dom1SurvSeeds.getD 0 [] ∨ s = dom1SurvSeeds.getD 1 [] ∨
      s = dom1SurvSeeds.getD 2 [] ∨ s = dom1SurvSeeds.getD 3 [] ∨
      s = dom1SurvSeeds.getD 4 [] ∨ s = dom1SurvSeeds.getD 5 [] := by
    simp only [dom1SurvSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢; exact hsurv
  rcases hcases with h | h | h | h | h | h <;> rw [h] at hl
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_0_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_1_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_2_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_3_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_4_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_5_ok
"""

# ------------------------------------------------------------------------------
# PROOF 2: K7.R1.H3 (dom inter=2 non-extremal, 422 asks)
# ------------------------------------------------------------------------------
DATA_DOM2S = (DATA_DIR / "data_dom2s.lean").read_text(encoding="utf-8")
# Compute exact mapping of each of the 21 dom2AllSurv seeds -> either extremal, direct idx, or reflected idx!
import re
m_all = re.search(r'private def dom2AllSurv : List \(List ℕ\) := (\[.*\])', DATA_DOM2S).group(1)
m_uniq = re.search(r'private def dom2SmallUniq : List \(List ℕ\) := (\[.*\])', DATA_DOM2S).group(1)
dom2_all = json.loads(m_all)
dom2_uniq = json.loads(m_uniq)
def pull2t(m):
    out = 0
    for i in range(5):
        src = (2 + 5 - i) % 5
        if (m >> src) & 1: out |= (1 << i)
    return out
dom2_case_lines = []
for idx, s in enumerate(dom2_all):
    if s == [2,2,8,8,10,10,10]:
        dom2_case_lines.append("  · exact hno_ext1 h")
    elif s == [2,2,16,16,18,18,18]:
        dom2_case_lines.append("  · exact hno_ext2 h")
    elif s in dom2_uniq:
        ui = dom2_uniq.index(s)
        dom2_case_lines.append(
            f"  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) "
            f"hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_{ui}_ok"
        )
    else:
        rs = sorted(pull2t(x) for x in s)
        ui = dom2_uniq.index(rs)
        dom2_case_lines.append(
            f"  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD {ui} []) (by rw [h]; decide +kernel)\n"
            f"    exact verify_sound hdeg htf ht (dom := true) (live := []) "
            f"hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_{ui}_ok"
        )
DOM2_CASES_DISJ = " ∨ ".join(f"s = dom2AllSurv.getD {i} []" for i in range(len(dom2_all)))
DOM2_RCASES = " | ".join(["h"] * len(dom2_all))
DOM2_BRANCHES = "\n".join(dom2_case_lines)

BODY_H3 = DOM_INIT_SOUND + "\n" + DATA_DOM2S + f"""
private lemma extendSeqDom_eq_seedRowsDom7 {{s : List ℕ}} (hs : s.length = 7) :
    ∀ i < 12, extendSeqDom baseRows 5 s i = seedRowsDom7 s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Fintype V] in
private lemma labelled_dom7_seed (htf : G.CliqueFree 3) (hdom : AllPentagonsDom G)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (w : Fin 7 → V) (hw : Function.Injective w)
    (hwind : ∀ a b : Fin 7, ¬ G.Adj (w a) (w b))
    (hwout : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i)
    (hwn02 : ∀ a : Fin 7, ¬ G.Adj (w a) (v 0) ∧ ¬ G.Adj (w a) (v 2)) :
    let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
    let W := (List.finRange 7).map w
    let s := sortList (W.map obs)
    (∀ m ∈ s, m ∈ dom2Masks) ∧ ∃ f : ℕ → V, Labelled G (seedRowsDom7 s) 12 f := by
  intro obs W s
  have hobs_dom2 : ∀ a : Fin 7, obs (w a) ∈ dom2Masks := by
    intro a
    have hvm := valid_c5_mask htf v ha (w a)
    have hnz : obs (w a) ≠ 0 := by
      obtain ⟨i, hwi⟩ := hdom v hv ha (w a)
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 i.val).mpr
        ⟨i.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i.isLt] using hwi⟩
      dsimp only [obs] at hz; rw [hz] at hb; simp at hb
    have hb0 : (obs (w a)).testBit 0 = false := by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 0).mp hb
      exact (hwn02 a).1 hadj
    have hb2 : (obs (w a)).testBit 2 = false := by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 2).mp hb
      exact (hwn02 a).2 hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m.testBit 2 = false → m ∈ dom2Masks := by
      decide +kernel
    exact hdec (obs (w a)) hvm hnz hb0 hb2
  have hs_mem : ∀ m ∈ s, m ∈ dom2Masks := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact hobs_dom2 a
  refine ⟨hs_mem, ?_⟩
  have hW_nd : W.Nodup := (List.nodup_finRange 7).map hw
  have hW_len : W.length = 7 := by simp [W]
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 7 := by rw [hpermW.length_eq, hW_len]
  have hW'_map : W'.map obs = s := map_sortByKey obs W
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi12 : i < 12) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hW'_inW : ∀ u ∈ W', ∃ a : Fin 7, w a = u := fun u hu => by
    obtain ⟨a, _, ha'⟩ := List.mem_map.mp (hpermW.subset hu); exact ⟨a, ha'⟩
  have hs_get (j : ℕ) (hj : j < 7) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi12 : i < 12) : seedRowsDom7 s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj] at hij
      obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
      exact (hwout a _ (ha'.trans hij.symm)).elim
    · rw [hf_ge5 i (by omega) hi, hf_lt5 j hj5] at hij
      obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
      exact (hwout a _ (ha'.trans hij)).elim
    · rw [hf_ge5 i (by omega) hi, hf_ge5 j (by omega) hj] at hij
      have heq := (List.Nodup.getElem_inj_iff hW'_nd).mp hij; omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom7_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · rw [edge_of_lt _ hlt, hf_ge5 j (by omega) hj, hrow_ge5 j (by omega) hj, hs_get (j - 5) (by omega)]
      by_cases hi5 : i < 5
      · rw [hf_lt5 i hi5]
        simp only [obs, observe_bit, hi5, true_and, adj_comm]
        have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ := Fin.ext (Nat.mod_eq_of_lt hi5)
        rw [hm]
      · rw [hf_ge5 i (by omega) hi]
        have hlt32 : obs (W'[j - 5]'(by omega)) < 2 ^ 5 := observe_lt_two_pow _ _ 5
        rw [Nat.testBit_lt_two_pow (hlt32.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp only [Bool.false_eq_true, false_iff]
        intro hadj
        obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
        obtain ⟨b, hb'⟩ := hW'_inW _ (List.getElem_mem _)
        rw [← ha', ← hb'] at hadj
        exact hwind a b hadj

private theorem solve_target : {ns_of(K7_R1)}.H3 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwn02 he1 he2
  let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  let W := (List.finRange 7).map w
  set s := sortList (W.map obs)
  obtain ⟨hs_mem, f, hl⟩ := labelled_dom7_seed htf hdom v hv ha w hw hwind hwout hwn02
  change Labelled G (seedRowsDom7 s) 12 f at hl
  have hs_len : s.length = 7 := by simp [s, W, length_sortList]
  have hs_sorted : s.Pairwise (· ≤ ·) := sorted_sortList _
  have hl_ext : Labelled G (extendSeqDom baseRows 5 s) (5 + 7) f := by
    have heq := extendSeqDom_eq_seedRowsDom7 hs_len
    exact ⟨hl.inj, fun i hi j hj => by simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj⟩
  have hsurv : s ∈ dom2AllSurv := by
    have hd2 : dom2Masks.Pairwise (· ≤ ·) := by decide +kernel
    simpa using verifyInitDom_sound ht 7 baseRows 5 [] dom2Masks s initDom2Cert f
      initDom2_ok hd2 hs_len hs_sorted hs_mem hl_ext
  have hperm_of_sort : ∀ (tgt : List ℕ), s = tgt →
      ∃ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, obs (w (σ a)) = tgt.getD a.val 0 := by
    intro tgt hs_eq
    let L := sortByKey (fun a : Fin 7 => obs (w a)) (List.finRange 7)
    have hLp : L.Perm (List.finRange 7) := perm_sortByKey _ _
    have hL_len : L.length = 7 := by rw [hLp.length_eq]; simp
    have hL_nd : L.Nodup := hLp.nodup_iff.mpr (List.nodup_finRange 7)
    let g : Fin 7 → Fin 7 := fun a => L[a.val]'(by omega)
    have hg_inj : Function.Injective g := fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hab)
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
    have hL_map : L.map (fun a => obs (w a)) = tgt := by
      rw [← hs_eq]
      dsimp only [L, s, W]
      rw [map_sortByKey, List.map_map]; rfl
    refine ⟨σ, fun a => ?_⟩
    have h1 : (L.map (fun k => obs (w k))).getD a.val 0 = obs (w (σ a)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show a.val < L.length by omega)]
      simp only [Option.map_some, Option.getD_some]
      rfl
    rw [← h1, hL_map]
  have hno_ext1 : s = [2,2,8,8,10,10,10] → False := by
    intro hs_eq
    obtain ⟨σ, hσ⟩ := hperm_of_sort [2,2,8,8,10,10,10] hs_eq
    refine he1 ⟨σ, fun a i => ?_⟩
    have hbit := observe_bit (G := G) (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w (σ a)) 5 i.val
    have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hm] at hbit
    have h1 : G.Adj (w (σ a)) (v i) ↔ (obs (w (σ a))).testBit i.val = true := by
      simpa [obs, i.isLt] using hbit.symm
    rw [h1, hσ a]
    fin_cases a <;> fin_cases i <;> decide
  have hno_ext2 : s = [2,2,16,16,18,18,18] → False := by
    intro hs_eq
    obtain ⟨σ, hσ⟩ := hperm_of_sort [2,2,16,16,18,18,18] hs_eq
    refine he2 ⟨σ, fun a i => ?_⟩
    have hbit := observe_bit (G := G) (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w (σ a)) 5 i.val
    have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hm] at hbit
    have h1 : G.Adj (w (σ a)) (v i) ↔ (obs (w (σ a))).testBit i.val = true := by
      simpa [obs, i.isLt] using hbit.symm
    rw [h1, hσ a]
    fin_cases a <;> fin_cases i <;> decide
  have hreflect : ∀ (target : List ℕ), sortList (s.map (pullMask 2 true)) = target →
      ∃ f' : ℕ → V, Labelled G (seedRowsDom7 target) 12 f' := by
    intro target htgt
    let v' : Fin 5 → V := fun i => v (dih 2 true i)
    have hv' : Function.Injective v' := hv.comp (dih_inj 2 true)
    have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj 2 true i j)
    have hwout' : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v' i := fun a i => hwout a (dih 2 true i)
    have hwn02' : ∀ a : Fin 7, ¬ G.Adj (w a) (v' 0) ∧ ¬ G.Adj (w a) (v' 2) := fun a =>
      ⟨by simpa [v', dih] using (hwn02 a).2, by simpa [v', dih] using (hwn02 a).1⟩
    obtain ⟨_, f', hl'⟩ := labelled_dom7_seed htf hdom v' hv' ha' w hw hwind hwout' hwn02'
    have hs'_eq : sortList (W.map fun u => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5) = target := by
      have hmap : (W.map fun u => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5) =
          (W.map obs).map (pullMask 2 true) := by
        symm
        rw [List.map_map]
        exact List.map_congr_left fun u _ => (observe_dih v 2 true u (valid_c5_mask htf v ha u)).symm
      rw [hmap, ← htgt]
      have hperm : (W.map obs).Perm s := List.perm_iff_count.mpr fun k => (count_sortList k _).symm
      exact sortList_perm_eq (hperm.map (pullMask 2 true))
    rw [hs'_eq] at hl'
    exact ⟨f', hl'⟩
  have hcases : {DOM2_CASES_DISJ} := by
    simp only [dom2AllSurv, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢; exact hsurv
  rcases hcases with {DOM2_RCASES}
{DOM2_BRANCHES}
"""

# ------------------------------------------------------------------------------
# PROOF 3: K7.R1.H4.R1.H1 (dom inter=2 BIG1 mask=1765, 830 asks)
# ------------------------------------------------------------------------------
DATA_BIGA = (DATA_DIR / "data_dombigA.lean").read_text(encoding="utf-8")
LABELLED_BIG_BASE = r"""
omit [Fintype V] in
private lemma labelled_big_seed
    (v : Fin 5 → V) (w : Fin 7 → V)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hwind : ∀ a b : Fin 7, ¬ G.Adj (w a) (w b))
    (hwout : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i)
    (hwc : ∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w a) (v i) ↔
      if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) :
    let f : ℕ → V := fun k => if h : k < 5 then v ⟨k, h⟩ else if h2 : k < 12 then w ⟨k - 5, by omega⟩ else v 0
    Labelled G (seedRowsDom7 [2,2,8,8,10,10,10]) 12 f := by
  intro f
  have hf_lt5 (k : ℕ) (hk : k < 5) : f k = v ⟨k, hk⟩ := dif_pos hk
  have hf_ge5 (k : ℕ) (hk5 : 5 ≤ k) (hk12 : k < 12) : f k = w ⟨k - 5, by omega⟩ := by
    simp [f, show ¬ k < 5 by omega, hk12]
  constructor
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj] at hij; exact (hwout _ _ hij.symm).elim
    · rw [hf_ge5 i (by omega) hi, hf_lt5 j hj5] at hij; exact (hwout _ _ hij).elim
    · rw [hf_ge5 i (by omega) hi, hf_ge5 j (by omega) hj] at hij
      have := congrArg Fin.val (hw hij); dsimp at this; omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom7_c5 _ ⟨i, by omega⟩ ⟨j, hj5⟩
    · rw [hf_ge5 j (by omega) hj]
      by_cases hi5 : i < 5
      · rw [hf_lt5 i hi5, adj_comm, hwc]
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        have hj_cases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
          rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Fin.ext_iff] <;> decide
      · rw [hf_ge5 i (by omega) hi]
        have hfalse : edge (seedRowsDom7 [2,2,8,8,10,10,10]) i j = false := by
          have hi_c : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
          have hj_c : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hj_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hfalse]; simp [hwind]
"""

BODY_H4_H1 = LABELLED_BIG_BASE + "\n" + DATA_BIGA + f"""
private theorem solve_target : {ns_of(K7_H4_R1)}.H1 := by
  intro V _ _ G _ hdeg ht htf hdom v w y hv hw ha hwind hwout hwc hyv hyw hyv_adj hyw_adj
  let f : ℕ → V := fun k => if h : k < 5 then v ⟨k, h⟩ else if h2 : k < 12 then w ⟨k - 5, by omega⟩ else v 0
  have hl := labelled_big_seed v w hv hw ha hwind hwout hwc
  have ho : Outside 12 f y := by
    intro k hk
    by_cases hk5 : k < 5
    · simp only [f, dif_pos hk5]; exact (hyv ⟨k, hk5⟩).symm
    · simp only [f, dif_neg hk5, dif_pos hk]; exact (hyw ⟨k - 5, by omega⟩).symm
  have hobs : observe G f y 12 = 1765 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 12
    · rw [Bool.eq_iff_iff, observe_bit]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [f, hyv_adj, hyw_adj] <;> decide
    · have h1 : observe G f y 12 < 2 ^ 12 := observe_lt_two_pow f y 12
      have h2 : (1765 : ℕ) < 2 ^ 12 := by decide
      rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hl13 : Labelled G (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1765) 13 (more f 12 y) := by
    rw [← hobs]; exact labelled_more hl ho
  have hc5' : ∀ i j : Fin 5, edge (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1765) i.val j.val = true ↔
      j = i + 1 ∨ i = j + 1 := by
    intro i j; rw [edge_extend_lt _ (by omega) (by omega)]; exact seedRowsDom7_c5 _ i j
  exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 domBigA_ok
"""

# ------------------------------------------------------------------------------
# PROOF 4: K7.R1.H4.R1.H2 (dom inter=2 BIG1 other 23 masks, 673 asks)
# ------------------------------------------------------------------------------
DATA_BIGB = (DATA_DIR / "data_dombigB.lean").read_text(encoding="utf-8")
m_surv = re.search(r'bigRoot_surv_ok.*= (\[[0-9,]+\]) := by decide \+kernel', DATA_BIGB)
assert m_surv, "Could not find bigRoot_surv_ok mask list"
big_all_masks = json.loads(m_surv.group(1))
bigb_cases = []
for i, m in enumerate(big_all_masks):
    if m == 1765:
        bigb_cases.append("    · exact (hm_ne1765 hm_eq).elim")
    else:
        bigb_cases.append(
            f"    · rw [hm_eq] at hl13 hc5'\n"
            f"      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt{i}"
        )
BIGB_DISJ = " ∨ ".join(f"m = {m}" for m in big_all_masks)
BIGB_RCASES = " | ".join(["hm_eq"] * len(big_all_masks))
BIGB_BRANCHES = "\n".join(bigb_cases)

BODY_H4_H2 = LABELLED_BIG_BASE + "\n" + DATA_BIGB + f"""
private theorem solve_target : {ns_of(K7_H4_R1)}.H2 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwc hno1765
  let r0 := seedRowsDom7 [2,2,8,8,10,10,10]
  let f : ℕ → V := fun k => if h : k < 5 then v ⟨k, h⟩ else if h2 : k < 12 then w ⟨k - 5, by omega⟩ else v 0
  have hl := labelled_big_seed v w hv hw ha hwind hwout hwc
  have hhead := bigRoot_head_ok
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hhead
  obtain ⟨⟨hu', hsmall'⟩, hfvalid⟩ := hhead
  have hu : bigRootU < 12 := by omega
  have hsmall : (neighbours r0 12 bigRootU).length < 7 := by dsimp only [r0]; omega
  obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
  let P : (ℕ → V) → Prop := fun g =>
    (g 0 = v 0 ∧ g 1 = v 1 ∧ g 3 = v 3 ∧ g 4 = v 4) ∧
    ({{g 5, g 6}} : Finset V) = {{w 0, w 1}} ∧
    ({{g 7, g 8}} : Finset V) = {{w 2, w 3}} ∧
    ({{g 2, g 9, g 10, g 11}} : Finset V) = {{v 2, w 4, w 5, w 6}}
  have hPf : P f := by
    refine ⟨⟨by simp [f], by simp [f], by simp [f], by simp [f]⟩, ?_, ?_, ?_⟩ <;> simp [f]
  have htwin_cls : ∀ i : Fin 12, ∀ j : Fin 12, nbMask r0 12 i.val = nbMask r0 12 j.val →
      i.val = j.val ∨
      ((i.val = 5 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 6)) ∨
      ((i.val = 7 ∨ i.val = 8) ∧ (j.val = 7 ∨ j.val = 8)) ∨
      ((i.val = 2 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11) ∧
       (j.val = 2 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11)) := by
    decide +kernel
  have hP_swap : ∀ g i j, i < 12 → j < 12 → nbMask r0 12 i = nbMask r0 12 j → P g → P (swapFn g i j) := by
    intro g i j hi hj hnb ⟨⟨h0, h1, h3, h4⟩, h56, h78, h2911⟩
    have hswap_img : ∀ (S : Finset ℕ), i ∈ S → j ∈ S → S.image (swapFn g i j) = S.image g := by
      intro S hiS hjS; ext z; simp only [mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · subst hki; exact ⟨j, hjS, by simp [swapFn]⟩
        · by_cases hkj : k = j
          · subst hkj; exact ⟨i, hiS, by simp [swapFn, hki]⟩
          · exact ⟨k, hk, by simp [swapFn, hki, hkj]⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · rw [hki]; exact ⟨j, hjS, by by_cases h : j = i <;> simp [swapFn, h]⟩
        · by_cases hkj : k = j
          · rw [hkj]; exact ⟨i, hiS, by simp [swapFn]⟩
          · exact ⟨k, hk, by simp [swapFn, hki, hkj]⟩
    rcases htwin_cls ⟨i, hi⟩ ⟨j, hj⟩ hnb with h | ⟨hi56, hj56⟩ | ⟨hi78, hj78⟩ | ⟨hi2911, hj2911⟩
    · dsimp at h; subst h
      have hfn : swapFn g i i = g := by funext k; by_cases hk : k = i <;> simp [swapFn, hk]
      rw [hfn]; exact ⟨⟨h0, h1, h3, h4⟩, h56, h78, h2911⟩
    · dsimp at hi56 hj56
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · have heq := hswap_img {{5, 6}} (by simp [hi56]) (by simp [hj56])
        simpa [image_insert, image_singleton, h56] using heq
      · simp [swapFn, show (7 : ℕ) ≠ i by omega, show (7 : ℕ) ≠ j by omega,
          show (8 : ℕ) ≠ i by omega, show (8 : ℕ) ≠ j by omega, h78]
      · simp [swapFn, show (2 : ℕ) ≠ i by omega, show (2 : ℕ) ≠ j by omega,
          show (9 : ℕ) ≠ i by omega, show (9 : ℕ) ≠ j by omega,
          show (10 : ℕ) ≠ i by omega, show (10 : ℕ) ≠ j by omega,
          show (11 : ℕ) ≠ i by omega, show (11 : ℕ) ≠ j by omega, h2911]
    · dsimp at hi78 hj78
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · simp [swapFn, show (5 : ℕ) ≠ i by omega, show (5 : ℕ) ≠ j by omega,
          show (6 : ℕ) ≠ i by omega, show (6 : ℕ) ≠ j by omega, h56]
      · have heq := hswap_img {{7, 8}} (by simp [hi78]) (by simp [hj78])
        simpa [image_insert, image_singleton, h78] using heq
      · simp [swapFn, show (2 : ℕ) ≠ i by omega, show (2 : ℕ) ≠ j by omega,
          show (9 : ℕ) ≠ i by omega, show (9 : ℕ) ≠ j by omega,
          show (10 : ℕ) ≠ i by omega, show (10 : ℕ) ≠ j by omega,
          show (11 : ℕ) ≠ i by omega, show (11 : ℕ) ≠ j by omega, h2911]
    · dsimp at hi2911 hj2911
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · simp [swapFn, show (5 : ℕ) ≠ i by omega, show (5 : ℕ) ≠ j by omega,
          show (6 : ℕ) ≠ i by omega, show (6 : ℕ) ≠ j by omega, h56]
      · simp [swapFn, show (7 : ℕ) ≠ i by omega, show (7 : ℕ) ≠ j by omega,
          show (8 : ℕ) ≠ i by omega, show (8 : ℕ) ≠ j by omega, h78]
      · have heq := hswap_img {{2, 9, 10, 11}} (by simp [hi2911]) (by simp [hj2911])
        simpa [image_insert, image_singleton, h2911] using heq
  obtain ⟨f', ⟨⟨hf0, hf1, hf3, hf4⟩, hf56, hf78, hf2911⟩, hl', ho', huy', htc⟩ := make_twin_canon_inv P hP_swap hPf hl ho hu huy
  set m := observe G f' y 12
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8 := deg_le_eight htf ht
  have hdom_nz : true = true → m % 32 ≠ 0 := fun _ => observe_five_nonzero_of_dom hdom (by omega) hl' (seedRowsDom7_c5 _) y
  have hm_cand : m ∈ validCanonMasks true r0 12 bigRootU := by
    unfold validCanonMasks; rw [List.mem_map]
    exact ⟨(m, ((List.range 12).filter fun i => G.Adj y (f' i)).length),
      masksFast_cover htf hdeg_hi (by omega) hl' ho' hu huy' htc hdom_nz 12 le_rfl, rfl⟩
  by_cases hkill : ((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
  · rw [List.any_eq_true] at hkill
    obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
    obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hfc_mem
    obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest9 (fTab.get idx)) (hfvalid _ hfc_mem) hfm_kill
    have h := (card_le_largestInducedTreeSize htree).trans ht
    rw [hcard, length_flatten_unpackForest9] at h; omega
  · have hsurv : m ∈ (validCanonMasks true r0 12 bigRootU).filter
        (fun m => !((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
      rw [List.mem_filter]; exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
    rw [bigRoot_surv_ok] at hsurv
    have hm_ne1765 : m ≠ 1765 := by
      intro hm1765
      have hb : ∀ k < 12, G.Adj y (f' k) ↔ (1765 : ℕ).testBit k = true := by
        intro k hk
        rw [← hm1765]
        have h := observe_bit (G := G) f' y 12 k
        dsimp only [m]
        simpa [hk] using h.symm
      have hne_of_mem2911 : ∀ z ∈ ({{v 2, w 4, w 5, w 6}} : Finset V), y ≠ z := fun z hz => by
        rw [← hf2911] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (ho' 2 (by omega)).symm
        · exact (ho' 9 (by omega)).symm
        · exact (ho' 10 (by omega)).symm
        · exact (ho' 11 (by omega)).symm
      have hyv : ∀ i : Fin 5, y ≠ v i := fun i => by
        fin_cases i
        · exact (hf0 ▸ ho' 0 (by omega)).symm
        · exact (hf1 ▸ ho' 1 (by omega)).symm
        · exact hne_of_mem2911 (v 2) (by simp)
        · exact (hf3 ▸ ho' 3 (by omega)).symm
        · exact (hf4 ▸ ho' 4 (by omega)).symm
      have hyw : ∀ a : Fin 7, y ≠ w a := fun a => by
        fin_cases a
        · have : w 0 ∈ ({{f' 5, f' 6}} : Finset V) := by rw [hf56]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 5 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 6 (by omega)).symm
        · have : w 1 ∈ ({{f' 5, f' 6}} : Finset V) := by rw [hf56]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 5 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 6 (by omega)).symm
        · have : w 2 ∈ ({{f' 7, f' 8}} : Finset V) := by rw [hf78]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 7 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 8 (by omega)).symm
        · have : w 3 ∈ ({{f' 7, f' 8}} : Finset V) := by rw [hf78]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 7 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 8 (by omega)).symm
        · exact hne_of_mem2911 (w 4) (by simp)
        · exact hne_of_mem2911 (w 5) (by simp)
        · exact hne_of_mem2911 (w 6) (by simp)
      have hv0_adj : G.Adj y (v 0) := hf0 ▸ (hb 0 (by omega)).mpr (by decide)
      have hnv1 : ¬ G.Adj y (v 1) := by rw [← hf1, hb 1 (by omega)]; decide
      have hnv3 : ¬ G.Adj y (v 3) := by rw [← hf3, hb 3 (by omega)]; decide
      have hnv4 : ¬ G.Adj y (v 4) := by rw [← hf4, hb 4 (by omega)]; decide
      have ha2 : G.Adj y (f' 2) := (hb 2 (by omega)).mpr (by decide)
      have ha5 : G.Adj y (f' 5) := (hb 5 (by omega)).mpr (by decide)
      have ha6 : G.Adj y (f' 6) := (hb 6 (by omega)).mpr (by decide)
      have ha7 : G.Adj y (f' 7) := (hb 7 (by omega)).mpr (by decide)
      have ha8 : ¬ G.Adj y (f' 8) := by rw [hb 8 (by omega)]; decide
      have ha9 : G.Adj y (f' 9) := (hb 9 (by omega)).mpr (by decide)
      have ha10 : G.Adj y (f' 10) := (hb 10 (by omega)).mpr (by decide)
      have ha11 : ¬ G.Adj y (f' 11) := by rw [hb 11 (by omega)]; decide
      have hw0_adj : G.Adj y (w 0) := by
        have : w 0 ∈ ({{f' 5, f' 6}} : Finset V) := by rw [hf56]; simp
        rcases mem_insert.mp this with h | h
        · exact h ▸ ha5
        · exact (mem_singleton.mp h) ▸ ha6
      have hw1_adj : G.Adj y (w 1) := by
        have : w 1 ∈ ({{f' 5, f' 6}} : Finset V) := by rw [hf56]; simp
        rcases mem_insert.mp this with h | h
        · exact h ▸ ha5
        · exact (mem_singleton.mp h) ▸ ha6
      have hne78 : f' 7 ≠ f' 8 := fun h => by have := hl'.inj 7 (by omega) 8 (by omega) h; omega
      have hw23 : (G.Adj y (w 2) ∧ ¬ G.Adj y (w 3)) ∨ (¬ G.Adj y (w 2) ∧ G.Adj y (w 3)) := by
        have hmem7 : f' 7 ∈ ({{w 2, w 3}} : Finset V) := by rw [← hf78]; simp
        have hmem8 : f' 8 ∈ ({{w 2, w 3}} : Finset V) := by rw [← hf78]; simp
        simp only [mem_insert, mem_singleton] at hmem7 hmem8
        rcases hmem7 with h7 | h7 <;> rcases hmem8 with h8 | h8
        · exact (hne78 (h7.trans h8.symm)).elim
        · left; exact ⟨h7 ▸ ha7, h8 ▸ ha8⟩
        · right; exact ⟨h8 ▸ ha8, h7 ▸ ha7⟩
        · exact (hne78 (h7.trans h8.symm)).elim
      have hall_other : ∀ z ∈ ({{v 2, w 4, w 5, w 6}} : Finset V), z ≠ f' 11 → G.Adj y z := by
        intro z hz hne
        rw [← hf2911] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ha2
        · exact ha9
        · exact ha10
        · exact (hne rfl).elim
      have h11 : f' 11 ∈ ({{v 2, w 4, w 5, w 6}} : Finset V) := by rw [← hf2911]; simp
      simp only [mem_insert, mem_singleton] at h11
      have h2456 : (G.Adj y (v 2) ∧
            ((G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ ¬ G.Adj y (w 6)) ∨
             (G.Adj y (w 4) ∧ ¬ G.Adj y (w 5) ∧ G.Adj y (w 6)) ∨
             (¬ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)))) ∨
          (¬ G.Adj y (v 2) ∧ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)) := by
        rcases h11 with h11 | h11 | h11 | h11
        · right
          refine ⟨h11 ▸ ha11,
            hall_other (w 4) (by simp) (by rw [h11]; exact hwout 4 2),
            hall_other (w 5) (by simp) (by rw [h11]; exact hwout 5 2),
            hall_other (w 6) (by simp) (by rw [h11]; exact hwout 6 2)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 4 2).symm),
            Or.inr (Or.inr ⟨h11 ▸ ha11,
              hall_other (w 5) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              hall_other (w 6) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this)⟩)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 5 2).symm),
            Or.inr (Or.inl ⟨hall_other (w 4) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              h11 ▸ ha11,
              hall_other (w 6) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this)⟩)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 6 2).symm),
            Or.inl ⟨hall_other (w 4) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              hall_other (w 5) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              h11 ▸ ha11⟩⟩
      exact hno1765 y hyv hyw hv0_adj hnv1 hnv3 hnv4 ⟨hw0_adj, hw1_adj, hw23, h2456⟩
    have hl13 : Labelled G (extend r0 12 m) 13 (more f' 12 y) := labelled_more hl' ho'
    have hc5' : ∀ i j : Fin 5, edge (extend r0 12 m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
      intro i j; rw [edge_extend_lt r0 (by omega) (by omega)]; exact seedRowsDom7_c5 _ i j
    have hm_cases : {BIGB_DISJ} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv; exact hsurv
    rcases hm_cases with {BIGB_RCASES}
{BIGB_BRANCHES}
"""

# ------------------------------------------------------------------------------
# MISSED HELPERS (shared by all 4 missed proofs H1.R1.H1 .. H1.R1.H4)
# ------------------------------------------------------------------------------
MISSED_COMMON = r"""
private lemma extendSeq_eq_seedRowsMissed {s : List ℕ} (hs : s.length = 7) :
    ∀ i < 13, extendSeq baseRows 6 s i = seedRowsMissed s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Fintype V] in
private lemma labelled_ordered_missed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 7) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (seedRowsMissed (L.map obs)) 13 f := by
  intro obs
  let s := L.map obs
  let f : ℕ → V := fun i =>
    if h : i < 5 then v ⟨i, h⟩
    else if i = 5 then x
    else L.getD (i - 6) x
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_5 : f 5 = x := by simp [f]
  have hf_ge6 (i : ℕ) (hi : 6 ≤ i) (hi13 : i < 13) : f i = L[i - 6]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, show i ≠ 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 6 < L.length by omega)]
  have hx_ne_v (i : Fin 5) : x ≠ v i := by
    intro h; have had := (ha i (i + 1)).mpr (Or.inl rfl); rw [← h] at had; exact hx _ had
  have hw_ne_v (j : ℕ) (hj : j < 7) (i : Fin 5) : L[j]'(by omega) ≠ v i := by
    intro h; have had := hL_adj (L[j]'(by omega)) (List.getElem_mem _); rw [h] at had; exact hx i had
  have hw_ne_x (j : ℕ) (hj : j < 7) : L[j]'(by omega) ≠ x :=
    (hL_adj (L[j]'(by omega)) (List.getElem_mem _)).ne.symm
  have hs_get (j : ℕ) (hj : j < 7) : s.getD j 0 = obs (L[j]'(by omega)) := by
    dsimp only [s]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L.length by omega)]
  have hobs_lt32 (j : ℕ) (hj : j < 7) : s.getD j 0 < 32 := by
    rw [hs_get j hj]; exact observe_lt_two_pow _ _ 5
  have hrow_ge6 (i : ℕ) (hi : 6 ≤ i) (hi13 : i < 13) : seedRowsMissed s i = s.getD (i - 6) 0 + 32 := by
    have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbit_add32 : ∀ m < 32, ∀ k < 13,
      (m + 32).testBit k = if k < 5 then m.testBit k else if k = 5 then true else false := by
    decide +kernel
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5] at hij
      by_cases hj' : j = 5
      · subst hj'; rw [hf_5] at hij; exact (hx_ne_v _ hij.symm).elim
      · rw [hf_ge6 j (by omega) hj] at hij; exact (hw_ne_v (j - 6) (by omega) _ hij.symm).elim
    · rw [hf_lt5 j hj5] at hij
      by_cases hi' : i = 5
      · subst hi'; rw [hf_5] at hij; exact (hx_ne_v _ hij).elim
      · rw [hf_ge6 i (by omega) hi] at hij; exact (hw_ne_v (i - 6) (by omega) _ hij).elim
    · by_cases hi' : i = 5 <;> by_cases hj' : j = 5
      · omega
      · subst hi'; rw [hf_5, hf_ge6 j (by omega) hj] at hij; exact (hw_ne_x (j - 6) (by omega) hij.symm).elim
      · subst hj'; rw [hf_5, hf_ge6 i (by omega) hi] at hij; exact (hw_ne_x (i - 6) (by omega) hij).elim
      · rw [hf_ge6 i (by omega) hi, hf_ge6 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hL_nd).mp hij; omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsMissed_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · by_cases hj' : j = 5
      · subst hj'; rw [edge_of_lt _ hlt, hf_lt5 i (by omega), hf_5, adj_comm]; simp [seedRowsMissed, hx]
      · rw [edge_of_lt _ hlt, hf_ge6 j (by omega) hj]
        have hrow := hrow_ge6 j (by omega) hj
        have hbit := hbit_add32 (s.getD (j - 6) 0) (hobs_lt32 (j - 6) (by omega)) i hi
        dsimp only [s] at hrow hbit
        rw [hrow, hbit]
        by_cases hi5 : i < 5
        · rw [if_pos hi5, hf_lt5 i hi5, hs_get (j - 6) (by omega)]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ := Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [if_neg hi5]
          by_cases hi' : i = 5
          · subst hi'; rw [if_pos rfl, hf_5]; simp [hL_adj (L[j - 6]'(by omega)) (List.getElem_mem _)]
          · rw [if_neg hi', hf_ge6 i (by omega) hi]
            simp only [Bool.false_eq_true, false_iff]
            intro hadj
            exact no_triangle htf (hL_adj _ (List.getElem_mem _)) (hL_adj _ (List.getElem_mem _)) hadj

omit [Fintype V] in
private lemma labelled_ordered_extendSeq (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 7) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (extendSeq baseRows 6 (L.map obs)) 13 f := by
  intro obs
  obtain ⟨f, hl⟩ := labelled_ordered_missed htf v hv ha x hx L hL_nd hL_len hL_adj
  have heq := extendSeq_eq_seedRowsMissed (s := L.map obs) (by simp [hL_len])
  refine ⟨f, ⟨hl.inj, fun i hi j hj => ?_⟩⟩
  simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj

omit [Fintype V] in
private lemma labelled_missed_seed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 7) (hW_adj : ∀ w ∈ W, G.Adj x w) :
    let s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
    ∃ f : ℕ → V, Labelled G (seedRowsMissed s) 13 f := by
  intro s
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let v' : Fin 5 → V := fun i => v (dih a p.2 i)
  have hv'_inj : Function.Injective v' := hv.comp (dih_inj a p.2)
  have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha _ _).trans (dih_adj a p.2 i j)
  have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a p.2 i)
  let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 7 := by rw [hpermW.length_eq, hW_len]
  have hW'_adj : ∀ w ∈ W', G.Adj x w := fun w hw => hW_adj w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := by
    dsimp only [W', s]
    rw [map_sortByKey, hseq]
    congr 1; rw [List.map_map]
    exact List.map_congr_left fun w _ => observe_dih v a p.2 w (valid_c5_mask htf v ha w)
  rw [← hW'_map_eq]
  exact labelled_ordered_missed htf v' hv'_inj hv'_adj x hx' W' hW'_nd hW'_len hW'_adj

private def checkRound (ft : FTree) (liveFn : ℕ → List (List ℕ)) (r : ℕ) (certs : List (List ℕ × Cert)) : Bool :=
  (liveFn r).all (fun s => (liveFn (r + 1)).contains s || certs.any (fun p => p.1 == s)) &&
  let lKeys := (liveFn r).map maskKey
  certs.all (fun p => verifyAux ft false (liveFn r) lKeys 12 (seedRowsMissed p.1) 13 p.2)

private lemma round_step (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9)
    {ft : FTree} {liveFn : ℕ → List (List ℕ)} {r : ℕ} {certs : List (List ℕ × Cert)}
    (hcheck : checkRound ft liveFn r certs = true) (hprev : RoundInv G (liveFn r)) :
    RoundInv G (liveFn (r + 1)) := by
  unfold checkRound at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hcheck
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  have hcur := hprev v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  rcases hcheck.1 s hcur with hnext | ⟨⟨s', c⟩, hmem, hs'⟩
  · exact hnext
  · subst hs'
    obtain ⟨f, hl⟩ := labelled_missed_seed htf v hv ha x hx W hW_nd hW_len hW_adj
    have hv_ok : verify ft false (liveFn r) 12 (seedRowsMissed s) 13 c = true := hcheck.2 (s, c) hmem
    exact (verify_sound hdeg htf ht (dom := false) (live := liveFn r)
      (by simpa using hprev) (by omega) (seedRowsMissed_c5 s) hl hv_ok).elim

-- Bridges between RoundInv G S and the pure-Mathlib Equiv.Perm (Fin 7) clause in K7.R1.H1.R1!
omit [Fintype V] in
private lemma seedClause_of_roundInv (htf : G.CliqueFree 3) {S : List (List ℕ)}
    (hri : RoundInv G S) :
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ S,
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true := by
  intro v x w hv ha hx hw hwadj ⟨a0, i0, ha0i⟩
  let W := (List.finRange 7).map w
  have hW_nd : W.Nodup := (List.nodup_finRange 7).map hw
  have hW_len : W.length = 7 := by simp [W]
  have hW_adj : ∀ u ∈ W, G.Adj x u := fun u hu => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact hwadj a
  have hW_near : ∃ u ∈ W, ∃ i, G.Adj u (v i) := ⟨w a0, List.mem_map_of_mem (List.mem_finRange a0), i0, ha0i⟩
  have hmemS := hri v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set obs0 := fun u : V => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  set s := canon6 (W.map obs0)
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map obs0)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let obs' := fun u : V => observe G (fun i => v (dih a p.2 ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) u 5
  let L := sortByKey (fun k : Fin 7 => obs' (w k)) (List.finRange 7)
  have hLp : L.Perm (List.finRange 7) := perm_sortByKey _ _
  have hL_len : L.length = 7 := by rw [hLp.length_eq]; simp
  have hL_nd : L.Nodup := hLp.nodup_iff.mpr (List.nodup_finRange 7)
  let g : Fin 7 → Fin 7 := fun k => L[k.val]'(by omega)
  have hg_inj : Function.Injective g := fun k1 k2 h => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have hL_map : L.map (fun k => obs' (w k)) = s := by
    dsimp only [L, s]
    rw [map_sortByKey, hseq]
    congr 1; dsimp only [W]; rw [List.map_map, List.map_map]
    exact List.map_congr_left fun k _ => observe_dih v a p.2 (w k) (valid_c5_mask htf v ha (w k))
  refine ⟨a, p.2, σ, s, hmemS, fun q i => ?_⟩
  have hget : obs' (w (σ q)) = s.getD q.val 0 := by
    rw [← hL_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show q.val < L.length by omega)]
    simp only [Option.map_some, Option.getD_some]
    rfl
  have hb := observe_bit (G := G) (fun j => v (dih a p.2 ⟨j % 5, Nat.mod_lt _ (by decide)⟩)) (w (σ q)) 5 i.val
  have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hm] at hb
  rw [← hget]
  dsimp only [obs']
  simpa [dih, i.isLt] using hb.symm

omit [Fintype V] in
private lemma roundInv_of_seedClause (htf : G.CliqueFree 3) {S : List (List ℕ)}
    (hS_canon : ∀ s ∈ S, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32)
    (hsc : ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ S,
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) :
    RoundInv G S := by
  intro v hv ha x hx W hW_nd hW_len hW_adj ⟨u0, hu0, i0, hu0i⟩
  let w : Fin 7 → V := fun p => W[p.val]'(by omega)
  have hw_inj : Function.Injective w := fun p q h => Fin.ext ((List.Nodup.getElem_inj_iff hW_nd).mp h)
  have hw_adj : ∀ p : Fin 7, G.Adj x (w p) := fun p => hW_adj _ (List.getElem_mem _)
  obtain ⟨idx0, hidx0, rfl⟩ := List.getElem_of_mem hu0
  have hw_near : ∃ p i, G.Adj (w p) (v i) := ⟨⟨idx0, by omega⟩, i0, hu0i⟩
  obtain ⟨a, fl, σ, s, hsS, hspec⟩ := hsc v x w hv ha hx hw_inj hw_adj hw_near
  obtain ⟨hs_len, hs_can, hs_lt32⟩ := hS_canon s hsS
  let obs0 := fun u : V => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  let obs' := fun u : V => observe G (fun i => v (dih a fl ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) u 5
  have hobs_s : ∀ p : Fin 7, obs' (w (σ p)) = s.getD p.val 0 := by
    intro p
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 5
    · rw [Bool.eq_iff_iff, observe_bit]
      have hm : (⟨k % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hm]
      simpa [hk, dih] using hspec p ⟨k, hk⟩
    · have h1 : obs' (w (σ p)) < 2 ^ 5 := observe_lt_two_pow _ _ 5
      have h2 : s.getD p.val 0 < 2 ^ 5 := by
        have hmem : s.getD p.val 0 ∈ s := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p.val < s.length by omega)]
        exact hs_lt32 _ hmem
      rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hW_eq : (List.finRange 7).map w = W := by
    apply List.ext_getElem (by simp [hW_len])
    intro i hi1 _; simp [w]
  have hperm_fin : ((List.finRange 7).map σ).Perm (List.finRange 7) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange 7).map σ.injective) (List.nodup_finRange 7)).mpr
      (fun x => by simp [List.mem_finRange]; exact ⟨σ.symm x, by simp⟩)
  have hperm_W : ((List.finRange 7).map (w ∘ σ)).Perm W := by
    rw [← hW_eq, ← List.map_map]; exact hperm_fin.map w
  have hmap_s : ((List.finRange 7).map (w ∘ σ)).map obs' = s := by
    apply List.ext_getElem (by simp [hs_len])
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    have h1 := hobs_s ⟨i, by simp at hi1; exact hi1⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < s.length by simp at hi1; omega)] at h1
    exact h1
  have hpull : W.map obs' = (W.map obs0).map (pullMask a.val fl) := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => observe_dih v a fl u (valid_c5_mask htf v ha u)
  have hcan : canon6 (W.map obs0) = s := by
    rw [← canon6_dih_inv (fun m hm => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact valid_c5_mask htf v ha u) a fl,
        ← hpull, ← canon6_perm (hperm_W.map obs'), hmap_s, hs_can]
  rw [hcan]; exact hsS
"""

# ------------------------------------------------------------------------------
# PROOF 5: K7.R1.H1.R1.H1 (InitCert + Rounds 0..13 -> live14)
# ------------------------------------------------------------------------------
DATA_M0 = (DATA_DIR / "data_m_r0_13.lean").read_text(encoding="utf-8")
VERIFY_INIT_MISSED = r"""
omit [DecidableRel G.Adj] in
private lemma verifyInit_sound (ht : largestInducedTreeSize G ≤ 9) {live : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInit live rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeq r n xs) (n + rem) f →
      canon6 (xs.reverse ++ chosen) ∈ live := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | T w =>
        rw [verifyInit] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeq] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack5] at h; omega
      | S =>
        rw [verifyInit] at hv
        exact List.contains_iff_mem.mp hv
      | B _ => simp [verifyInit] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | T w =>
      rw [verifyInit] at hv
      have hl0 : Labelled G r n f := labelled_extendSeq_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack5] at h; omega
    | S => simp [verifyInit] at hv
    | B cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInit] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitGo (verifyInit live d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            canon6 ((a :: as).reverse ++ chosen) ∈ live := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitGo] at hgo
            | cons c cs'' =>
              rw [verifyInitGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : (a :: as).reverse ++ chosen = as.reverse ++ (a :: chosen) := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeq (extend r n (a + 32)) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeq, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n (a + 32)) (n + 1) (a :: chosen) (a :: ms) as c f
                  hgo.1 hal hlen_as hxs_cons.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hl'
              · have hsub_ms : ∀ y ∈ a :: as, y ∈ ms := by
                  intro y hy
                  rcases List.mem_cons.mp (hmem y hy) with rfl | hms
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact (ham rfl).elim
                    · have hle1 : a ≤ y := hxs_cons.1 y hy'
                      have ha_ms : a ∈ ms := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left ham
                      have hle2 : y ≤ a := (List.pairwise_cons.mp hal).1 a ha_ms
                      exact (ham (le_antisymm hle1 hle2)).elim
                  · exact hms
                exact ih_al cs'' hgo.2 (List.pairwise_cons.mp hal).2 hsub_ms
        exact aux alpha cs hv ha hsub

private lemma validMasks_drop_mem : ∀ (i : Fin 11), ∀ y ∈ validMasks,
    validMasks.getD i.val 0 ≤ y → y ∈ validMasks.drop i.val := by
  decide +kernel
"""

PAIR_BRANCHES = "\n".join(
    f"      · rw [h] at hhl_rw hxs5_ge ⊢\n"
    f"        exact verifyInit_sound ht 5 _ 8 [{mv}, 5] (validMasks.drop {idx}) xs5 initPairCert{idx} f\n"
    f"          initPair{idx}_ok (hvm_drop_sorted {idx}) hxs5_len hxs5_sorted\n"
    f"          (fun y hy => validMasks_drop_mem {idx} y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw"
    for idx, mv in enumerate([0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20])
)
ROUND_CHAIN_0_13 = "\n".join(
    f"  have r{k+1} := round_step hdeg htf ht round{k}_ok r{k}" for k in range(14)
)
BODY_M0 = MISSED_COMMON + "\n" + VERIFY_INIT_MISSED + "\n" + DATA_M0 + f"""
private lemma round0_inv (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9) :
    RoundInv G (liveSeeds 0) := by
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  let obs0 (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  have hvalid0 : ∀ w ∈ W, obs0 w ∈ validMasks := fun w _ => valid_c5_mask htf v ha w
  by_cases hpair : ∃ w ∈ W, obs0 w ∉ singMasks
  · obtain ⟨w0, hw0, hw0_pair⟩ := hpair
    obtain ⟨a, ha5⟩ := pullMask_pair_to_five (obs0 w0) (hvalid0 w0 hw0) hw0_pair
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_5 : obs w0 = 5 := by rw [hobs_eq, ha5]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 6 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 6 := by rw [hperm_rest.length_eq, hW_rest_len]
    have hW_rest'_sorted : (W_rest'.map obs).Pairwise (· ≤ ·) := by
      dsimp only [W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    cases hW_eq : W_rest' with
    | nil => simp [hW_eq] at hW_rest'_len
    | cons w1 W5 =>
      have hW5_len : W5.length = 5 := by simp [hW_eq] at hW_rest'_len; exact hW_rest'_len
      let L := w0 :: w1 :: W5
      have hpermL : L.Perm W := ((hW_eq ▸ hperm_rest).cons w0).trans hperm0
      have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
      have hL_len : L.length = 7 := by rw [hpermL.length_eq, hW_len]
      have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
      obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
      set m2 := obs w1
      set xs5 := W5.map obs
      have hxs5_len : xs5.length = 5 := by simp [xs5, hW5_len]
      have hpair_cons : (m2 :: xs5).Pairwise (· ≤ ·) := by simpa [hW_eq, m2, xs5] using hW_rest'_sorted
      have hxs5_sorted : xs5.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair_cons).2
      have hxs5_ge : ∀ y ∈ xs5, m2 ≤ y := (List.pairwise_cons.mp hpair_cons).1
      have hxs5_valid : ∀ y ∈ xs5, y ∈ validMasks := by
        intro y hy; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy; exact valid_c5_mask htf v' hv'_adj w
      have hm2_valid : m2 ∈ validMasks := valid_c5_mask htf v' hv'_adj w1
      have hhl_rw : Labelled G (extendSeq (extend (extend baseRows 6 37) 7 (m2 + 32)) 8 xs5) (8 + 5) f := by
        change Labelled G (extendSeq (extend (extend baseRows 6 (obs w0 + 32)) 7 (m2 + 32)) 8 xs5) (8 + 5) f at hl
        rwa [hw0_5] at hl
      have hcanon_eq : canon6 (xs5.reverse ++ [m2, 5]) = canon6 (W.map obs0) := by
        have hp1 : (xs5.reverse ++ [m2, 5]).Perm (5 :: m2 :: xs5) :=
          List.perm_append_comm.trans ((List.Perm.swap 5 m2 []).append (List.reverse_perm xs5))
        have hp2 : (5 :: m2 :: xs5).Perm (W.map obs) := by
          have : 5 :: m2 :: xs5 = L.map obs := by simp [L, hw0_5, m2, xs5]
          rw [this]; exact hpermL.map obs
        have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
          rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
        rw [canon6_perm (hp1.trans hp2), hmap_pull]
        exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
      rw [← hcanon_eq]
      have hvm_drop_sorted : ∀ k : ℕ, (validMasks.drop k).Pairwise (· ≤ ·) := fun _ =>
        (by decide +kernel : validMasks.Pairwise (· ≤ ·)).drop
      have hm2_cases : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 4 ∨ m2 = 5 ∨ m2 = 8 ∨
          m2 = 9 ∨ m2 = 10 ∨ m2 = 16 ∨ m2 = 18 ∨ m2 = 20 := by simpa [validMasks] using hm2_valid
      rcases hm2_cases with h | h | h | h | h | h | h | h | h | h | h
{PAIR_BRANCHES}
  · push Not at hpair
    obtain ⟨w0, hw0, i0, hw0_i⟩ := hW_near
    have hw0_nz : obs0 w0 ≠ 0 := by
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w0 5 i0.val).mpr
        ⟨i0.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i0.isLt] using hw0_i⟩
      dsimp only [obs0] at hz; rw [hz] at hb; simp at hb
    obtain ⟨a, ha1⟩ := pullMask_sing_to_one (obs0 w0) (hpair w0 hw0) hw0_nz
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_1 : obs w0 = 1 := by rw [hobs_eq, ha1]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 6 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 6 := by rw [hperm_rest.length_eq, hW_rest_len]
    let L := w0 :: W_rest'
    have hpermL : L.Perm W := (hperm_rest.cons w0).trans hperm0
    have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
    have hL_len : L.length = 7 := by rw [hpermL.length_eq, hW_len]
    have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
    obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
    set xs6 := W_rest'.map obs
    have hxs6_len : xs6.length = 6 := by simp [xs6, hW_rest'_len]
    have hxs6_sorted : xs6.Pairwise (· ≤ ·) := by
      dsimp only [xs6, W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    have hxs6_sing : ∀ y ∈ xs6, y ∈ singMasks := by
      intro y hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hwW : w ∈ W := hperm0.subset (List.mem_cons_of_mem _ (hperm_rest.subset hw))
      rw [hobs_eq]; exact pullMask_sing a (obs0 w) (hpair w hwW)
    have hhl_rw : Labelled G (extendSeq (extend baseRows 6 33) 7 xs6) (7 + 6) f := by
      change Labelled G (extendSeq (extend baseRows 6 (obs w0 + 32)) 7 xs6) (7 + 6) f at hl
      rwa [hw0_1] at hl
    have hcanon_eq : canon6 (xs6.reverse ++ [1]) = canon6 (W.map obs0) := by
      have hp1 : (xs6.reverse ++ [1]).Perm (1 :: xs6) :=
        List.perm_append_comm.trans ((List.reverse_perm xs6).cons 1)
      have hp2 : (1 :: xs6).Perm (W.map obs) := by
        have : 1 :: xs6 = L.map obs := by simp [L, hw0_1, xs6]
        rw [this]; exact hpermL.map obs
      have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
        rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
      rw [canon6_perm (hp1.trans hp2), hmap_pull]
      exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
    rw [← hcanon_eq]
    have hsm_sorted : singMasks.Pairwise (· ≤ ·) := by decide +kernel
    exact verifyInit_sound ht 6 _ 7 [1] singMasks xs6 initSingCert f
      initSing_ok hsm_sorted hxs6_len hxs6_sorted hxs6_sing hhl_rw

private theorem solve_target : {ns_of(K7_H1_R1)}.H1 := by
  intro V _ _ G _ hdeg ht htf
  have r0 := round0_inv htf ht
{ROUND_CHAIN_0_13}
  exact seedClause_of_roundInv htf r14
"""

# ------------------------------------------------------------------------------
# PROOF 6: K7.R1.H1.R1.H2 (Rounds 14..16: live14 -> live17)
# ------------------------------------------------------------------------------
DATA_M14 = (DATA_DIR / "data_m_r14_16.lean").read_text(encoding="utf-8")
BODY_M14 = MISSED_COMMON + "\n" + DATA_M14 + f"""
private theorem solve_target : {ns_of(K7_H1_R1)}.H2 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  have r2 := round_step hdeg htf ht round1_ok r1
  have r3 := round_step hdeg htf ht round2_ok r2
  exact seedClause_of_roundInv htf r3
"""

# ------------------------------------------------------------------------------
# PROOF 7: K7.R1.H1.R1.H3 (Round 17: live17 -> live18)
# ------------------------------------------------------------------------------
DATA_M17 = (DATA_DIR / "data_m_r17.lean").read_text(encoding="utf-8")
BODY_M17 = MISSED_COMMON + "\n" + DATA_M17 + f"""
private theorem solve_target : {ns_of(K7_H1_R1)}.H3 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  exact seedClause_of_roundInv htf r1
"""

# ------------------------------------------------------------------------------
# PROOF 8: K7.R1.H1.R1.H4 (Round 18: live18 -> False)
# ------------------------------------------------------------------------------
DATA_M18 = (DATA_DIR / "data_m_r18.lean").read_text(encoding="utf-8")
BODY_M18 = MISSED_COMMON + "\n" + DATA_M18 + f"""
private theorem solve_target : {ns_of(K7_H1_R1)}.H4 := by
  intro V _ _ G _ hdeg ht htf hsc v x w hv ha hx hw hwadj ⟨a0, i0, ha0i⟩
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  let W := (List.finRange 7).map w
  have hmem := r1 v hv ha x hx W ((List.nodup_finRange 7).map hw) (by simp [W])
    (fun u hu => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact hwadj a)
    ⟨w a0, List.mem_map_of_mem (List.mem_finRange a0), i0, ha0i⟩
  simp [liveSeeds] at hmem
"""

SPECS = [
    (f"{K7_R1}.H2.lean", mod_of(K7_R1), f"{ns_of(K7_R1)}.H2", "Conjecture 199 k = 7 dominating pentagons, intersection size 1.", BODY_H2),
    (f"{K7_R1}.H3.lean", mod_of(K7_R1), f"{ns_of(K7_R1)}.H3", "Conjecture 199 k = 7 dominating pentagons, intersection size 2 non-extremal seeds.", BODY_H3),
    (f"{K7_H4_R1}.H1.lean", mod_of(K7_H4_R1), f"{ns_of(K7_H4_R1)}.H1", "Conjecture 199 k = 7 dominating pentagons, extremal seed [2,2,8,8,10,10,10] child mask 1765.", BODY_H4_H1),
    (f"{K7_H4_R1}.H2.lean", mod_of(K7_H4_R1), f"{ns_of(K7_H4_R1)}.H2", "Conjecture 199 k = 7 dominating pentagons, extremal seed [2,2,8,8,10,10,10] other 23 masks.", BODY_H4_H2),
    (f"{K7_H1_R1}.H1.lean", mod_of(K7_H1_R1), f"{ns_of(K7_H1_R1)}.H1", "Conjecture 199 k = 7 missed pentagons: initial 10-trees and rounds 0..13 -> 12 live seeds.", BODY_M0),
    (f"{K7_H1_R1}.H2.lean", mod_of(K7_H1_R1), f"{ns_of(K7_H1_R1)}.H2", "Conjecture 199 k = 7 missed pentagons: rounds 14..16 (12 -> 4 live seeds).", BODY_M14),
    (f"{K7_H1_R1}.H3.lean", mod_of(K7_H1_R1), f"{ns_of(K7_H1_R1)}.H3", "Conjecture 199 k = 7 missed pentagons: round 17 (4 -> 1 live seed).", BODY_M17),
    (f"{K7_H1_R1}.H4.lean", mod_of(K7_H1_R1), f"{ns_of(K7_H1_R1)}.H4", "Conjecture 199 k = 7 missed pentagons: round 18 (1 -> 0 live seeds).", BODY_M18),
]

for fname, pmod, tstmt, desc, body in SPECS:
    code = wrap_proof(pmod, tstmt, desc, body)
    assert '"' not in code, f"Double quote in {fname}!"
    assert "sorry" not in code, f"sorry in {fname}!"
    p = OUT_PROOFS / fname
    p.write_text(code, encoding="utf-8")
    sz = len(code.encode())
    flag = "OK" if sz <= 524288 else "OVER 512 KiB!!"
    print(f"{fname}: {sz:6d} bytes ({sz/1024:5.1f} KiB) [{flag}]")
