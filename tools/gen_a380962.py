#!/usr/bin/env python3
"""
Generate proofs/oeis-a380962.lean for lefttosolve.com (OMA.S_oeis_a380962.main).
Zero sorry, zero native_decide, zero double quotes, standard axioms only.
"""
from fractions import Fraction
import math
from pathlib import Path

# ============================================================================
# 1. Hyperplane arrangement, D_4 symmetry, 206 flats, 42 orbits
# ============================================================================

forms = [
    (1, 0, 0, 0, 0),
    (0, 1, 0, 0, 0),
    (0, 0, 1, 0, 0),
    (0, 0, 0, 1, 0),
    (-1, -1, 0, 0, 1),
    (0, -1, -1, 0, 1),
    (0, 0, -1, -1, 1),
    (-1, 0, 0, -1, 1),
]
pairs = [(i, j) for i in range(8) for j in range(i + 1, 8)]
assert len(pairs) == 28
eqs = [tuple(forms[i][k] - forms[j][k] for k in range(5)) for i, j in pairs]

d4_perms = [
    (0, 1, 2, 3),  # 0: id
    (1, 2, 3, 0),  # 1: rot90
    (2, 3, 0, 1),  # 2: rot180
    (3, 0, 1, 2),  # 3: rot270
    (0, 3, 2, 1),  # 4: flip02
    (3, 2, 1, 0),  # 5: flip03
    (2, 1, 0, 3),  # 6: flip13
    (1, 0, 3, 2),  # 7: flip01
]
d4_inv = [
    next(h for h, q in enumerate(d4_perms) if tuple(p[q[j]] for j in range(4)) == (0, 1, 2, 3))
    for p in d4_perms
]
# d4_mul[g1][g2] = h such that d4Vec g1 (d4Vec g2 c) = d4Vec h c
# Note: (d4Vec g2 c)[i] = c[p2[i]], so (d4Vec g1 (d4Vec g2 c))[i] = c[p2[p1[i]]]
d4_mul = [
    [
        next(h for h, r in enumerate(d4_perms) if tuple(d4_perms[g2][d4_perms[g1][i]] for i in range(4)) == r)
        for g2 in range(8)
    ]
    for g1 in range(8)
]

side_of = {(0, 1): 4, (1, 0): 4, (1, 2): 5, (2, 1): 5, (2, 3): 6, (3, 2): 6, (3, 0): 7, (0, 3): 7}
d4_perm8 = []
for p in d4_perms:
    q8 = list(p) + [
        side_of[(p[0], p[1])],
        side_of[(p[1], p[2])],
        side_of[(p[2], p[3])],
        side_of[(p[3], p[0])],
    ]
    d4_perm8.append(tuple(q8))

pair_idx = {pair: idx for idx, pair in enumerate(pairs)}
act_pair = []
for g in range(8):
    q8 = d4_perm8[g]
    ap = []
    for i, j in pairs:
        a, b = q8[i], q8[j]
        if a > b:
            a, b = b, a
        ap.append(pair_idx[(a, b)])
    act_pair.append(tuple(ap))

for g in range(8):
    p = d4_perms[g]
    for e_i, e in enumerate(eqs):
        r = [0, 0, 0, 0, e[4]]
        for k in range(4):
            r[p[k]] = e[k]
        target = eqs[act_pair[g][e_i]]
        assert tuple(r) == target or tuple(-v for v in r) == target

def rref(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    m = len(M)
    if m == 0:
        return ()
    n = len(M[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][k] - f * M[r][k] for k in range(n)]
        r += 1
    return tuple(tuple(row) for row in M[:r])

flats = {(): 0}
queue = [()]
while queue:
    B = queue.pop()
    for e in eqs:
        B2 = rref(list(B) + [e])
        if any(row == (0, 0, 0, 0, 1) for row in B2):
            continue
        if B2 not in flats:
            flats[B2] = len(flats)
            queue.append(B2)

def contains(B1, B2):
    return rref(list(B1) + list(B2)) == B2

flat_list = sorted(flats.keys(), key=lambda B: (len(B), B))
flat_idx = {B: i for i, B in enumerate(flat_list)}
assert len(flat_list) == 206

mu = {}
for B in flat_list:
    if len(B) == 0:
        mu[B] = 1
    else:
        mu[B] = -sum(mu[A] for A in flat_list if len(A) < len(B) and contains(A, B))

def to_int_rows(B):
    out = []
    for row in B:
        den = 1
        for x in row:
            den = math.lcm(den, x.denominator)
        ir = tuple(int(x * den) for x in row)
        for v in ir:
            if v != 0:
                if v < 0:
                    ir = tuple(-x for x in ir)
                break
        out.append(ir)
    return out

def act_row(g, r):
    p = d4_perms[g]
    nr = [0, 0, 0, 0, r[4]]
    for i in range(4):
        nr[p[i]] = r[i]
    return tuple(nr)

def act_flat(B, g):
    p = d4_perms[g]
    rows = []
    for row in B:
        nr = [Fraction(0)] * 5
        for i in range(4):
            nr[p[i]] = row[i]
        nr[4] = row[4]
        rows.append(nr)
    return rref(rows)

def act_mask(g, m):
    res = 0
    for e in range(28):
        if (m >> act_pair[g][e]) & 1:
            res |= (1 << e)
    return res

flat_masks = []
for B in flat_list:
    mask = 0
    for e_i, e in enumerate(eqs):
        if rref(list(B) + [e]) == B:
            mask |= (1 << e_i)
    flat_masks.append(mask)

for B in flat_list:
    k = flat_idx[B]
    for g in range(8):
        B2 = act_flat(B, g)
        k2 = flat_idx[B2]
        assert act_mask(d4_inv[g], flat_masks[k]) == flat_masks[k2]

PREFERRED_REPS = [
    [],
    [(1, -1, 0, 0, 0)],
    [(1, 0, -1, 0, 0)],
    [(2, 1, 0, 0, -1)],
    [(1, 1, 1, 0, -1)],
    [(1, 1, -1, -1, 0)],
    [(1, -1, 0, 0, 0), (0, 0, 1, -1, 0)],
    [(1, 0, -1, 0, 0), (0, 1, 0, -1, 0)],
    [(1, 0, 0, -1, 0), (0, 1, 1, -2, 0)],
    [(3, 0, -1, 1, -1), (0, 3, 2, -2, -1)],
    [(2, 0, 0, 1, -1), (0, 2, 2, -1, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1)],
    [(1, 0, 0, 2, -1), (0, 0, 1, 2, -1)],
    [(3, 0, 0, 0, -1), (0, 0, 0, 3, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1)],
    [(1, 0, 0, 2, -1), (0, 1, 1, -2, 0)],
    [(1, 0, 0, 2, -1), (0, 0, 1, -1, 0)],
    [(1, 0, 0, 2, -1), (0, 1, -1, 0, 0)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0)],
    [(1, 0, 0, 2, -1), (0, 2, 1, 0, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 2, 0, -1)],
    [(1, 0, 0, -1, 0), (0, 0, 1, -1, 0)],
    [(1, 1, 0, 1, -1), (0, 0, 1, -1, 0)],
    [(1, 0, -1, 0, 0), (0, 1, 1, 1, -1)],
    [(1, -1, 0, 0, 0), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, 2, -1)],
    [(1, 0, 0, -1, 0), (0, 1, 0, -4, 1), (0, 0, 1, 2, -1)],
    [(3, 0, 0, 3, -2), (0, 3, 0, -6, 1), (0, 0, 1, 2, -1)],
    [(2, 0, 0, 1, -1), (0, 2, 0, -5, 1), (0, 0, 1, 2, -1)],
    [(1, 0, 0, 5, -2), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -1, 0)],
    [(3, 0, 0, 0, -1), (0, 3, 3, 0, -2), (0, 0, 0, 3, -1)],
    [(1, 0, 0, -1, 0), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)],
    [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 2, 1, -1)],
    [(3, 0, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1), (0, 0, 2, 1, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 2, 1, -1)],
    [(3, 0, 0, 0, -1), (0, 1, 2, 0, -1), (0, 0, 0, 3, -1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -4, 1)],
    [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)],
    [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)],
    [(3, 0, 0, 0, -1), (0, 3, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)],
]
assert len(PREFERRED_REPS) == 42

orb_B = [rref(rows) for rows in PREFERRED_REPS]
for oid, B in enumerate(orb_B):
    assert B in flat_idx
    assert to_int_rows(B) == PREFERRED_REPS[oid]

covered = set()
flat_orb = [0] * 206
flat_sym = [0] * 206
orb_rep = [flat_idx[B] for B in orb_B]
orb_rows = [PREFERRED_REPS[oid] for oid in range(42)]
orb_masks = [flat_masks[flat_idx[B]] for B in orb_B]
orb_mu = [mu[B] for B in orb_B]
orb_weight = []
for oid, B in enumerate(orb_B):
    members = set()
    for g in range(8):
        X = act_flat(B, g)
        k = flat_idx[X]
        if k not in members:
            members.add(k)
            assert k not in covered
            covered.add(k)
            flat_orb[k] = oid
            flat_sym[k] = g
            assert act_mask(g, flat_masks[k]) == orb_masks[oid]
    orb_weight.append(len(members) * orb_mu[oid])
assert len(covered) == 206

# Precompute orbActFlat[g][oid] = k such that act_mask(g, orb_masks[oid]) == flat_masks[k]
orb_act_flat = []
for g in range(8):
    row = []
    for oid in range(42):
        m = act_mask(g, orb_masks[oid])
        k = flat_masks.index(m)
        row.append(k)
    orb_act_flat.append(row)

# Verify act_mask(g1, act_mask(g2, m)) == act_mask(d4_mul[g1][g2], m)
for g1 in range(8):
    for g2 in range(8):
        for oid in range(42):
            assert act_mask(g1, act_mask(g2, orb_masks[oid])) == act_mask(d4_mul[g1][g2], orb_masks[oid])

def first_nz(v):
    for i, x in enumerate(v):
        if x != 0: return i
    return -1

def elim_one(r, v):
    p = first_nz(r)
    if p == -1 or v[p] == 0: return v
    d, c = r[p], v[p]
    return tuple(d * v[k] - c * r[k] for k in range(5))

def elim_tri(tri, v):
    for r in tri: v = elim_one(r, v)
    return v

def build_tri(rows):
    tri = []
    for r in rows:
        w = elim_tri(tri, r)
        if w != (0, 0, 0, 0, 0): tri.append(w)
    return tri

orb_basis = []
for oid in range(42):
    mask = orb_masks[oid]
    basis, tri = [], []
    for e_i in range(28):
        if (mask >> e_i) & 1:
            w = elim_tri(tri, eqs[e_i])
            if w != (0, 0, 0, 0, 0):
                basis.append(e_i); tri.append(w)
    assert len(basis) == len(orb_rows[oid])
    t = build_tri([eqs[e] for e in basis])
    for r in orb_rows[oid]:
        assert elim_tri(t, r) == (0, 0, 0, 0, 0)
    orb_basis.append(basis)

next_flat = []
for oid in range(42):
    B = orb_B[oid]
    rows = orb_rows[oid]
    row_nf = []
    for e_i, e in enumerate(eqs):
        if (orb_masks[oid] >> e_i) & 1:
            row_nf.append(None)
        else:
            B2 = rref(list(B) + [e])
            w = elim_tri(rows, e)
            if any(row == (0, 0, 0, 0, 1) for row in B2):
                assert w[:4] == (0, 0, 0, 0) and w[4] != 0
                row_nf.append(None)
            else:
                m = flat_idx[B2]
                assert len(orb_rows[flat_orb[m]]) == len(rows) + 1
                tri2 = rows + [w]
                g_m = flat_sym[m]
                for mr in orb_rows[flat_orb[m]]:
                    assert elim_tri(tri2, act_row(g_m, mr)) == (0, 0, 0, 0, 0)
                row_nf.append(m)
    next_flat.append(row_nf)

# ============================================================================
# 2. Exact polynomial factorizations of P(x) for the 8 factor lemmas
# ============================================================================

def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0: res.pop()
    return res

def poly_divmod(a, b):
    a, b = list(a), list(b)
    while len(a) > 1 and a[-1] == 0: a.pop()
    while len(b) > 1 and b[-1] == 0: b.pop()
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        assert a[i + len(b) - 1] % b[-1] == 0
        c_ = a[i + len(b) - 1] // b[-1]
        q[i] = c_
        for j in range(len(b)): a[i + j] -= c_ * b[j]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return q, a

def diff_poly(d):
    p = [0] * (d + 1); p[0] = 1; p[d] = -1; return p

rec_c = {
    1: -2, 2: -3, 3: -2, 4: 0, 5: 3, 6: 6, 7: 8, 8: 9, 9: 7, 10: 3,
    11: -4, 12: -10, 13: -15, 14: -16, 15: -14, 16: -8, 17: 0, 18: 8,
    19: 14, 20: 16, 21: 15, 22: 10, 23: 4, 24: -3, 25: -7, 26: -9,
    27: -8, 28: -6, 29: -3, 30: 0, 31: 2, 32: 3, 33: 2, 34: 1
}
P_poly = [0] * 35
P_poly[0] = 1
for k, v in rec_c.items(): P_poly[k] = -v

FACTORS = [
    ("D1_5",     poly_mul(poly_mul(poly_mul(diff_poly(1), diff_poly(1)), poly_mul(diff_poly(1), diff_poly(1))), diff_poly(1))),
    ("D1_D2_3",  poly_mul(diff_poly(1), poly_mul(diff_poly(2), poly_mul(diff_poly(2), diff_poly(2))))),
    ("D1_D4_2",  poly_mul(diff_poly(1), poly_mul(diff_poly(4), diff_poly(4)))),
    ("D3_3",     poly_mul(diff_poly(3), poly_mul(diff_poly(3), diff_poly(3)))),
    ("D3_D6",    poly_mul(diff_poly(3), diff_poly(6))),
    ("D1_D5",    poly_mul(diff_poly(1), diff_poly(5))),
    ("D1_D7",    poly_mul(diff_poly(1), diff_poly(7))),
    ("D1_D8",    poly_mul(diff_poly(1), diff_poly(8))),
]
QUOTIENTS = {}
for name, D in FACTORS:
    q, rem = poly_divmod(P_poly, D)
    assert rem == [0]
    QUOTIENTS[name] = (D, q)

def fmt_lincomb(poly, var_fmt):
    terms = []
    for k, coeff in enumerate(poly):
        if coeff == 0: continue
        t = var_fmt(k)
        if not terms:
            if coeff == 1: terms.append(t)
            elif coeff == -1: terms.append(f"-{t}")
            else: terms.append(f"{coeff} * {t}")
        else:
            if coeff == 1: terms.append(f"+ {t}")
            elif coeff == -1: terms.append(f"- {t}")
            elif coeff > 0: terms.append(f"+ {coeff} * {t}")
            else: terms.append(f"- {-coeff} * {t}")
    return " ".join(terms) if terms else "0"

def fmt_vec5(v):
    return f"({v[0]}, {v[1]}, {v[2]}, {v[3]}, {v[4]})"

def fmt_list(xs):
    return "[" + ", ".join(xs) + "]"

# ============================================================================
# 3. Emit Lean 4 file
# ============================================================================

lines = []
W = lines.append

W("import OMAStatements.S_oeis_a380962")
W("")
W("namespace A380962Proof")
W("")
W("-- ============================================================================")
W("-- Part 1: Reduction from Fin 8 placements to 4 corner parameters and 8 * a n")
W("-- ============================================================================")
W("")
W("abbrev Vec4 := ℕ × ℕ × ℕ × ℕ")
W("abbrev Vec5 := ℤ × ℤ × ℤ × ℤ × ℤ")
W("")
W("def Valid (n : ℕ) (c : Vec4) : Prop :=")
W("  0 < c.1 ∧ 0 < c.2.1 ∧ 0 < c.2.2.1 ∧ 0 < c.2.2.2 ∧")
W("  c.1 + c.2.1 < n ∧ c.2.1 + c.2.2.1 < n ∧ c.2.2.1 + c.2.2.2 < n ∧ c.2.2.2 + c.1 < n")
W("")
W("instance (n : ℕ) (c : Vec4) : Decidable (Valid n c) := by")
W("  unfold Valid; infer_instance")
W("")
W("def toPlacement (n : ℕ) (c : Vec4) (i : Fin 8) : ℕ :=")
W("  match i.val with")
W("  | 0 => c.1")
W("  | 1 => c.2.1")
W("  | 2 => c.2.2.1")
W("  | 3 => c.2.2.2")
W("  | 4 => n - c.1 - c.2.1")
W("  | 5 => n - c.2.1 - c.2.2.1")
W("  | 6 => n - c.2.2.1 - c.2.2.2")
W("  | _ => n - c.2.2.2 - c.1")
W("")
W("def Box (n : ℕ) : Finset Vec4 :=")
W("  (Finset.Ioo 0 n ×ˢ (Finset.Ioo 0 n ×ˢ (Finset.Ioo 0 n ×ˢ Finset.Ioo 0 n))).filter (fun c => Valid n c)")
W("")
W("lemma mem_Box {n : ℕ} {c : Vec4} : c ∈ Box n ↔ Valid n c := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩")
W("  simp only [Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]")
W("  unfold Valid; dsimp only")
W("  constructor <;> intro h <;> omega")
W("")
W("def Good (n : ℕ) : Finset Vec4 :=")
W("  (Box n).filter (fun c => Function.Injective (toPlacement n c))")
W("")
W("lemma mem_Good {n : ℕ} {c : Vec4} : c ∈ Good n ↔ Valid n c ∧ Function.Injective (toPlacement n c) := by")
W("  simp only [Good, Finset.mem_filter, mem_Box]")
W("")
W("lemma ncard_eq_card_Good (n : ℕ) :")
W("    {f : Fin 8 → ℕ | OMA.S_oeis_a380962.IsPlacement n f}.ncard = (Good n).card := by")
W("  have himg : (Good n : Set Vec4).image (toPlacement n) =")
W("      {f : Fin 8 → ℕ | OMA.S_oeis_a380962.IsPlacement n f} := by")
W("    ext f")
W("    simp only [Set.mem_image, Finset.mem_coe, mem_Good, Set.mem_setOf_eq,")
W("      OMA.S_oeis_a380962.IsPlacement]")
W("    constructor")
W("    · rintro ⟨⟨c0, c1, c2, c3⟩, ⟨hc, hinj⟩, rfl⟩")
W("      dsimp only [Valid] at hc")
W("      refine ⟨?_, hinj, ?_, ?_, ?_, ?_⟩")
W("      · intro i; fin_cases i <;> simp [toPlacement] <;> omega")
W("      · simp [toPlacement]; omega")
W("      · simp [toPlacement]; omega")
W("      · simp [toPlacement]; omega")
W("      · simp [toPlacement]; omega")
W("    · rintro ⟨hpos, hinj, h0, h1, h2, h3⟩")
W("      refine ⟨(f 0, f 1, f 2, f 3), ⟨?_, ?_⟩, ?_⟩")
W("      · have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2; have p3 := hpos 3")
W("        have p4 := hpos 4; have p5 := hpos 5; have p6 := hpos 6; have p7 := hpos 7")
W("        dsimp only [Valid]; omega")
W("      · have heq : toPlacement n (f 0, f 1, f 2, f 3) = f := by")
W("          funext i; fin_cases i <;> simp [toPlacement] <;> omega")
W("        rw [heq]; exact hinj")
W("      · funext i; fin_cases i <;> simp [toPlacement] <;> omega")
W("  have hinjOn : Set.InjOn (toPlacement n) (Good n : Set Vec4) := by")
W("    intro c₁ _ c₂ _ h")
W("    have h0 := congr_fun h 0; have h1 := congr_fun h 1")
W("    have h2 := congr_fun h 2; have h3 := congr_fun h 3")
W("    simp only [toPlacement] at h0 h1 h2 h3")
W("    rcases c₁ with ⟨a0, a1, a2, a3⟩; rcases c₂ with ⟨b0, b1, b2, b3⟩")
W("    simp_all")
W("  rw [← himg, Set.ncard_image_of_injOn hinjOn, Set.ncard_coe_finset]")
W("")
W("def d4Vec (g : Fin 8) (c : Vec4) : Vec4 :=")
W("  match g.val with")
W("  | 0 => (c.1, c.2.1, c.2.2.1, c.2.2.2)")
W("  | 1 => (c.2.1, c.2.2.1, c.2.2.2, c.1)")
W("  | 2 => (c.2.2.1, c.2.2.2, c.1, c.2.1)")
W("  | 3 => (c.2.2.2, c.1, c.2.1, c.2.2.1)")
W("  | 4 => (c.1, c.2.2.2, c.2.2.1, c.2.1)")
W("  | 5 => (c.2.2.2, c.2.2.1, c.2.1, c.1)")
W("  | 6 => (c.2.2.1, c.2.1, c.1, c.2.2.2)")
W("  | _ => (c.2.1, c.1, c.2.2.2, c.2.2.1)")
W("")
W("def d4Vec5 (g : Fin 8) (x : Vec5) : Vec5 :=")
W("  match g.val with")
W("  | 0 => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)")
W("  | 1 => (x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2)")
W("  | 2 => (x.2.2.1, x.2.2.2.1, x.1, x.2.1, x.2.2.2.2)")
W("  | 3 => (x.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.2)")
W("  | 4 => (x.1, x.2.2.2.1, x.2.2.1, x.2.1, x.2.2.2.2)")
W("  | 5 => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, x.2.2.2.2)")
W("  | 6 => (x.2.2.1, x.2.1, x.1, x.2.2.2.1, x.2.2.2.2)")
W("  | _ => (x.2.1, x.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)")
W("")
W("def d4Row (g : Fin 8) (r : Vec5) : Vec5 :=")
W("  match g.val with")
for g, p in enumerate(d4_perms):
    slots = ["r.1", "r.2.1", "r.2.2.1", "r.2.2.2.1"]
    inv_slots = [slots[p.index(j)] for j in range(4)]
    pat = f"{g}" if g < 7 else "_"
    W(f"  | {pat} => ({inv_slots[0]}, {inv_slots[1]}, {inv_slots[2]}, {inv_slots[3]}, r.2.2.2.2)")
W("")
W("def d4Inv (g : Fin 8) : Fin 8 :=")
W("  match g.val with")
for g in range(8):
    pat = f"{g}" if g < 7 else "_"
    W(f"  | {pat} => ⟨{d4_inv[g]}, by decide⟩")
W("")
W("def d4Mul (g1 g2 : Fin 8) : Fin 8 :=")
W("  match g1.val, g2.val with")
for g1 in range(8):
    p1 = f"{g1}" if g1 < 7 else "_"
    for g2 in range(8):
        p2 = f"{g2}" if g2 < 7 else "_"
        W(f"  | {p1}, {p2} => ⟨{d4_mul[g1][g2]}, by decide⟩")
W("")
W("def d4Perm8 (g : Fin 8) (i : Fin 8) : Fin 8 :=")
W("  match g.val, i.val with")
for g in range(8):
    gp = f"{g}" if g < 7 else "_"
    for i in range(8):
        ip = f"{i}" if i < 7 else "_"
        W(f"  | {gp}, {ip} => ⟨{d4_perm8[g][i]}, by decide⟩")
W("")
W("lemma d4Vec_inv (g : Fin 8) (c : Vec4) : d4Vec (d4Inv g) (d4Vec g c) = c := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl")
W("")
W("lemma d4Vec_inv' (g : Fin 8) (c : Vec4) : d4Vec g (d4Vec (d4Inv g) c) = c := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl")
W("")
W("lemma d4Vec_valid {n : ℕ} (g : Fin 8) {c : Vec4} (hc : Valid n c) : Valid n (d4Vec g c) := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩; dsimp only [Valid] at hc ⊢")
W("  fin_cases g <;> simp [d4Vec] <;> omega")
W("")
W("lemma toPlacement_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) (i : Fin 8) :")
W("    toPlacement n (d4Vec g c) i = toPlacement n c (d4Perm8 g i) := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩")
W("  fin_cases g <;> fin_cases i <;> first | rfl | exact Nat.sub_right_comm ..")
W("")
W("lemma d4Perm8_inv (g : Fin 8) (i : Fin 8) : d4Perm8 (d4Inv g) (d4Perm8 g i) = i := by")
W("  revert g i; decide")
W("")
W("lemma d4Perm8_inj (g : Fin 8) : Function.Injective (d4Perm8 g) := by")
W("  intro i j h; have := congr_arg (d4Perm8 (d4Inv g)) h; simpa [d4Perm8_inv] using this")
W("")
W("lemma d4Vec_mem_Good {n : ℕ} (g : Fin 8) {c : Vec4} (hc : c ∈ Good n) : d4Vec g c ∈ Good n := by")
W("  rw [mem_Good] at hc ⊢")
W("  refine ⟨d4Vec_valid g hc.1, ?_⟩")
W("  intro i j h")
W("  rw [toPlacement_d4Vec, toPlacement_d4Vec] at h")
W("  exact d4Perm8_inj g (hc.2 h)")
W("")
W("def CanonGood (n : ℕ) : Finset Vec4 :=")
W("  (Good n).filter (fun c => c.1 < c.2.1 ∧ c.1 < c.2.2.1 ∧ c.1 < c.2.2.2 ∧ c.2.1 < c.2.2.2)")
W("")
W("lemma card_Good_eq_eight_mul (n : ℕ) : (Good n).card = 8 * (CanonGood n).card := by")
W("  have hbij : ((Finset.univ : Finset (Fin 8)) ×ˢ CanonGood n).card = (Good n).card := by")
W("    apply Finset.card_bij (fun p _ => d4Vec p.1 p.2)")
W("    · intro p hp")
W("      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter] at hp")
W("      exact d4Vec_mem_Good p.1 hp.1")
W("    · intro p₁ hp₁ p₂ hp₂ heq")
W("      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter] at hp₁ hp₂")
W("      rcases p₁ with ⟨g₁, ⟨a0, a1, a2, a3⟩⟩; rcases p₂ with ⟨g₂, ⟨b0, b1, b2, b3⟩⟩")
W("      have h1 := hp₁.2; have h2 := hp₂.2; dsimp only at h1 h2")
W("      have hg : g₁ = g₂ := by")
W("        fin_cases g₁ <;> fin_cases g₂ <;> simp only [d4Vec, Prod.mk.injEq] at heq <;> first | rfl | omega")
W("      subst hg")
W("      have hc : (a0, a1, a2, a3) = (b0, b1, b2, b3) := by")
W("        have := congr_arg (d4Vec (d4Inv g₁)) heq")
W("        simpa [d4Vec_inv] using this")
W("      exact Prod.ext rfl hc")
W("    · intro c hc")
W("      have hinj := (mem_Good.mp hc).2")
W("      have h01 : c.1 ≠ c.2.1 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have h02 : c.1 ≠ c.2.2.1 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨2, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have h03 : c.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have h12 : c.2.1 ≠ c.2.2.1 := fun h => by have := hinj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨2, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have h13 : c.2.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have h23 : c.2.2.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨2, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this")
W("      have hex : ∃ g : Fin 8, (d4Vec g c).1 < (d4Vec g c).2.1 ∧ (d4Vec g c).1 < (d4Vec g c).2.2.1 ∧")
W("          (d4Vec g c).1 < (d4Vec g c).2.2.2 ∧ (d4Vec g c).2.1 < (d4Vec g c).2.2.2 := by")
W("        rcases c with ⟨c0, c1, c2, c3⟩; dsimp only at h01 h02 h03 h12 h13 h23 ⊢")
W("        by_cases c01 : c0 < c1 <;> by_cases c02 : c0 < c2 <;> by_cases c03 : c0 < c3 <;>")
W("          by_cases c12 : c1 < c2 <;> by_cases c13 : c1 < c3 <;> by_cases c23 : c2 < c3")
W("        all_goals first")
W("          | exact ⟨⟨0, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨1, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨2, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨3, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨4, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨5, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨6, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | exact ⟨⟨7, by decide⟩, by simp [d4Vec]; omega⟩")
W("          | omega")
W("      rcases hex with ⟨g, hg⟩")
W("      refine ⟨(d4Inv g, d4Vec g c), ?_, d4Vec_inv g c⟩")
W("      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter]")
W("      exact ⟨d4Vec_mem_Good g hc, hg⟩")
W("  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]")
W("")
W("lemma eight_mul_a (n : ℕ) : (8 : ℤ) * OMA.S_oeis_a380962.a n = ((Good n).card : ℤ) := by")
W("  unfold OMA.S_oeis_a380962.a")
W("  rw [ncard_eq_card_Good, card_Good_eq_eight_mul, Nat.mul_div_cancel_left _ (by omega : 0 < 8)]")
W("  push_cast; ring")
W("")

# ============================================================================
# Part 2: Inclusion-Exclusion over 206 Flats & Collapse to 42 D_4 Orbits
# ============================================================================
W("-- ============================================================================")
W("-- Part 2: Inclusion-Exclusion over 206 Flats & Collapse to 42 D_4 Orbits")
W("-- ============================================================================")
W("")
W("def dot5 (r x : Vec5) : ℤ :=")
W("  r.1 * x.1 + r.2.1 * x.2.1 + r.2.2.1 * x.2.2.1 + r.2.2.2.1 * x.2.2.2.1 + r.2.2.2.2 * x.2.2.2.2")
W("")
W("def toVec5 (n : ℕ) (c : Vec4) : Vec5 :=")
W("  ((c.1 : ℤ), (c.2.1 : ℤ), (c.2.2.1 : ℤ), (c.2.2.2 : ℤ), (n : ℤ))")
W("")
W("lemma toVec5_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) : toVec5 n (d4Vec g c) = d4Vec5 g (toVec5 n c) := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl")
W("")
W("lemma dot5_d4Row (g : Fin 8) (r x : Vec5) : dot5 (d4Row g r) x = dot5 r (d4Vec5 g x) := by")
W("  rcases r with ⟨r0, r1, r2, r3, r4⟩; rcases x with ⟨x0, x1, x2, x3, x4⟩")
W("  fin_cases g <;> simp [d4Row, d4Vec5, dot5] <;> ring")
W("")
W("def pairVec (e : Fin 28) : Vec5 :=")
W("  match e.val with")
for idx, e in enumerate(eqs):
    pat = f"{idx}" if idx < 27 else "_"
    W(f"  | {pat} => {fmt_vec5(e)}")
W("")
W("def pairEndpoints (e : Fin 28) : Fin 8 × Fin 8 :=")
W("  match e.val with")
for idx, (i, j) in enumerate(pairs):
    pat = f"{idx}" if idx < 27 else "_"
    W(f"  | {pat} => (⟨{i}, by decide⟩, ⟨{j}, by decide⟩)")
W("")
W("def actPair (g : Fin 8) (e : Fin 28) : Fin 28 :=")
W("  match g.val, e.val with")
for g in range(8):
    gp = f"{g}" if g < 7 else "_"
    for e_i in range(28):
        ep = f"{e_i}" if e_i < 27 else "_"
        W(f"  | {gp}, {ep} => ⟨{act_pair[g][e_i]}, by decide⟩")
W("")
W("lemma dot5_pairVec_iff {n : ℕ} {c : Vec4} (hc : Valid n c) (e : Fin 28) :")
W("    dot5 (pairVec e) (toVec5 n c) = 0 ↔")
W("      toPlacement n c (pairEndpoints e).1 = toPlacement n c (pairEndpoints e).2 := by")
W("  rcases c with ⟨c0, c1, c2, c3⟩; dsimp only [Valid] at hc")
W("  fin_cases e <;> simp [pairVec, pairEndpoints, dot5, toVec5, toPlacement] <;> omega")
W("")
W("lemma dot5_pairVec_d4 (g : Fin 8) (e : Fin 28) (x : Vec5) :")
W("    dot5 (pairVec e) (d4Vec5 g x) = 0 ↔ dot5 (pairVec (actPair g e)) x = 0 := by")
W("  have h : d4Row g (pairVec e) = pairVec (actPair g e) ∨")
W("      d4Row g (pairVec e) = (-(pairVec (actPair g e)).1, -(pairVec (actPair g e)).2.1,")
W("        -(pairVec (actPair g e)).2.2.1, -(pairVec (actPair g e)).2.2.2.1, -(pairVec (actPair g e)).2.2.2.2) := by")
W("    revert g e; decide")
W("  rw [← dot5_d4Row]")
W("  rcases h with h | h")
W("  · rw [h]")
W("  · rw [h]")
W("    have hneg : dot5 (-(pairVec (actPair g e)).1, -(pairVec (actPair g e)).2.1,")
W("        -(pairVec (actPair g e)).2.2.1, -(pairVec (actPair g e)).2.2.2.1, -(pairVec (actPair g e)).2.2.2.2) x =")
W("        - dot5 (pairVec (actPair g e)) x := by unfold dot5; ring")
W("    rw [hneg]; omega")
W("")
W("-- Custom BitVec 28 builder (pure, fast kernel decide)")
W("def mkMaskAux (f : Fin 28 → Bool) : ℕ → BitVec 28")
W("  | 0 => 0")
W("  | k + 1 =>")
W("    let rest := mkMaskAux f k")
W("    if h : k < 28 then")
W("      if f ⟨k, h⟩ then rest ||| (BitVec.ofNat 28 1 <<< k) else rest")
W("    else rest")
W("")
W("def mkMask (f : Fin 28 → Bool) : BitVec 28 := mkMaskAux f 28")
W("")
W("lemma shift_one_bit (k' i' : Fin 28) :")
W("    (BitVec.ofNat 28 1 <<< k'.val)[i'.val] = decide (i'.val = k'.val) := by")
W("  revert k' i'; decide")
W("")
W("lemma getElem_mkMaskAux (f : Fin 28 → Bool) (m : ℕ) (i : ℕ) (hi : i < 28) :")
W("    (mkMaskAux f m)[i] = if i < m then f ⟨i, hi⟩ else false := by")
W("  induction m with")
W("  | zero => simp [mkMaskAux]")
W("  | succ k ih =>")
W("    simp only [mkMaskAux]")
W("    by_cases hk : k < 28")
W("    · simp only [hk, dite_true]")
W("      by_cases hfk : f ⟨k, hk⟩ = true")
W("      · simp only [hfk, ite_true, BitVec.getElem_or, ih]")
W("        have hshift : (BitVec.ofNat 28 1 <<< k)[i] = decide (i = k) := shift_one_bit ⟨k, hk⟩ ⟨i, hi⟩")
W("        rw [hshift]")
W("        by_cases hik : i = k")
W("        · subst hik; simp [hfk]")
W("        · have hlt : (i < k + 1) ↔ (i < k) := by omega")
W("          simp [hik, hlt]")
W("      · have hfk' : f ⟨k, hk⟩ = false := by cases hb : f ⟨k, hk⟩ <;> simp_all")
W("        simp only [hfk', Bool.false_eq_true, ite_false, ih]")
W("        by_cases hik : i = k")
W("        · subst hik; simp [hfk']")
W("        · have hlt : (i < k + 1) ↔ (i < k) := by omega")
W("          simp [hlt]")
W("    · simp only [hk, dite_false, ih]")
W("      have h1 : i < k := by omega")
W("      have h2 : i < k + 1 := by omega")
W("      simp [h1, h2]")
W("")
W("lemma getElem_mkMask (f : Fin 28 → Bool) (i : ℕ) (hi : i < 28) :")
W("    (mkMask f)[i] = f ⟨i, hi⟩ := by")
W("  simpa [mkMask, hi] using getElem_mkMaskAux f 28 i hi")
W("")
W("lemma getElem_fin_mkMask (f : Fin 28 → Bool) (e : Fin 28) :")
W("    (mkMask f)[e] = f e := getElem_mkMask f e.val e.isLt")
W("")
W("def eqMask (n : ℕ) (c : Vec4) : BitVec 28 :=")
W("  mkMask (fun e : Fin 28 => decide (dot5 (pairVec e) (toVec5 n c) = 0))")
W("")
W("def actMask (g : Fin 8) (m : BitVec 28) : BitVec 28 :=")
W("  mkMask (fun e : Fin 28 => m[actPair g e])")
W("")
W("lemma eqMask_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) : eqMask n (d4Vec g c) = actMask g (eqMask n c) := by")
W("  apply BitVec.eq_of_getElem_eq")
W("  intro i hi")
W("  simp only [eqMask, actMask, getElem_mkMask, getElem_fin_mkMask, toVec5_d4Vec]")
W("  exact decide_eq_decide.mpr (dot5_pairVec_d4 g ⟨i, hi⟩ (toVec5 n c))")
W("")
W("lemma actPair_inv (g : Fin 8) (e : Fin 28) : actPair g (actPair (d4Inv g) e) = e := by")
W("  revert g e; decide")
W("")
W("lemma actPair_mul (a b : Fin 8) (e : Fin 28) : actPair b (actPair a e) = actPair (d4Mul a b) e := by")
W("  revert a b e; decide")
W("")
W("lemma actPair_zero (e : Fin 28) : actPair ⟨0, by decide⟩ e = e := by")
W("  revert e; decide")
W("")
W("lemma d4Mul_inv (g : Fin 8) : d4Mul g (d4Inv g) = ⟨0, by decide⟩ := by")
W("  revert g; decide")
W("")
W("lemma actMask_inv (g : Fin 8) (m : BitVec 28) : actMask (d4Inv g) (actMask g m) = m := by")
W("  apply BitVec.eq_of_getElem_eq")
W("  intro i hi")
W("  simp only [actMask, getElem_mkMask, getElem_fin_mkMask]")
W("  exact congr_arg (fun e : Fin 28 => m[e]) (actPair_inv g ⟨i, hi⟩)")
W("")
W("lemma actMask_mul (g1 g2 : Fin 8) (m : BitVec 28) : actMask g1 (actMask g2 m) = actMask (d4Mul g1 g2) m := by")
W("  apply BitVec.eq_of_getElem_eq")
W("  intro i hi")
W("  simp only [actMask, getElem_mkMask, getElem_fin_mkMask]")
W("  exact congr_arg (fun e : Fin 28 => m[e]) (actPair_mul g1 g2 ⟨i, hi⟩)")
W("")
W("lemma bitvec_sub_iff (a b : BitVec 28) :")
W("    (a &&& b = a) ↔ ∀ e : Fin 28, a[e] = true → b[e] = true := by")
W("  constructor")
W("  · intro h e he")
W("    have h1 : (a &&& b)[e.val] = a[e.val] := by rw [h]")
W("    simp only [BitVec.getElem_and] at h1")
W("    change a[e.val] = true at he")
W("    change b[e.val] = true")
W("    rw [he] at h1; simpa using h1")
W("  · intro h")
W("    apply BitVec.eq_of_getElem_eq; intro i hi")
W("    simp only [BitVec.getElem_and]")
W("    cases ha : a[i] with")
W("    | false => simp")
W("    | true =>")
W("      have hb : b[i] = true := h ⟨i, hi⟩ ha")
W("      simp [hb]")
W("")
W("lemma eqMask_eq_zero_iff {n : ℕ} {c : Vec4} (hc : Valid n c) :")
W("    eqMask n c = 0 ↔ Function.Injective (toPlacement n c) := by")
W("  constructor")
W("  · intro hz i j hij")
W("    by_contra hne")
W("    have hpair : ∀ (a b : Fin 8), a ≠ b → ∃ e : Fin 28, pairEndpoints e = (a, b) ∨ pairEndpoints e = (b, a) := by decide")
W("    rcases hpair i j hne with ⟨e, he | he⟩")
W("    · have h0 : dot5 (pairVec e) (toVec5 n c) = 0 := (dot5_pairVec_iff hc e).mpr (by rw [he]; exact hij)")
W("      have hb : (eqMask n c)[e.val] = true := by simp [eqMask, getElem_mkMask, h0]")
W("      rw [hz] at hb; simp at hb")
W("    · have h0 : dot5 (pairVec e) (toVec5 n c) = 0 := (dot5_pairVec_iff hc e).mpr (by rw [he]; exact hij.symm)")
W("      have hb : (eqMask n c)[e.val] = true := by simp [eqMask, getElem_mkMask, h0]")
W("      rw [hz] at hb; simp at hb")
W("  · intro hinj")
W("    apply BitVec.eq_of_getElem_eq; intro i hi")
W("    rw [eqMask, getElem_mkMask]")
W("    have hz0 : (0 : BitVec 28)[i] = false := by simp")
W("    rw [hz0, decide_eq_false_iff_not]")
W("    intro h0")
W("    have heq := (dot5_pairVec_iff hc ⟨i, hi⟩).mp h0")
W("    have hne : ∀ e : Fin 28, (pairEndpoints e).1 ≠ (pairEndpoints e).2 := by decide")
W("    exact hne ⟨i, hi⟩ (hinj heq)")
W("")
W("-- Pure Int Gaussian elimination (no Rat, no gcd, fast kernel decide)")
W("def firstNZ (r : Vec5) : Option (Fin 5) :=")
W("  if r.1 ≠ 0 then some 0")
W("  else if r.2.1 ≠ 0 then some 1")
W("  else if r.2.2.1 ≠ 0 then some 2")
W("  else if r.2.2.2.1 ≠ 0 then some 3")
W("  else if r.2.2.2.2 ≠ 0 then some 4")
W("  else none")
W("")
W("def get5 (r : Vec5) (p : Fin 5) : ℤ :=")
W("  match p.val with | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2.1 | _ => r.2.2.2.2")
W("")
W("lemma get5_firstNZ_ne_zero {r : Vec5} {p : Fin 5} (h : firstNZ r = some p) : get5 r p ≠ 0 := by")
W("  unfold firstNZ at h")
W("  split_ifs at h <;> cases h <;> simp_all [get5]")
W("")
W("def elimOne (r v : Vec5) : Vec5 :=")
W("  match firstNZ r with")
W("  | none => v")
W("  | some p =>")
W("    let d := get5 r p")
W("    let c := get5 v p")
W("    if c = 0 then v")
W("    else (d * v.1 - c * r.1, d * v.2.1 - c * r.2.1, d * v.2.2.1 - c * r.2.2.1,")
W("          d * v.2.2.2.1 - c * r.2.2.2.1, d * v.2.2.2.2 - c * r.2.2.2.2)")
W("")
W("lemma dot5_elimOne_eq_zero {r v x : Vec5} (hr : dot5 r x = 0) (hv : dot5 v x = 0) :")
W("    dot5 (elimOne r v) x = 0 := by")
W("  unfold elimOne")
W("  cases h : firstNZ r with")
W("  | none => exact hv")
W("  | some p =>")
W("    dsimp only")
W("    split_ifs")
W("    · exact hv")
W("    · have : dot5 (get5 r p * v.1 - get5 v p * r.1, get5 r p * v.2.1 - get5 v p * r.2.1,")
W("          get5 r p * v.2.2.1 - get5 v p * r.2.2.1, get5 r p * v.2.2.2.1 - get5 v p * r.2.2.2.1,")
W("          get5 r p * v.2.2.2.2 - get5 v p * r.2.2.2.2) x = get5 r p * dot5 v x - get5 v p * dot5 r x := by")
W("        unfold dot5; ring")
W("      rw [this, hr, hv]; ring")
W("")
W("lemma dot5_of_elimOne_eq_zero {r v x : Vec5} (hr : dot5 r x = 0) (he : dot5 (elimOne r v) x = 0) :")
W("    dot5 v x = 0 := by")
W("  unfold elimOne at he")
W("  cases h : firstNZ r with")
W("  | none => rw [h] at he; exact he")
W("  | some p =>")
W("    rw [h] at he; dsimp only at he")
W("    split_ifs at he")
W("    · exact he")
W("    · have hd : get5 r p ≠ 0 := get5_firstNZ_ne_zero h")
W("      have hlin : dot5 (get5 r p * v.1 - get5 v p * r.1, get5 r p * v.2.1 - get5 v p * r.2.1,")
W("          get5 r p * v.2.2.1 - get5 v p * r.2.2.1, get5 r p * v.2.2.2.1 - get5 v p * r.2.2.2.1,")
W("          get5 r p * v.2.2.2.2 - get5 v p * r.2.2.2.2) x = get5 r p * dot5 v x - get5 v p * dot5 r x := by")
W("        unfold dot5; ring")
W("      rw [hlin, hr] at he")
W("      have hm : get5 r p * dot5 v x = 0 := by linarith")
W("      exact (mul_eq_zero.mp hm).resolve_left hd")
W("")
W("def elimTri (tri : List Vec5) (v : Vec5) : Vec5 :=")
W("  tri.foldl (fun acc r => elimOne r acc) v")
W("")
W("lemma dot5_elimTri_eq_zero (tri : List Vec5) (v x : Vec5)")
W("    (ht : ∀ r ∈ tri, dot5 r x = 0) (hv : dot5 v x = 0) : dot5 (elimTri tri v) x = 0 := by")
W("  induction tri generalizing v with")
W("  | nil => exact hv")
W("  | cons r rs ih =>")
W("    simp only [elimTri, List.foldl_cons]")
W("    exact ih (elimOne r v) (fun u hu => ht u (List.mem_cons_of_mem r hu))")
W("      (dot5_elimOne_eq_zero (ht r List.mem_cons_self) hv)")
W("")
W("lemma dot5_of_elimTri_eq_zero (tri : List Vec5) (v x : Vec5)")
W("    (ht : ∀ r ∈ tri, dot5 r x = 0) (he : elimTri tri v = (0, 0, 0, 0, 0)) : dot5 v x = 0 := by")
W("  induction tri generalizing v with")
W("  | nil =>")
W("    simp only [elimTri, List.foldl_nil] at he; rw [he]; simp [dot5]")
W("  | cons r rs ih =>")
W("    simp only [elimTri, List.foldl_cons] at he")
W("    have h1 := ih (elimOne r v) (fun u hu => ht u (List.mem_cons_of_mem r hu)) he")
W("    exact dot5_of_elimOne_eq_zero (ht r List.mem_cons_self) h1")
W("")
W("def buildTri (rows : List Vec5) : List Vec5 :=")
W("  rows.foldl (fun tri r => let w := elimTri tri r; if w == (0, 0, 0, 0, 0) then tri else tri ++ [w]) []")
W("")
W("lemma dot5_buildTri_aux (rows tri : List Vec5) (x : Vec5)")
W("    (ht : ∀ r ∈ tri, dot5 r x = 0) (hr : ∀ r ∈ rows, dot5 r x = 0) :")
W("    ∀ u ∈ rows.foldl (fun t r => let w := elimTri t r; if w == (0, 0, 0, 0, 0) then t else t ++ [w]) tri,")
W("      dot5 u x = 0 := by")
W("  induction rows generalizing tri with")
W("  | nil => simpa using ht")
W("  | cons r rs ih =>")
W("    simp only [List.foldl_cons]")
W("    apply ih")
W("    · intro u hu")
W("      split_ifs at hu")
W("      · exact ht u hu")
W("      · simp only [List.mem_append, List.mem_singleton] at hu")
W("        rcases hu with hu | rfl")
W("        · exact ht u hu")
W("        · exact dot5_elimTri_eq_zero tri r x ht (hr r List.mem_cons_self)")
W("    · exact fun u hu => hr u (List.mem_cons_of_mem r hu)")
W("")
W("lemma dot5_buildTri (rows : List Vec5) (x : Vec5) (hr : ∀ r ∈ rows, dot5 r x = 0) :")
W("    ∀ u ∈ buildTri rows, dot5 u x = 0 :=")
W("  dot5_buildTri_aux rows [] x (by simp) hr")
W("")

# Fast match-based tables (shallow depth in kernel reduction!)
W("-- 42 D_4 orbit tables")
W("def orbRows (r : Fin 42) : List Vec5 :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    W(f"  | {pat} => {fmt_list([fmt_vec5(v) for v in orb_rows[oid]])}")
W("")
W("def orbMask (r : Fin 42) : BitVec 28 :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    W(f"  | {pat} => BitVec.ofNat 28 {orb_masks[oid]}")
W("")
W("def orbRep (r : Fin 42) : Fin 206 :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    W(f"  | {pat} => ⟨{orb_rep[oid]}, by decide⟩")
W("")
W("def orbWeight (r : Fin 42) : ℤ :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    W(f"  | {pat} => {orb_weight[oid]}")
W("")
W("def orbBasis (r : Fin 42) : List (Fin 28) :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    W(f"  | {pat} => {fmt_list([f'⟨{e}, by decide⟩' for e in orb_basis[oid]])}")
W("")
W("-- 206 flat tables (packed tuple for O(1) match lookup)")
W("def flatInfo (k : Fin 206) : BitVec 28 × ℤ × Fin 42 × Fin 8 :=")
W("  match k.val with")
for k in range(206):
    pat = f"{k}" if k < 205 else "_"
    W(f"  | {pat} => (BitVec.ofNat 28 {flat_masks[k]}, {mu[flat_list[k]]}, ⟨{flat_orb[k]}, by decide⟩, ⟨{flat_sym[k]}, by decide⟩)")
W("")
W("def flatMask (k : Fin 206) : BitVec 28 := (flatInfo k).1")
W("def flatMu (k : Fin 206) : ℤ := (flatInfo k).2.1")
W("def flatOrb (k : Fin 206) : Fin 42 := (flatInfo k).2.2.1")
W("def flatSym (k : Fin 206) : Fin 8 := (flatInfo k).2.2.2")
W("")
W("-- Direct list of all 206 (mask, mu) pairs for fast zero-indexing Mobius check")
W("def flatMaskMuList : List (BitVec 28 × ℤ) := (List.finRange 206).map (fun k => (flatMask k, flatMu k))")
W("")
W("-- Next-flat table indexed by r : Fin 42 then 28-element List (shallow depth <= 28!)")
W("def nextFlatRow (r : Fin 42) : List (Option (Fin 206)) :=")
W("  match r.val with")
for oid in range(42):
    pat = f"{oid}" if oid < 41 else "_"
    ents = ["none" if v is None else f"some ⟨{v}, by decide⟩" for v in next_flat[oid]]
    W(f"  | {pat} => {fmt_list(ents)}")
W("")
W("def nextFlat (r : Fin 42) (e : Fin 28) : Option (Fin 206) := (nextFlatRow r).getD e.val none")
W("")
W("-- Orbit action lookup: orbActFlat g r = k such that actMask g (orbMask r) = flatMask k")
W("def orbActFlatRow (g : Fin 8) : List (Fin 206) :=")
W("  match g.val with")
for g in range(8):
    pat = f"{g}" if g < 7 else "_"
    ents = [f"⟨{k}, by decide⟩" for k in orb_act_flat[g]]
    W(f"  | {pat} => {fmt_list(ents)}")
W("")
W("def orbActFlat (g : Fin 8) (r : Fin 42) : Fin 206 := (orbActFlatRow g).getD r.val ⟨0, by decide⟩")
W("")

# Kernel-checked finite verification lemmas (all super fast & shallow!)
W("-- Finite verification lemmas (checked by kernel decide)")
W("def checkMobiusOrb : Bool :=")
W("  let pairs := flatMaskMuList")
W("  (List.finRange 42).all fun r =>")
W("    let a := orbMask r")
W("    let s : ℤ := pairs.foldl (fun acc km => if (km.1 &&& a) == km.1 then acc + km.2 else acc) 0")
W("    s == (if a == 0 then 1 else 0)")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 8000000 in")
W("lemma checkMobiusOrb_true : checkMobiusOrb = true := by decide")
W("")
W("def checkOrbMaskSound : Bool :=")
W("  (List.finRange 42).all fun r =>")
W("    (List.finRange 28).all fun e =>")
W("      !(orbMask r)[e] || (elimTri (orbRows r) (pairVec e) == (0, 0, 0, 0, 0))")
W("")
W("set_option maxRecDepth 4096 in")
W("set_option maxHeartbeats 4000000 in")
W("lemma checkOrbMaskSound_true : checkOrbMaskSound = true := by decide")
W("")
W("def checkOrbBasisSound : Bool :=")
W("  (List.finRange 42).all fun r =>")
W("    let bs := orbBasis r")
W("    bs.all (fun e => (orbMask r)[e]) &&")
W("    let tri := buildTri (bs.map pairVec)")
W("    (orbRows r).all (fun row => elimTri tri row == (0, 0, 0, 0, 0))")
W("")
W("set_option maxRecDepth 4096 in")
W("set_option maxHeartbeats 4000000 in")
W("lemma checkOrbBasisSound_true : checkOrbBasisSound = true := by decide")
W("")
W("def checkNextFlat : Bool :=")
W("  (List.finRange 42).all fun r =>")
W("    (List.finRange 28).all fun e =>")
W("      (orbMask r)[e] ||")
W("      let w := elimTri (orbRows r) (pairVec e)")
W("      match nextFlat r e with")
W("      | none => w.1 == 0 && w.2.1 == 0 && w.2.2.1 == 0 && w.2.2.2.1 == 0 && w.2.2.2.2 != 0")
W("      | some m =>")
W("        let tri2 := orbRows r ++ [w]")
W("        ((orbRows (flatOrb m)).length == (orbRows r).length + 1) &&")
W("        (orbRows (flatOrb m)).all (fun mr => elimTri tri2 (d4Row (flatSym m) mr) == (0, 0, 0, 0, 0))")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 8000000 in")
W("lemma checkNextFlat_true : checkNextFlat = true := by decide")
W("")
W("def checkFlatSym : Bool :=")
W("  (List.finRange 206).all (fun k => actMask (flatSym k) (flatMask k) == orbMask (flatOrb k)) &&")
W("  (List.finRange 42).all (fun r => flatMask (orbRep r) == orbMask r && (orbRows r).length ≤ 4) &&")
W("  (orbRows ⟨0, by decide⟩).isEmpty &&")
W("  (List.finRange 42).all (fun r =>")
W("    let s : ℤ := (List.finRange 206).foldl (fun acc k => if flatOrb k == r then acc + flatMu k else acc) 0")
W("    s == orbWeight r) &&")
W("  (List.finRange 8).all (fun g => (List.finRange 42).all (fun r =>")
W("    actMask g (orbMask r) == flatMask (orbActFlat g r))) &&")
W("  (List.finRange 206).all (fun k => flatMu k == flatMu (orbRep (flatOrb k)))")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 8000000 in")
W("lemma checkFlatSym_true : checkFlatSym = true := by decide")
W("")
W("lemma foldl_add_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (l : List α) (f : α → ℤ) (init : ℤ)")
W("    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) :")
W("    l.foldl (fun acc x => acc + f x) init = init + ∑ x : α, f x := by")
W("  have hfold : ∀ (xs : List α) (z : ℤ), xs.foldl (fun acc x => acc + f x) z = z + (xs.map f).sum := by")
W("    intro xs; induction xs with")
W("    | nil => intro z; simp")
W("    | cons a as ih => intro z; simp [List.foldl_cons, ih, add_assoc]")
W("  rw [hfold]")
W("  congr 1")
W("  have htoFinset : l.toFinset = Finset.univ := by ext x; simp [hmem x]")
W("  rw [← htoFinset, List.sum_toFinset _ hnd]")
W("")
W("lemma actMask_flatSym (k : Fin 206) : actMask (flatSym k) (flatMask k) = orbMask (flatOrb k) := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  simpa using List.all_eq_true.mp h.1.1.1.1.1 k (List.mem_finRange k)")
W("")
W("lemma flatMask_orbRep (r : Fin 42) : flatMask (orbRep r) = orbMask r := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  have hr := List.all_eq_true.mp h.1.1.1.1.2 r (List.mem_finRange r)")
W("  simp only [Bool.and_eq_true, beq_iff_eq] at hr; exact hr.1")
W("")
W("lemma orbRows_len_le (r : Fin 42) : (orbRows r).length ≤ 4 := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  have hr := List.all_eq_true.mp h.1.1.1.1.2 r (List.mem_finRange r)")
W("  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2")
W("")
W("lemma orbWeight_eq_sum_mu (r : Fin 42) :")
W("    (∑ k : Fin 206, if flatOrb k = r then flatMu k else 0) = orbWeight r := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  have hr := List.all_eq_true.mp h.1.1.2 r (List.mem_finRange r)")
W("  simp only [beq_iff_eq] at hr")
W("  have h1 := foldl_add_eq_sum (List.finRange 206)")
W("    (fun k => if flatOrb k = r then flatMu k else 0) 0")
W("    (List.nodup_finRange 206) (fun x => List.mem_finRange x)")
W("  have heq : (List.finRange 206).foldl (fun acc k => if flatOrb k = r then acc + flatMu k else acc) 0 =")
W("      (List.finRange 206).foldl (fun acc k => acc + (if flatOrb k = r then flatMu k else 0)) 0 := by")
W("    refine congrArg (fun fn => List.foldl fn 0 (List.finRange 206)) (funext fun acc => funext fun k => ?_)")
W("    by_cases hc : flatOrb k = r <;> simp [hc]")
W("  rw [heq, h1, zero_add] at hr; exact hr")
W("")
W("lemma actMask_orb_eq (g : Fin 8) (r : Fin 42) : actMask g (orbMask r) = flatMask (orbActFlat g r) := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  have hg := List.all_eq_true.mp h.1.2 g (List.mem_finRange g)")
W("  simpa using List.all_eq_true.mp hg r (List.mem_finRange r)")
W("")
W("lemma actMask_flat_closed (g : Fin 8) (a : Fin 206) : ∃ b : Fin 206, actMask g (flatMask a) = flatMask b := by")
W("  have h1 : flatMask a = actMask (d4Inv (flatSym a)) (orbMask (flatOrb a)) := by")
W("    rw [← actMask_flatSym a, actMask_inv]")
W("  rw [h1, actMask_mul, actMask_orb_eq]")
W("  exact ⟨orbActFlat (d4Mul g (d4Inv (flatSym a))) (flatOrb a), rfl⟩")
W("")
# O(206) proof of flatMask_inj via sorted order of the 206 masks!
sorted_k = sorted(range(206), key=lambda k: flat_masks[k])
rank_of_k = [0] * 206
for pos, k in enumerate(sorted_k):
    rank_of_k[k] = pos
for pos in range(205):
    assert flat_masks[sorted_k[pos]] < flat_masks[sorted_k[pos + 1]]

W("def flatMaskOrder (i : Fin 206) : Fin 206 :=")
W("  match i.val with")
for pos, k in enumerate(sorted_k):
    pat = f"{pos}" if pos < 205 else "_"
    W(f"  | {pat} => ⟨{k}, by decide⟩")
W("")
W("def flatMaskRank (k : Fin 206) : Fin 206 :=")
W("  match k.val with")
for k in range(206):
    pat = f"{k}" if k < 205 else "_"
    W(f"  | {pat} => ⟨{rank_of_k[k]}, by decide⟩")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 4000000 in")
W("lemma flatMaskOrder_rank : ∀ k : Fin 206, flatMaskOrder (flatMaskRank k) = k := by decide")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 4000000 in")
W("lemma flatMaskOrder_strict : ∀ i : Fin 205, (flatMask (flatMaskOrder ⟨i.val, by omega⟩)).toNat < (flatMask (flatMaskOrder ⟨i.val + 1, by omega⟩)).toNat := by decide")
W("")
W("lemma flatMaskOrder_mono {i j : Fin 206} (hij : i < j) :")
W("    (flatMask (flatMaskOrder i)).toNat < (flatMask (flatMaskOrder j)).toNat := by")
W("  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩")
W("  have hle : iv + 1 ≤ jv := hij")
W("  induction jv, hle using Nat.le_induction with")
W("  | base => exact flatMaskOrder_strict ⟨iv, by omega⟩")
W("  | succ m hm ih =>")
W("    exact Nat.lt_trans (ih (by omega) hm) (flatMaskOrder_strict ⟨m, by omega⟩)")
W("")
W("lemma flatMask_inj : Function.Injective flatMask := by")
W("  intro a b hab")
W("  have hrank : flatMaskRank a = flatMaskRank b := by")
W("    by_contra hne")
W("    rcases lt_or_gt_of_ne hne with hlt | hgt")
W("    · have h1 := flatMaskOrder_mono hlt")
W("      rw [flatMaskOrder_rank a, flatMaskOrder_rank b, hab] at h1; exact lt_irrefl _ h1")
W("    · have h1 := flatMaskOrder_mono hgt")
W("      rw [flatMaskOrder_rank a, flatMaskOrder_rank b, hab] at h1; exact lt_irrefl _ h1")
W("  rw [← flatMaskOrder_rank a, ← flatMaskOrder_rank b, hrank]")
W("")
W("lemma flatMu_eq_orbRep (k : Fin 206) : flatMu k = flatMu (orbRep (flatOrb k)) := by")
W("  have h := checkFlatSym_true; unfold checkFlatSym at h")
W("  simp only [Bool.and_eq_true] at h")
W("  simpa using List.all_eq_true.mp h.2 k (List.mem_finRange k)")
W("")
W("set_option maxRecDepth 8192 in")
W("set_option maxHeartbeats 4000000 in")
W("lemma flatOrb_orbActFlat : ∀ (g' : Fin 8) (r : Fin 42), flatOrb (orbActFlat g' r) = r := by decide")
W("")
W("lemma flatMu_actMask (g : Fin 8) (k b : Fin 206) (hb : actMask g (flatMask k) = flatMask b) : flatMu b = flatMu k := by")
W("  have horb : flatOrb b = flatOrb k := by")
W("    have h1 : actMask (flatSym k) (flatMask k) = orbMask (flatOrb k) := actMask_flatSym k")
W("    have h3 : flatMask b = actMask (d4Mul g (d4Inv (flatSym k))) (orbMask (flatOrb k)) := by")
W("      rw [← hb, ← h1, ← actMask_mul, actMask_inv]")
W("    have heq : b = orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k) := by")
W("      apply flatMask_inj; rw [h3, actMask_orb_eq]")
W("    rw [heq]; exact flatOrb_orbActFlat _ _")
W("  rw [flatMu_eq_orbRep b, flatMu_eq_orbRep k, horb]")
W("")
W("lemma actMask_and (g : Fin 8) (a b : BitVec 28) : actMask g (a &&& b) = actMask g a &&& actMask g b := by")
W("  apply BitVec.eq_of_getElem_eq; intro i hi; simp [actMask, getElem_mkMask, BitVec.getElem_and]")
W("")
W("lemma actMask_zero (g : Fin 8) : actMask g 0 = 0 := by")
W("  apply BitVec.eq_of_getElem_eq; intro i hi; simp [actMask, getElem_mkMask]")
W("")
W("lemma mobius_sum_orb (r : Fin 42) :")
W("    (∑ k : Fin 206, if (flatMask k &&& orbMask r) = flatMask k then flatMu k else 0) =")
W("      if orbMask r = 0 then (1 : ℤ) else 0 := by")
W("  have h := List.all_eq_true.mp checkMobiusOrb_true r (List.mem_finRange r)")
W("  simp only [beq_iff_eq] at h")
W("  have hmap : flatMaskMuList.foldl (fun acc km => if (km.1 &&& orbMask r) = km.1 then acc + km.2 else acc) 0 =")
W("      (List.finRange 206).foldl (fun acc k => acc + (if (flatMask k &&& orbMask r) = flatMask k then flatMu k else 0)) 0 := by")
W("    unfold flatMaskMuList")
W("    rw [List.foldl_map]")
W("    congr 1; funext acc k; by_cases hc : (flatMask k &&& orbMask r) = flatMask k <;> simp [hc]")
W("  rw [hmap, foldl_add_eq_sum (List.finRange 206) _ 0 (List.nodup_finRange 206) (fun x => List.mem_finRange x), zero_add] at h")
W("  simpa using h")
W("")
W("lemma mobius_sum_eq (a : Fin 206) :")
W("    (∑ k : Fin 206, if (flatMask k &&& flatMask a) = flatMask k then flatMu k else 0) =")
W("      if flatMask a = 0 then (1 : ℤ) else 0 := by")
W("  set g := flatSym a")
W("  set r := flatOrb a")
W("  have ha : actMask g (flatMask a) = orbMask r := actMask_flatSym a")
W("  have hz : (flatMask a = 0) ↔ (orbMask r = 0) := by")
W("    constructor")
W("    · intro h0; rw [← ha, h0, actMask_zero]")
W("    · intro h0; have := congr_arg (actMask (d4Inv g)) ha; rw [actMask_inv, h0, actMask_zero] at this; exact this")
W("  simp only [hz]")
W("  rw [← mobius_sum_orb r]")
W("  -- Reindex sum via k ↦ b where flatMask b = actMask g (flatMask k)")
W("  have hbij : ∀ k : Fin 206, ∃! b : Fin 206, actMask g (flatMask k) = flatMask b := by")
W("    intro k; rcases actMask_flat_closed g k with ⟨b, hb⟩")
W("    exact ⟨b, hb, fun b' hb' => flatMask_inj (hb'.symm.trans hb)⟩")
W("  refine Finset.sum_nbij (fun k => orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k)) ?_ ?_ ?_ ?_")
W("  · intro k _; exact Finset.mem_univ _")
W("  · intro k1 _ k2 _ heq")
W("    dsimp only at heq")
W("    have hm1 : actMask g (flatMask k1) = flatMask (orbActFlat (d4Mul g (d4Inv (flatSym k1))) (flatOrb k1)) := by")
W("      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k1, actMask_inv]")
W("    have hm2 : actMask g (flatMask k2) = flatMask (orbActFlat (d4Mul g (d4Inv (flatSym k2))) (flatOrb k2)) := by")
W("      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k2, actMask_inv]")
W("    rw [heq] at hm1")
W("    have h12 : actMask g (flatMask k1) = actMask g (flatMask k2) := hm1.trans hm2.symm")
W("    have := congr_arg (actMask (d4Inv g)) h12")
W("    rw [actMask_inv, actMask_inv] at this")
W("    exact flatMask_inj this")
W("  · intro b _")
W("    rcases actMask_flat_closed (d4Inv g) b with ⟨k, hk⟩")
W("    refine ⟨k, Finset.mem_univ _, ?_⟩")
W("    apply flatMask_inj")
W("    rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k, actMask_inv, ← hk, actMask_mul]")
W("    have hid : ∀ m : BitVec 28, actMask ⟨0, by decide⟩ m = m := by")
W("      intro m; apply BitVec.eq_of_getElem_eq; intro i hi")
W("      simp only [actMask, getElem_mkMask]")
W("      exact congr_arg (fun e : Fin 28 => m[e]) (actPair_zero ⟨i, hi⟩)")
W("    rw [d4Mul_inv g, hid]")
W("  · intro k _")
W("    set b := orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k)")
W("    have hb : actMask g (flatMask k) = flatMask b := by")
W("      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k, actMask_inv]")
W("    have hmu : flatMu b = flatMu k := flatMu_actMask g k b hb")
W("    have hiff : ((flatMask k &&& flatMask a) = flatMask k) ↔ ((flatMask b &&& orbMask r) = flatMask b) := by")
W("      rw [← hb, ← ha, ← actMask_and]")
W("      constructor")
W("      · intro h; rw [h]")
W("      · intro h; have := congr_arg (actMask (d4Inv g)) h; simpa [actMask_inv] using this")
W("    by_cases hc : (flatMask k &&& flatMask a) = flatMask k")
W("    · simp [hc, hiff.mp hc, hmu]")
W("    · have hc' : ¬((flatMask b &&& orbMask r) = flatMask b) := fun h => hc (hiff.mpr h)")
W("      simp [hc, hc']")
W("")
W("def orbOk (r : Fin 42) (x : Vec5) : Prop := ∀ row ∈ orbRows r, dot5 row x = 0")
W("")
W("instance (r : Fin 42) (x : Vec5) : Decidable (orbOk r x) := by unfold orbOk; infer_instance")
W("")
W("lemma orbMask_sub_eqMask_iff (r : Fin 42) (n : ℕ) (c : Vec4) :")
W("    ((orbMask r &&& eqMask n c) = orbMask r) ↔ orbOk r (toVec5 n c) := by")
W("  rw [bitvec_sub_iff]")
W("  constructor")
W("  · intro h row hrow")
W("    have hb := List.all_eq_true.mp checkOrbBasisSound_true r (List.mem_finRange r)")
W("    simp only [Bool.and_eq_true] at hb")
W("    have hall_b : ∀ v ∈ (orbBasis r).map pairVec, dot5 v (toVec5 n c) = 0 := by")
W("      intro v hv")
W("      rcases List.mem_map.mp hv with ⟨e, he, rfl⟩")
W("      have hm : (orbMask r)[e] = true := List.all_eq_true.mp hb.1 e he")
W("      have heq := h e hm")
W("      simp only [eqMask, getElem_fin_mkMask, decide_eq_true_eq] at heq")
W("      exact heq")
W("    have htri := dot5_buildTri ((orbBasis r).map pairVec) (toVec5 n c) hall_b")
W("    have helim : elimTri (buildTri ((orbBasis r).map pairVec)) row = (0, 0, 0, 0, 0) := by")
W("      have := List.all_eq_true.mp hb.2 row hrow")
W("      simpa using this")
W("    exact dot5_of_elimTri_eq_zero _ row _ htri helim")
W("  · intro hok e he")
W("    have hm := List.all_eq_true.mp (List.all_eq_true.mp checkOrbMaskSound_true r (List.mem_finRange r)) e (List.mem_finRange e)")
W("    simp only [he, Bool.not_true, Bool.false_or, beq_iff_eq] at hm")
W("    have h0 := dot5_of_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hm")
W("    simp [eqMask, getElem_mkMask, h0]")
W("")
W("lemma exists_flat_of_orb (n : ℕ) (hn : 0 < n) :")
W("    ∀ (d : ℕ) (r : Fin 42) (c : Vec4), 4 - (orbRows r).length = d → orbOk r (toVec5 n c) →")
W("      ∃ a : Fin 206, eqMask n c = flatMask a := by")
W("  intro d")
W("  induction d with")
W("  | zero =>")
W("    intro r c hd hok")
W("    have hsub : (orbMask r &&& eqMask n c) = orbMask r := (orbMask_sub_eqMask_iff r n c).mpr hok")
W("    by_cases heq : eqMask n c = orbMask r")
W("    · exact ⟨orbRep r, by rw [heq, flatMask_orbRep]⟩")
W("    · exfalso")
W("      have hex : ∃ e : Fin 28, (eqMask n c)[e] = true ∧ (orbMask r)[e] = false := by")
W("        by_contra hall; push_neg at hall")
W("        apply heq; apply BitVec.eq_of_getElem_eq; intro i hi")
W("        cases hb : (eqMask n c)[i] with")
W("        | true =>")
W("          have hne := hall ⟨i, hi⟩ hb")
W("          cases ha : (orbMask r)[i] with")
W("          | true => rfl")
W("          | false => exact absurd ha hne")
W("        | false =>")
W("          cases ha : (orbMask r)[i] with")
W("          | false => rfl")
W("          | true =>")
W("            have hmem : (eqMask n c)[i] = true := (bitvec_sub_iff _ _).mp hsub ⟨i, hi⟩ ha")
W("            rw [hb] at hmem; exact absurd hmem (by decide)")
W("      rcases hex with ⟨e, he_eq, he_not⟩")
W("      have hdot_e : dot5 (pairVec e) (toVec5 n c) = 0 := by")
W("        simpa [eqMask, getElem_mkMask] using he_eq")
W("      have hnf := List.all_eq_true.mp (List.all_eq_true.mp checkNextFlat_true r (List.mem_finRange r)) e (List.mem_finRange e)")
W("      simp only [he_not, Bool.false_or] at hnf")
W("      cases hstep : nextFlat r e with")
W("      | none =>")
W("        rw [hstep] at hnf; dsimp only at hnf")
W("        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnf")
W("        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e")
W("        unfold dot5 toVec5 at hw")
W("        rw [hnf.1.1.1.1, hnf.1.1.1.2, hnf.1.1.2, hnf.1.2] at hw")
W("        simp only [zero_mul, zero_add] at hw")
W("        have hnz : (n : ℤ) ≠ 0 := by omega")
W("        exact hnf.2 ((mul_eq_zero.mp hw).resolve_right hnz)")
W("      | some m =>")
W("        rw [hstep] at hnf; dsimp only at hnf")
W("        simp only [Bool.and_eq_true, beq_iff_eq] at hnf")
W("        have hle := orbRows_len_le (flatOrb m)")
W("        omega")
W("  | succ d ih =>")
W("    intro r c hd hok")
W("    have hsub : (orbMask r &&& eqMask n c) = orbMask r := (orbMask_sub_eqMask_iff r n c).mpr hok")
W("    by_cases heq : eqMask n c = orbMask r")
W("    · exact ⟨orbRep r, by rw [heq, flatMask_orbRep]⟩")
W("    · have hex : ∃ e : Fin 28, (eqMask n c)[e] = true ∧ (orbMask r)[e] = false := by")
W("        by_contra hall; push_neg at hall")
W("        apply heq; apply BitVec.eq_of_getElem_eq; intro i hi")
W("        cases hb : (eqMask n c)[i] with")
W("        | true =>")
W("          have hne := hall ⟨i, hi⟩ hb")
W("          cases ha : (orbMask r)[i] with")
W("          | true => rfl")
W("          | false => exact absurd ha hne")
W("        | false =>")
W("          cases ha : (orbMask r)[i] with")
W("          | false => rfl")
W("          | true =>")
W("            have hmem : (eqMask n c)[i] = true := (bitvec_sub_iff _ _).mp hsub ⟨i, hi⟩ ha")
W("            rw [hb] at hmem; exact absurd hmem (by decide)")
W("      rcases hex with ⟨e, he_eq, he_not⟩")
W("      have hdot_e : dot5 (pairVec e) (toVec5 n c) = 0 := by")
W("        simpa [eqMask, getElem_mkMask] using he_eq")
W("      have hnf := List.all_eq_true.mp (List.all_eq_true.mp checkNextFlat_true r (List.mem_finRange r)) e (List.mem_finRange e)")
W("      simp only [he_not, Bool.false_or] at hnf")
W("      cases hstep : nextFlat r e with")
W("      | none =>")
W("        rw [hstep] at hnf; dsimp only at hnf")
W("        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnf")
W("        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e")
W("        unfold dot5 toVec5 at hw")
W("        rw [hnf.1.1.1.1, hnf.1.1.1.2, hnf.1.1.2, hnf.1.2] at hw")
W("        simp only [zero_mul, zero_add] at hw")
W("        have hnz : (n : ℤ) ≠ 0 := by omega")
W("        exact absurd ((mul_eq_zero.mp hw).resolve_right hnz) hnf.2")
W("      | some m =>")
W("        rw [hstep] at hnf; dsimp only at hnf")
W("        simp only [Bool.and_eq_true, beq_iff_eq] at hnf")
W("        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e")
W("        have htri2 : ∀ u ∈ orbRows r ++ [elimTri (orbRows r) (pairVec e)], dot5 u (toVec5 n c) = 0 := by")
W("          intro u hu; simp only [List.mem_append, List.mem_singleton] at hu")
W("          rcases hu with hu | rfl; exact hok u hu; exact hw")
W("        have hok_m : orbOk (flatOrb m) (toVec5 n (d4Vec (flatSym m) c)) := by")
W("          intro mr hmr")
W("          rw [toVec5_d4Vec, ← dot5_d4Row]")
W("          have hm0 : elimTri (orbRows r ++ [elimTri (orbRows r) (pairVec e)]) (d4Row (flatSym m) mr) = (0, 0, 0, 0, 0) := by")
W("            simpa using List.all_eq_true.mp hnf.2 mr hmr")
W("          exact dot5_of_elimTri_eq_zero _ _ _ htri2 hm0")
W("        have hd' : 4 - (orbRows (flatOrb m)).length = d := by omega")
W("        rcases ih (flatOrb m) (d4Vec (flatSym m) c) hd' hok_m with ⟨a', ha'⟩")
W("        rw [eqMask_d4Vec] at ha'")
W("        have hback : eqMask n c = actMask (d4Inv (flatSym m)) (flatMask a') := by")
W("          rw [← ha', actMask_inv]")
W("        rcases actMask_flat_closed (d4Inv (flatSym m)) a' with ⟨a, ha⟩")
W("        exact ⟨a, hback.trans ha⟩")
W("")
W("lemma eqMask_mem_flats {n : ℕ} (hn : 0 < n) (c : Vec4) : ∃ a : Fin 206, eqMask n c = flatMask a := by")
W("  have h0 : orbRows ⟨0, by decide⟩ = [] := by decide")
W("  exact exists_flat_of_orb n hn 4 ⟨0, by decide⟩ c (by rw [h0]; rfl) (by intro r hr; rw [h0] at hr; cases hr)")
W("")
W("def orbSet (r : Fin 42) (n : ℕ) : Finset Vec4 :=")
W("  (Box n).filter (fun c => orbOk r (toVec5 n c))")
W("")
W("lemma mem_orbSet {r : Fin 42} {n : ℕ} {c : Vec4} : c ∈ orbSet r n ↔ Valid n c ∧ orbOk r (toVec5 n c) := by")
W("  simp only [orbSet, Finset.mem_filter, mem_Box]")
W("")
W("lemma flatCount_eq_orbCount (k : Fin 206) (n : ℕ) :")
W("    ((Box n).filter (fun c => (flatMask k &&& eqMask n c) = flatMask k)).card = (orbSet (flatOrb k) n).card := by")
W("  apply Finset.card_bij (fun c _ => d4Vec (flatSym k) c)")
W("  · intro c hc")
W("    simp only [Finset.mem_filter, mem_Box] at hc")
W("    rw [mem_orbSet]")
W("    refine ⟨d4Vec_valid _ hc.1, (orbMask_sub_eqMask_iff (flatOrb k) n (d4Vec (flatSym k) c)).mp ?_⟩")
W("    rw [eqMask_d4Vec, ← actMask_flatSym k, ← actMask_and, hc.2]")
W("  · intro c₁ _ c₂ _ h")
W("    have := congr_arg (d4Vec (d4Inv (flatSym k))) h")
W("    simpa [d4Vec_inv] using this")
W("  · intro c hc")
W("    rw [mem_orbSet] at hc")
W("    refine ⟨d4Vec (d4Inv (flatSym k)) c, ?_, d4Vec_inv' _ c⟩")
W("    simp only [Finset.mem_filter, mem_Box]")
W("    refine ⟨d4Vec_valid _ hc.1, ?_⟩")
W("    have hsub := (orbMask_sub_eqMask_iff (flatOrb k) n c).mpr hc.2")
W("    rw [← actMask_flatSym k] at hsub")
W("    have heq := congr_arg (actMask (d4Inv (flatSym k))) hsub")
W("    rw [actMask_and, actMask_inv, ← eqMask_d4Vec] at heq")
W("    exact heq")
W("")
W("lemma eight_mul_a_eq_orbit_sum {n : ℕ} (hn : 0 < n) :")
W("    (8 : ℤ) * OMA.S_oeis_a380962.a n = ∑ r : Fin 42, orbWeight r * ((orbSet r n).card : ℤ) := by")
W("  rw [eight_mul_a]")
W("  have hgood : ((Good n).card : ℤ) = ∑ c ∈ Box n, if eqMask n c = 0 then (1 : ℤ) else 0 := by")
W("    have hfilt : Good n = (Box n).filter (fun c => eqMask n c = 0) := by")
W("      ext c; simp only [Good, Finset.mem_filter, mem_Box]")
W("      exact ⟨fun ⟨hv, hi⟩ => ⟨hv, (eqMask_eq_zero_iff hv).mpr hi⟩,")
W("             fun ⟨hv, hz⟩ => ⟨hv, (eqMask_eq_zero_iff hv).mp hz⟩⟩")
W("    rw [hfilt, Finset.card_filter]; push_cast; rfl")
W("  rw [hgood]")
W("  have hpt : ∀ c ∈ Box n, (if eqMask n c = 0 then (1 : ℤ) else 0) =")
W("      ∑ k : Fin 206, if (flatMask k &&& eqMask n c) = flatMask k then flatMu k else 0 := by")
W("    intro c _")
W("    rcases eqMask_mem_flats hn c with ⟨a, ha⟩")
W("    rw [ha]; exact (mobius_sum_eq a).symm")
W("  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]")
W("  have hinner : ∀ k : Fin 206,")
W("      (∑ c ∈ Box n, if (flatMask k &&& eqMask n c) = flatMask k then flatMu k else 0) =")
W("      flatMu k * ((orbSet (flatOrb k) n).card : ℤ) := by")
W("    intro k")
W("    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, flatCount_eq_orbCount]")
W("  simp_rw [hinner]")
W("  rw [← Finset.sum_fiberwise_of_maps_to (g := flatOrb) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]")
W("  apply Finset.sum_congr rfl")
W("  intro r _")
W("  rw [← orbWeight_eq_sum_mu r, Finset.sum_mul]")
W("  simp only [ite_mul, zero_mul]")
W("  rw [← Finset.sum_filter]")
W("  apply Finset.sum_congr rfl")
W("  intro k hk")
W("  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk")
W("  rw [hk]")
W("")

# ============================================================================
# Part 3: Recurrence operator L and its 8 exact factorizations
# ============================================================================
W("-- ============================================================================")
W("-- Part 3: Order-34 Recurrence Operator L and Exact Factorizations")
W("-- ============================================================================")
W("")
L_expr = fmt_lincomb(P_poly, lambda k: "f n" if k == 0 else f"f (n - {k})")
W(f"def L (f : ℕ → ℤ) (n : ℕ) : ℤ :=")
W(f"  {L_expr}")
W("")
W("lemma L_add (f g : ℕ → ℤ) (n : ℕ) : L (fun m => f m + g m) n = L f n + L g n := by")
W("  unfold L; ring")
W("")
W("lemma L_sub (f g : ℕ → ℤ) (n : ℕ) : L (fun m => f m - g m) n = L f n - L g n := by")
W("  unfold L; ring")
W("")
W("lemma L_smul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) : L (fun m => c * f m) n = c * L f n := by")
W("  unfold L; ring")
W("")
W("lemma L_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ) (n : ℕ) :")
W("    L (fun m => ∑ i ∈ s, f i m) n = ∑ i ∈ s, L (f i) n := by")
W("  induction s using Finset.cons_induction with")
W("  | empty => simp [L]")
W("  | cons a s ha ih =>")
W("    have : (fun m => ∑ i ∈ Finset.cons a s ha, f i m) = (fun m => f a m + ∑ i ∈ s, f i m) := by")
W("      funext m; exact Finset.sum_cons ha")
W("    rw [this, L_add, ih, Finset.sum_cons]")
W("")
W("lemma L_congr {f g : ℕ → ℤ} {n : ℕ} (hn : 46 ≤ n) (h : ∀ m, 12 ≤ m → f m = g m) : L f n = L g n := by")
W("  unfold L")
W("  repeat rw [h (n - _) (by omega)]")
W("  rw [h n (by omega)]")
W("")
W("lemma L_eq_zero_of_mul {c : ℤ} (hc : c ≠ 0) {f : ℕ → ℤ} {n : ℕ}")
W("    (h : L (fun m => c * f m) n = 0) : L f n = 0 := by")
W("  rw [L_smul] at h; exact (mul_eq_zero.mp h).resolve_left hc")
W("")

for name, (D, q) in QUOTIENTS.items():
    degD = len(D) - 1
    degQ = len(q) - 1
    assert degD + degQ == 34
    op_expr = fmt_lincomb(D, lambda k: "f m" if k == 0 else f"f (m - {k})")
    W(f"def op_{name} (f : ℕ → ℤ) (m : ℕ) : ℤ := {op_expr}")
    W(f"lemma L_of_{name} (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)")
    W(f"    (h : ∀ m, {12 + degD} ≤ m → op_{name} f m = 0) : L f n = 0 := by")
    rhs_terms = fmt_lincomb(q, lambda j: f"op_{name} f n" if j == 0 else f"op_{name} f (n - {j})")
    W(f"  have hfac : L f n = {rhs_terms} := by")
    W(f"    unfold L op_{name}")
    W(f"    simp only [Nat.sub_sub]")
    W(f"    ring")
    W(f"  rw [hfac]")
    for j, coeff in enumerate(q):
        if coeff == 0: continue
        if j == 0: W(f"  rw [h n (by omega)]")
        else: W(f"  rw [h (n - {j}) (by omega)]")
    W(f"  ring")
    W("")

W("-- Universal annihilator helpers")
W("lemma L_poly4 (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => c0 + c1*(m:ℤ) + c2*(m:ℤ)^2 + c3*(m:ℤ)^3 + c4*(m:ℤ)^4) n = 0 := by")
W("  apply L_of_D1_5 _ n hn; intro m hm; unfold op_D1_5; dsimp only")
W("  have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega")
W("  have h2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("  have h3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega")
W("  have h4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega")
W("  have h5 : ((m - 5 : ℕ) : ℤ) = (m : ℤ) - 5 := by omega")
W("  rw [h1, h2, h3, h4, h5]; ring")
W("")
W("lemma L_of_shift_const {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)")
W("    (f : ℕ → ℤ) (c : ℤ) (hf : ∀ m, 12 + d ≤ m → f m - f (m - d) = c) (n : ℕ) (hn : 46 ≤ n) :")
W("    L f n = 0 := by")
W("  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl")
W("  · apply L_of_D1_5 _ n hn; intro m hm; unfold op_D1_5")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega); have a2 := hf (m - 2) (by omega)")
W("    have a3 := hf (m - 3) (by omega); have a4 := hf (m - 4) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1 a2 a3 a4; linarith")
W("  · apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega); have a2 := hf (m - 2) (by omega)")
W("    have a3 := hf (m - 3) (by omega); have a4 := hf (m - 4) (by omega); have a5 := hf (m - 5) (by omega)")
W("    have a6 := hf (m - 6) (by omega); have a7 := hf (m - 7) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1 a2 a3 a4 a5 a6 a7; linarith")
W("  · apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3")
W("    have a0 := hf m (by omega); have a3 := hf (m - 3) (by omega); have a6 := hf (m - 6) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a3 a6; linarith")
W("  · apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)")
W("    have a4 := hf (m - 4) (by omega); have a5 := hf (m - 5) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1 a4 a5; linarith")
W("  · apply L_of_D1_D5 _ n hn; intro m hm; unfold op_D1_D5")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1; linarith")
W("  · apply L_of_D1_D7 _ n hn; intro m hm; unfold op_D1_D7")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1; linarith")
W("  · apply L_of_D1_D8 _ n hn; intro m hm; unfold op_D1_D8")
W("    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)")
W("    simp only [Nat.sub_sub] at a0 a1; linarith")
W("")
W("lemma L_floor_nat (a b : ℕ) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)")
W("    (n : ℕ) (hn : 46 ≤ n) : L (fun m => (((a * m + b) / d : ℕ) : ℤ)) n = 0 := by")
W("  apply L_of_shift_const hd _ (a : ℤ) _ n hn")
W("  intro m hm")
W("  have hd0 : 0 < d := by omega")
W("  have hstep : (a * m + b) / d = (a * (m - d) + b) / d + a := by")
W("    have h1 : a * m + b = (a * (m - d) + b) + a * d := by")
W("      have : m = (m - d) + d := by omega")
W("      calc a * m + b = a * ((m - d) + d) + b := by rw [← this]")
W("        _ = (a * (m - d) + b) + a * d := by ring")
W("    rw [h1, Nat.add_mul_div_right _ _ hd0]")
W("  rw [hstep]; push_cast; ring")
W("")
W("lemma L_floor_nat_sub (a b : ℕ) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)")
W("    (hb : b ≤ a * 12) (n : ℕ) (hn : 46 ≤ n) : L (fun m => (((a * m - b) / d : ℕ) : ℤ)) n = 0 := by")
W("  apply L_of_shift_const hd _ (a : ℤ) _ n hn")
W("  intro m hm")
W("  have hd0 : 0 < d := by omega")
W("  have hge : b ≤ a * (m - d) := le_trans hb (Nat.mul_le_mul_left a (by omega))")
W("  have hstep : (a * m - b) / d = (a * (m - d) - b) / d + a := by")
W("    have h1 : a * m - b = (a * (m - d) - b) + a * d := by")
W("      have : m = (m - d) + d := by omega")
W("      have hmul : a * m = a * (m - d) + a * d := by")
W("        calc a * m = a * ((m - d) + d) := by rw [← this]")
W("          _ = a * (m - d) + a * d := by ring")
W("      omega")
W("    rw [h1, Nat.add_mul_div_right _ _ hd0]")
W("  rw [hstep]; push_cast; ring")
W("")
W("lemma L_div3_quad (c0 c1 c2 : ℤ) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => if m % 3 = 0 then c0 + c1 * ((m / 3 : ℕ) : ℤ) + c2 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0) n = 0 := by")
W("  apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3")
W("  by_cases h3 : m % 3 = 0")
W("  · have h3a : (m - 3) % 3 = 0 := by omega")
W("    have h3b : (m - 6) % 3 = 0 := by omega")
W("    have h3c : (m - 9) % 3 = 0 := by omega")
W("    simp only [h3, h3a, h3b, h3c, ite_true]")
W("    have e1 : (((m - 3) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega")
W("    have e2 : (((m - 6) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 2 := by omega")
W("    have e3 : (((m - 9) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 3 := by omega")
W("    rw [e1, e2, e3]; ring")
W("  · have h3a : (m - 3) % 3 ≠ 0 := by omega")
W("    have h3b : (m - 6) % 3 ≠ 0 := by omega")
W("    have h3c : (m - 9) % 3 ≠ 0 := by omega")
W("    simp [h3, h3a, h3b, h3c]")
W("")
W("lemma L_div3_div2 (a b : ℕ) (hb : b ≤ a * 4) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => if m % 3 = 0 then (((a * (m / 3) - b) / 2 : ℕ) : ℤ) else 0) n = 0 := by")
W("  apply L_of_D3_D6 _ n hn; intro m hm; unfold op_D3_D6")
W("  by_cases h3 : m % 3 = 0")
W("  · have h3a : (m - 3) % 3 = 0 := by omega")
W("    have h3b : (m - 6) % 3 = 0 := by omega")
W("    have h3c : (m - 9) % 3 = 0 := by omega")
W("    simp only [h3, h3a, h3b, h3c, ite_true]")
W("    have hstep1 : (((a * (m / 3) - b) / 2 : ℕ) : ℤ) - (((a * ((m - 6) / 3) - b) / 2 : ℕ) : ℤ) = (a : ℤ) := by")
W("      have hk : m / 3 = (m - 6) / 3 + 2 := by omega")
W("      have hge : b ≤ a * ((m - 6) / 3) := le_trans hb (Nat.mul_le_mul_left a (by omega))")
W("      have hmul : a * (m / 3) = a * ((m - 6) / 3) + a * 2 := by rw [hk]; ring")
W("      have h1 : a * (m / 3) - b = (a * ((m - 6) / 3) - b) + a * 2 := by omega")
W("      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]; push_cast; ring")
W("    have hstep2 : (((a * ((m - 3) / 3) - b) / 2 : ℕ) : ℤ) - (((a * ((m - 9) / 3) - b) / 2 : ℕ) : ℤ) = (a : ℤ) := by")
W("      have hk : (m - 3) / 3 = (m - 9) / 3 + 2 := by omega")
W("      have hge : b ≤ a * ((m - 9) / 3) := le_trans hb (Nat.mul_le_mul_left a (by omega))")
W("      have hmul : a * ((m - 3) / 3) = a * ((m - 9) / 3) + a * 2 := by rw [hk]; ring")
W("      have h1 : a * ((m - 3) / 3) - b = (a * ((m - 9) / 3) - b) + a * 2 := by omega")
W("      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]; push_cast; ring")
W("    linarith")
W("  · have h3a : (m - 3) % 3 ≠ 0 := by omega")
W("    have h3b : (m - 6) % 3 ≠ 0 := by omega")
W("    have h3c : (m - 9) % 3 ≠ 0 := by omega")
W("    simp [h3, h3a, h3b, h3c]")
W("")
W("lemma L_mul_p4 (f g : ℕ → ℤ) (cf cg : ℤ)")
W("    (hf : ∀ m, 16 ≤ m → f m = f (m - 4) + cf)")
W("    (hg : ∀ m, 16 ≤ m → g m = g (m - 4) + cg) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => f m * g m) n = 0 := by")
W("  apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2; dsimp only")
W("  have f0 := hf m (by omega); have f1 := hf (m - 1) (by omega)")
W("  have f4 := hf (m - 4) (by omega); have f5 := hf (m - 5) (by omega)")
W("  have g0 := hg m (by omega); have g1 := hg (m - 1) (by omega)")
W("  have g4 := hg (m - 4) (by omega); have g5 := hg (m - 5) (by omega)")
W("  simp only [Nat.sub_sub] at f0 f1 f4 f5 g0 g1 g4 g5")
W("  rw [f0, f1, f4, f5, g0, g1, g4, g5]; ring")
W("")
W("lemma L_mul_p3 (f g : ℕ → ℤ) (cf cg : ℤ)")
W("    (hf : ∀ m, 15 ≤ m → f m = f (m - 3) + cf)")
W("    (hg : ∀ m, 15 ≤ m → g m = g (m - 3) + cg) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => f m * g m) n = 0 := by")
W("  apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3; dsimp only")
W("  have f0 := hf m (by omega); have f3 := hf (m - 3) (by omega); have f6 := hf (m - 6) (by omega)")
W("  have g0 := hg m (by omega); have g3 := hg (m - 3) (by omega); have g6 := hg (m - 6) (by omega)")
W("  simp only [Nat.sub_sub] at f0 f3 f6 g0 g3 g6")
W("  rw [f0, f3, f6, g0, g3, g6]; ring")
W("")
W("lemma L_mul3_p2 (f g h : ℕ → ℤ) (cf cg ch : ℤ)")
W("    (hf : ∀ m, 14 ≤ m → f m = f (m - 2) + cf)")
W("    (hg : ∀ m, 14 ≤ m → g m = g (m - 2) + cg)")
W("    (hh : ∀ m, 14 ≤ m → h m = h (m - 2) + ch) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => f m * g m * h m) n = 0 := by")
W("  apply L_of_D1_D2_3 _ n hn; intro m hm; unfold op_D1_D2_3; dsimp only")
W("  have f0 := hf m (by omega); have f1 := hf (m-1) (by omega); have f2 := hf (m-2) (by omega)")
W("  have f3 := hf (m-3) (by omega); have f4 := hf (m-4) (by omega); have f5 := hf (m-5) (by omega)")
W("  have g0 := hg m (by omega); have g1 := hg (m-1) (by omega); have g2 := hg (m-2) (by omega)")
W("  have g3 := hg (m-3) (by omega); have g4 := hg (m-4) (by omega); have g5 := hg (m-5) (by omega)")
W("  have h0 := hh m (by omega); have h1 := hh (m-1) (by omega); have h2 := hh (m-2) (by omega)")
W("  have h3 := hh (m-3) (by omega); have h4 := hh (m-4) (by omega); have h5 := hh (m-5) (by omega)")
W("  simp only [Nat.sub_sub] at f0 f1 f2 f3 f4 f5 g0 g1 g2 g3 g4 g5 h0 h1 h2 h3 h4 h5")
W("  rw [f0, f1, f2, f3, f4, f5, g0, g1, g2, g3, g4, g5, h0, h1, h2, h3, h4, h5]; ring")
W("")
W("lemma shift_id_step (d : ℕ) : ∀ m, 12 + d ≤ m → (m : ℤ) = ((m - d : ℕ) : ℤ) + (d : ℤ) := fun m hm => by omega")
W("lemma shift_m_step2 : ∀ m, 14 ≤ m → (((m - 1) / 2 : ℕ) : ℤ) = ((((m - 2) - 1) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("lemma shift_h_step2 : ∀ m, 14 ≤ m → ((m / 2 : ℕ) : ℤ) = (((m - 2) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("lemma shift_m_step4 : ∀ m, 16 ≤ m → (((m - 1) / 2 : ℕ) : ℤ) = ((((m - 4) - 1) / 2 : ℕ) : ℤ) + 2 := fun m hm => by omega")
W("lemma shift_h_step4 : ∀ m, 16 ≤ m → ((m / 2 : ℕ) : ℤ) = (((m - 4) / 2 : ℕ) : ℤ) + 2 := fun m hm => by omega")
W("lemma shift_k3_step3 : ∀ m, 15 ≤ m → ((m / 3 : ℕ) : ℤ) = (((m - 3) / 3 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("lemma shift_a4_step4 : ∀ m, 16 ≤ m → ((m / 4 : ℕ) : ℤ) = (((m - 4) / 4 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("lemma shift_m2_step4 : ∀ m, 16 ≤ m → ((((m - 1) / 2) / 2 : ℕ) : ℤ) = (((((m - 4) - 1) / 2) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("lemma shift_m2p_step4 : ∀ m, 16 ≤ m → (((((m - 1) / 2) + 1) / 2 : ℕ) : ℤ) = ((((((m - 4) - 1) / 2) + 1) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega")
W("")
W("lemma L_const (c : ℤ) (n : ℕ) (hn : 46 ≤ n) : L (fun _ => c) n = 0 := by")
W("  have h := L_poly4 c 0 0 0 0 n hn; simpa using h")
W("")
W("lemma L_deg2_p4 (u v : ℕ → ℤ) (cu cv : ℤ)")
W("    (hu : ∀ m, 16 ≤ m → u m = u (m - 4) + cu)")
W("    (hv : ∀ m, 16 ≤ m → v m = v (m - 4) + cv)")
W("    (c0 c1 c2 c3 c4 c5 : ℤ) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m)) n = 0 := by")
W("  repeat rw [L_add]")
W("  repeat rw [L_smul]")
W("  have hc0 := L_const c0 n hn")
W("  have h1 : L u n = 0 := L_of_shift_const (d := 4) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn")
W("  have h2 : L v n = 0 := L_of_shift_const (d := 4) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn")
W("  have h3 := L_mul_p4 u u cu cu hu hu n hn")
W("  have h4 := L_mul_p4 u v cu cv hu hv n hn")
W("  have h5 := L_mul_p4 v v cv cv hv hv n hn")
W("  rw [hc0, h1, h2, h3, h4, h5]; ring")
W("")
W("lemma L_deg2_p3 (u v : ℕ → ℤ) (cu cv : ℤ)")
W("    (hu : ∀ m, 15 ≤ m → u m = u (m - 3) + cu)")
W("    (hv : ∀ m, 15 ≤ m → v m = v (m - 3) + cv)")
W("    (c0 c1 c2 c3 c4 c5 : ℤ) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m)) n = 0 := by")
W("  repeat rw [L_add]")
W("  repeat rw [L_smul]")
W("  have hc0 := L_const c0 n hn")
W("  have h1 : L u n = 0 := L_of_shift_const (d := 3) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn")
W("  have h2 : L v n = 0 := L_of_shift_const (d := 3) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn")
W("  have h3 := L_mul_p3 u u cu cu hu hu n hn")
W("  have h4 := L_mul_p3 u v cu cv hu hv n hn")
W("  have h5 := L_mul_p3 v v cv cv hv hv n hn")
W("  rw [hc0, h1, h2, h3, h4, h5]; ring")
W("")
W("lemma L_deg3_p2 (u v : ℕ → ℤ) (cu cv : ℤ)")
W("    (hu : ∀ m, 14 ≤ m → u m = u (m - 2) + cu)")
W("    (hv : ∀ m, 14 ≤ m → v m = v (m - 2) + cv)")
W("    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ) (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m) +")
W("        c6 * (u m * u m * u m) + c7 * (u m * u m * v m) + c8 * (u m * v m * v m) + c9 * (v m * v m * v m)) n = 0 := by")
W("  repeat rw [L_add]")
W("  repeat rw [L_smul]")
W("  have h1c : ∀ m, 14 ≤ m → (1 : ℤ) = (1 : ℤ) + 0 := fun _ _ => by ring")
W("  have hc0 := L_const c0 n hn")
W("  have h1 : L u n = 0 := L_of_shift_const (d := 2) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn")
W("  have h2 : L v n = 0 := L_of_shift_const (d := 2) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn")
W("  have h3 : L (fun m => u m * u m) n = 0 := by simpa using L_mul3_p2 u u (fun _ => 1) cu cu 0 hu hu h1c n hn")
W("  have h4 : L (fun m => u m * v m) n = 0 := by simpa using L_mul3_p2 u v (fun _ => 1) cu cv 0 hu hv h1c n hn")
W("  have h5 : L (fun m => v m * v m) n = 0 := by simpa using L_mul3_p2 v v (fun _ => 1) cv cv 0 hv hv h1c n hn")
W("  have h6 := L_mul3_p2 u u u cu cu cu hu hu hu n hn")
W("  have h7 := L_mul3_p2 u u v cu cu cv hu hu hv n hn")
W("  have h8 := L_mul3_p2 u v v cu cv cv hu hv hv n hn")
W("  have h9 := L_mul3_p2 v v v cv cv cv hv hv hv n hn")
W("  rw [hc0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring")
W("")

# ============================================================================
# Part 4: Reusable Summation Helpers and All 42 Orbit Proofs
# ============================================================================
W("-- ============================================================================")
W("-- Part 4: Reusable Summation Helpers and All 42 Orbit Proofs")
W("-- ============================================================================")
W("")
W("lemma sum_Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℤ) :")
W("    ∑ x ∈ Finset.Ioc a c, f x = ∑ x ∈ Finset.Ioc a b, f x + ∑ x ∈ Finset.Ioc b c, f x := by")
W("  rw [← Finset.sum_union]")
W("  · congr 1; ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega")
W("  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega")
W("")
W("lemma two_mul_sum_Ioc_id (a b : ℕ) (h : a ≤ b) :")
W("    2 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) = (b : ℤ) * (b + 1) - (a : ℤ) * (a + 1) := by")
W("  induction b, h using Nat.le_induction with")
W("  | base => simp")
W("  | succ k hk ih =>")
W("    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]")
W("    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp")
W("    rw [h1, Finset.sum_singleton]; push_cast; ring")
W("")
W("lemma six_mul_sum_Ioc_sq (a b : ℕ) (h : a ≤ b) :")
W("    6 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) ^ 2 =")
W("      (b : ℤ) * (b + 1) * (2 * b + 1) - (a : ℤ) * (a + 1) * (2 * a + 1) := by")
W("  induction b, h using Nat.le_induction with")
W("  | base => simp")
W("  | succ k hk ih =>")
W("    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]")
W("    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp")
W("    rw [h1, Finset.sum_singleton]; push_cast; ring")
W("")
W("lemma four_mul_sum_Ioc_cube (a b : ℕ) (h : a ≤ b) :")
W("    4 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) ^ 3 =")
W("      ((b : ℤ) * (b + 1)) ^ 2 - ((a : ℤ) * (a + 1)) ^ 2 := by")
W("  induction b, h using Nat.le_induction with")
W("  | base => simp")
W("  | succ k hk ih =>")
W("    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]")
W("    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp")
W("    rw [h1, Finset.sum_singleton]; push_cast; ring")
W("")
W("lemma sum_Ioc_div2 (m : ℕ) :")
W("    ∑ x ∈ Finset.Ioc 0 m, ((x / 2 : ℕ) : ℤ) = ((m / 2 : ℕ) : ℤ) * (((m + 1) / 2 : ℕ) : ℤ) := by")
W("  induction m with")
W("  | zero => simp")
W("  | succ k ih =>")
W("    rw [sum_Ioc_split (Nat.zero_le k) (Nat.le_succ k), ih]")
W("    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp")
W("    rw [h1, Finset.sum_singleton]")
W("    by_cases hp : k % 2 = 0")
W("    · have a1 : ((k + 1) / 2 : ℕ) = k / 2 := by omega")
W("      have a2 : ((k + 1 + 1) / 2 : ℕ) = k / 2 + 1 := by omega")
W("      rw [a1, a2]; push_cast; ring")
W("    · have a1 : ((k + 1) / 2 : ℕ) = k / 2 + 1 := by omega")
W("      have a2 : ((k + 1 + 1) / 2 : ℕ) = k / 2 + 1 := by omega")
W("      rw [a1, a2]; push_cast; ring")
W("")
W("lemma orbCount_eq_card {r : Fin 42} {n : ℕ} {α : Type*} [DecidableEq α] (S : Finset α)")
W("    (toV : α → Vec4) (fromV : Vec4 → α)")
W("    (h_mem : ∀ a ∈ S, toV a ∈ orbSet r n)")
W("    (h_from : ∀ c ∈ orbSet r n, fromV c ∈ S)")
W("    (h_left : ∀ a ∈ S, fromV (toV a) = a)")
W("    (h_right : ∀ c ∈ orbSet r n, toV (fromV c) = c) :")
W("    (orbSet r n).card = S.card := by")
W("  symm")
W("  exact Finset.card_bij (fun a _ => toV a) h_mem")
W("    (fun a₁ ha₁ a₂ ha₂ h => by rw [← h_left a₁ ha₁, ← h_left a₂ ha₂, h])")
W("    (fun c hc => ⟨fromV c, h_from c hc, h_right c hc⟩)")
W("")

# Emit orbRows_k := rfl unfolding lemmas for all 42 orbits!
for oid in range(42):
    W(f"lemma orbRows_{oid} : orbRows ⟨{oid}, by decide⟩ = {fmt_list([fmt_vec5(v) for v in orb_rows[oid]])} := rfl")
W("")

# Helper: remember to always `rcases c with ⟨c0, c1, c2, c3⟩` before `omega`!
# Dim 0: Orbit 41
W("-- Dim 0: Orbit 41")
W("lemma L_orb_41 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨41, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  rw [L_congr hn (g := fun m => if m % 3 = 0 then (1 : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]")
W("  · exact L_div3_quad 1 0 0 n hn")
W("  · intro m hm")
W("    by_cases h3 : m % 3 = 0")
W("    · simp only [h3, ite_true, zero_mul, add_zero]")
W("      have hc : (orbSet ⟨41, by decide⟩ m).card = ({()} : Finset Unit).card := by")
W("        apply orbCount_eq_card {()} (fun _ => (m/3, m/3, m/3, m/3)) (fun _ => ())")
W("        · intro _ _; simp only [mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("        · intro c _; simp")
W("        · intro a _; rfl")
W("        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("          simp only [mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("      rw [hc]; simp")
W("    · simp only [h3, ite_false]")
W("      have hempty : orbSet ⟨41, by decide⟩ m = ∅ := by")
W("        ext c; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      rw [hempty]; simp")
W("")

# Dim 1: Orbs 24..40
W("-- Dim 1: Orbs 24..40")
for oid in range(24, 41):
    B = orb_B[oid]
    pivs = []
    for row in B:
        for j in range(4):
            if row[j] != 0:
                pivs.append((j, row)); break
    piv_cols = {j for j, _ in pivs}
    fc = [j for j in range(4) if j not in piv_cols][0]
    c_lin = [(Fraction(0), Fraction(0))] * 4
    c_lin[fc] = (Fraction(1), Fraction(0))
    for j, row in pivs: c_lin[j] = (-row[fc], -row[4])
    lo_slope = max(-(sum(f[j]*c_lin[j][1] for j in range(4)) + f[4]) / sum(f[j]*c_lin[j][0] for j in range(4))
                   for f in forms if sum(f[j]*c_lin[j][0] for j in range(4)) > 0)
    hi_slope = min(-(sum(f[j]*c_lin[j][1] for j in range(4)) + f[4]) / sum(f[j]*c_lin[j][0] for j in range(4))
                   for f in forms if sum(f[j]*c_lin[j][0] for j in range(4)) < 0)
    need_div3 = any(row[fc].denominator == 1 and row[4].denominator == 3 for _, row in pivs)
    need_par2 = any(row[fc].denominator == 2 for _, row in pivs)
    proj_names = ["c.1", "c.2.1", "c.2.2.1", "c.2.2.2"]

    def fmt_nat_lin(slope_t, slope_n, t_var, n_var):
        den = math.lcm(slope_t.denominator, slope_n.denominator)
        at, an = int(slope_t * den), int(slope_n * den)
        pos, neg = [], []
        if an > 0: pos.append(f"{an} * {n_var}" if an != 1 else n_var)
        elif an < 0: neg.append(f"{-an} * {n_var}" if an != -1 else n_var)
        if at > 0: pos.append(f"{at} * {t_var}" if at != 1 else t_var)
        elif at < 0: neg.append(f"{-at} * {t_var}" if at != -1 else t_var)
        expr = " + ".join(pos) if pos else "0"
        if neg: expr = f"({expr} - {' - '.join(neg)})"
        if den != 1: expr = f"({expr}) / {den}"
        return expr

    if need_div3:
        s1, s2 = lo_slope * 3, hi_slope * 3
        a1, d1 = s1.numerator, s1.denominator
        a2, d2 = s2.numerator, s2.denominator
        toV = "(" + ", ".join(fmt_nat_lin(c_lin[j][0], c_lin[j][1], "t", "m") for j in range(4)) + ")"
        fromV = proj_names[fc]
        lo_e = f"({a1} * (m / 3)) / {d1}" if a1 > 0 else "0"
        hi_e = f"({a2} * (m / 3) - 1) / {d2}"
        W(f"lemma L_orb_{oid} (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨{oid}, by decide⟩ m).card : ℤ)) n = 0 := by")
        if d2 == 1 and a1 == 0:
            W(f"  rw [L_congr hn (g := fun m => if m % 3 = 0 then (-1 : ℤ) + {a2} * ((m / 3 : ℕ) : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]")
            W(f"  · exact L_div3_quad (-1) {a2} 0 n hn")
        elif d2 == 2 and a1 == 0:
            W(f"  rw [L_congr hn (g := fun m => if m % 3 = 0 then ((({a2} * (m / 3) - 1) / 2 : ℕ) : ℤ) else 0)]")
            W(f"  · exact L_div3_div2 {a2} 1 (by omega) n hn")
        else:
            W(f"  rw [L_congr hn (g := fun m => (if m % 3 = 0 then ((({a2} * (m / 3) - 1) / 2 : ℕ) : ℤ) else 0) -")
            W(f"      (if m % 3 = 0 then ((({a1} * (m / 3) - 0) / 2 : ℕ) : ℤ) else 0))]")
            W(f"  · rw [L_sub, L_div3_div2 {a2} 1 (by omega) n hn, L_div3_div2 {a1} 0 (by omega) n hn]; ring")
        W("  · intro m hm")
        W("    by_cases h3 : m % 3 = 0")
        W(f"    · have hc : (orbSet ⟨{oid}, by decide⟩ m).card = (Finset.Ioc ({lo_e}) ({hi_e})).card := by")
        W(f"        apply orbCount_eq_card (Finset.Ioc ({lo_e}) ({hi_e})) (fun t => {toV}) (fun c => {fromV})")
        W("        · intro t ht; simp only [Finset.mem_Ioc] at ht")
        W(f"          simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
        W("        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]")
        W(f"          simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
        W("        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega")
        W("        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
        W(f"          simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
        W("          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
        W("      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega")
        W(f"    · have hempty : orbSet ⟨{oid}, by decide⟩ m = ∅ := by")
        W("        ext c; rcases c with ⟨c0, c1, c2, c3⟩")
        W(f"        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
        W("      rw [hempty]; simp [h3]")
        W("")
    elif need_par2:
        s1, s2 = (1 - hi_slope) / 2, (1 - lo_slope) / 2
        a1, d1 = s1.numerator, s1.denominator
        a2, d2 = s2.numerator, s2.denominator
        k_lin = [(-2 * c_lin[j][0], c_lin[j][0] + c_lin[j][1]) for j in range(4)]
        toV = "(" + ", ".join(fmt_nat_lin(k_lin[j][0], k_lin[j][1], "k", "m") for j in range(4)) + ")"
        fromV = f"(m - {proj_names[fc]}) / 2"
        lo_e = f"({a1} * m) / {d1}"
        hi_e = f"({a2} * m - 1) / {d2}"
        W(f"lemma L_orb_{oid} (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨{oid}, by decide⟩ m).card : ℤ)) n = 0 := by")
        W(f"  rw [L_congr hn (g := fun m => ((({a2} * m - 1) / {d2} : ℕ) : ℤ) - ((({a1} * m + 0) / {d1} : ℕ) : ℤ))]")
        W(f"  · rw [L_sub, L_floor_nat_sub {a2} 1 {d2} (by omega) (by omega) n hn, L_floor_nat {a1} 0 {d1} (by omega) n hn]; ring")
        W("  · intro m hm")
        W(f"    have hc : (orbSet ⟨{oid}, by decide⟩ m).card = (Finset.Ioc ({lo_e}) ({hi_e})).card := by")
        W(f"      apply orbCount_eq_card (Finset.Ioc ({lo_e}) ({hi_e})) (fun k => {toV}) (fun c => {fromV})")
        W("      · intro k hk; simp only [Finset.mem_Ioc] at hk")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
        W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
        W("      · intro k hk; simp only [Finset.mem_Ioc] at hk; dsimp only; try omega")
        W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
        W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
        W("    rw [hc, Nat.card_Ioc]; omega")
        W("")
    else:
        a1, d1 = lo_slope.numerator, lo_slope.denominator
        a2, d2 = hi_slope.numerator, hi_slope.denominator
        toV = "(" + ", ".join(fmt_nat_lin(c_lin[j][0], c_lin[j][1], "t", "m") for j in range(4)) + ")"
        fromV = proj_names[fc]
        lo_e = f"({a1} * m) / {d1}" if a1 > 0 else "0"
        hi_e = f"({a2} * m - 1) / {d2}"
        W(f"lemma L_orb_{oid} (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨{oid}, by decide⟩ m).card : ℤ)) n = 0 := by")
        W(f"  rw [L_congr hn (g := fun m => ((({a2} * m - 1) / {d2} : ℕ) : ℤ) - ((({a1} * m + 0) / {d1} : ℕ) : ℤ))]")
        W(f"  · rw [L_sub, L_floor_nat_sub {a2} 1 {d2} (by omega) (by omega) n hn, L_floor_nat {a1} 0 {d1} (by omega) n hn]; ring")
        W("  · intro m hm")
        W(f"    have hc : (orbSet ⟨{oid}, by decide⟩ m).card = (Finset.Ioc ({lo_e}) ({hi_e})).card := by")
        W(f"      apply orbCount_eq_card (Finset.Ioc ({lo_e}) ({hi_e})) (fun t => {toV}) (fun c => {fromV})")
        W("      · intro t ht; simp only [Finset.mem_Ioc] at ht")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
        W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
        W("      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega")
        W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
        W(f"        simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
        W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
        W("    rw [hc, Nat.card_Ioc]; omega")
        W("")

# Dim 2: Orbs 6..23
W("-- Dim 2: Orbs 6..23")

def emit_dim2_sigma(oid, A_expr, B_expr, lo_expr, hi_expr, toV_expr, fromV_expr, extra_body):
    W(f"lemma orb_{oid}_card (m : ℕ) (hm : 12 ≤ m) :")
    W(f"    (orbSet ⟨{oid}, by decide⟩ m).card = ∑ x ∈ Finset.Ioc ({A_expr}) ({B_expr}), (({hi_expr}) - ({lo_expr})) := by")
    W(f"  have hc : (orbSet ⟨{oid}, by decide⟩ m).card =")
    W(f"      ((Finset.Ioc ({A_expr}) ({B_expr})).sigma (fun x => Finset.Ioc ({lo_expr}) ({hi_expr}))).card := by")
    W(f"    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; {toV_expr}) (fun c => {fromV_expr})")
    W("    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
    W(f"      simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
    W("    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
    W(f"      simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
    W("    · intro p _; rcases p with ⟨x, y⟩; rfl")
    W("    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
    W(f"      simp only [mem_orbSet, Valid, orbOk, orbRows_{oid}, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
    W("      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
    W("  rw [hc, Finset.card_sigma]")
    W("  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _")
    W("")
    for line in extra_body: W(line)
    W("")

emit_dim2_sigma(6, "0", "(m - 1) / 2", "0", "(m - 1) / 2", "(x, x, y, y)", "⟨c.2.1, c.2.2.2⟩", [
    "lemma L_orb_6 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨6, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]",
    "  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 0 0 0 1 n hn",
    "  · intro m hm; rw [orb_6_card m hm]; simp [Nat.card_Ioc]; try ring",
])

emit_dim2_sigma(7, "0", "m - 2", "0", "m - 1 - x", "(x, y, x, y)", "⟨c.2.2.1, c.2.2.2⟩", [
    "lemma L_orb_7 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨7, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 + (-3)*(m:ℤ) + 1*(m:ℤ)^2 + 0*(m:ℤ)^3 + 0*(m:ℤ)^4)]",
    "  · exact L_poly4 2 (-3) 1 0 0 n hn",
    "  · intro m hm; rw [orb_7_card m hm]; push_cast",
    "    have hsub : ∑ x ∈ Finset.Ioc 0 (m - 2), (((m - 1 - x : ℕ) : ℤ)) = ∑ x ∈ Finset.Ioc 0 (m - 2), (((m : ℤ) - 1) - (x : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    simp only [Nat.sub_zero, hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_sub]",
    "    have hs := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)",
    "    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega",
    "    rw [hm2] at hs ⊢; ring_nf at hs ⊢; linarith",
])

emit_dim2_sigma(8, "0", "(m - 1) / 2", "3 * x - m", "min (2 * x) (m - x) - 1", "(x, 2 * x - y, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma L_orb_8 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨8, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m =>",
    "      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-2)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +",
    "      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]",
    "  · rw [L_add]",
    "    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-2) n hn]",
    "    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring",
    "  · intro m hm; rw [orb_8_card m hm]; simp only [Nat.cast_sum]",
    "    rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]",
    "    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * x) (m - x) - 1 - (3 * x - m) : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc 0 (m / 3), (2 * (x : ℤ) - 1) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * x) (m - x) - 1 - (3 * x - m) : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((2 * (m : ℤ) - 1) - 4 * (x : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]",
    "    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]",
    "    have s1 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)",
    "    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)",
    "    have hsub : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega",
    "    rw [hsub]; ring_nf at s1 s2 ⊢; linarith",
])

emit_dim2_sigma(9, "0", "(m - 1) / 2", "m - 3 * x", "(2 * m - 3 * x - 1) / 2", "(x, m - 2 * x, 3 * x + y - m, y)", "⟨c.1, c.2.2.2⟩", [
    "lemma L_orb_9 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨9, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m =>",
    "      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +",
    "      ((-2) * ((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ)) +",
    "      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]",
    "  · rw [L_add, L_add]",
    "    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn]",
    "    have hm2 : L (fun m => (-2 : ℤ) * (((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ))) n = 0 := by",
    "      rw [L_smul, L_mul_p4 _ _ 1 1 shift_m2_step4 shift_m2p_step4 n hn]; ring",
    "    have hm2' : L (fun m => (-2 : ℤ) * ((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ)) n = 0 := by",
    "      simpa [mul_assoc] using hm2",
    "    rw [hm2', L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring",
    "  · intro m hm; rw [orb_9_card m hm]; simp only [Nat.cast_sum]",
    "    have hsplit : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ)) -",
    "        ∑ x ∈ Finset.Ioc 0 (m / 3), ((m : ℤ) - 3 * (x : ℤ)) := by",
    "      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]",
    "      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2) (f := fun x => ((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ))]",
    "      have ha : ∑ x ∈ Finset.Ioc 0 (m / 3), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =",
    "          ∑ x ∈ Finset.Ioc 0 (m / 3), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ) - ((m : ℤ) - 3 * (x : ℤ))) := by",
    "        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "      have hb : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =",
    "          ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ)) := by",
    "        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "      rw [ha, hb, Finset.sum_sub_distrib]; ring",
    "    rw [hsplit]",
    "    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sum_Ioc_div2]",
    "    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)",
    "    have s2 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)",
    "    ring_nf at s1 s2 ⊢; linarith",
])

W("lemma L_common_10 (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => 2 * (∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))) n = 0 := by")
W("  rw [L_congr hn (g := fun m =>")
W("      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +")
W("      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]")
W("  · rw [L_add]")
W("    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn]")
W("    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring")
W("  · intro m hm")
W("    rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]")
W("    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 (m / 3), (2 * (x : ℤ) - 1) := by")
W("      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega")
W("    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ)) := by")
W("      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega")
W("    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]")
W("    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)")
W("    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)")
W("    have hsub : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega")
W("    rw [hsub]; ring_nf at s1 s2 ⊢; linarith")
W("")

emit_dim2_sigma(10, "0", "(m - 1) / 2", "0", "min (2 * x) (m - x) - 1", "(x, m - x - y, y, m - 2 * x)", "⟨c.1, c.2.2.1⟩", [
    "lemma L_orb_10 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨10, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]",
    "  · exact L_common_10 n hn",
    "  · intro m hm; rw [orb_10_card m hm]; simp",
])

emit_dim2_sigma(11, "m / 4", "(m - 1) / 2", "0", "min (2 * x) (m - x) - 1", "(m - 2 * x, m - 2 * x, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma L_orb_11 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨11, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m =>",
    "      (2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ)) -",
    "      ((0:ℤ) + 0*(m:ℤ) + 0*((m/4:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*((m/4:ℕ):ℤ)) + 2*(((m/4:ℕ):ℤ)*((m/4:ℕ):ℤ))))]",
    "  · rw [L_sub, L_common_10 n hn, L_deg2_p4 (fun m => (m:ℤ)) (fun m => ((m/4:ℕ):ℤ)) 4 1 (shift_id_step 4) shift_a4_step4 0 0 0 0 0 2 n hn]; ring",
    "  · intro m hm; rw [orb_11_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]",
    "    rw [sum_Ioc_split (Nat.zero_le (m / 4)) (by omega : m / 4 ≤ (m - 1) / 2) (f := fun x => ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]",
    "    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 4), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 (m / 4), (2 * (x : ℤ) - 1) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]",
    "    have s1 := two_mul_sum_Ioc_id 0 (m / 4) (Nat.zero_le _)",
    "    ring_nf at s1 ⊢; linarith",
])

emit_dim2_sigma(12, "0", "(m - 1) / 2", "0", "2 * x - 1", "(m - 2 * x, y, m - 2 * x, x)", "⟨c.2.2.2, c.2.1⟩", [
    "lemma L_orb_12 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨12, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]",
    "  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 0 0 0 1 n hn",
    "  · intro m hm; rw [orb_12_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]",
    "    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((2 * x - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (2 * (x : ℤ) - 1) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]",
    "    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)",
    "    ring_nf at s1 ⊢; linarith",
])

W("lemma L_orb_13 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨13, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 2) (by decide)")
W("  rw [L_congr hn (g := fun m => if m % 3 = 0 then (2 : ℤ) + (-7) * ((m / 3 : ℕ) : ℤ) + 7 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]")
W("  · exact L_div3_quad 2 (-7) 7 n hn")
W("  · intro m hm")
W("    by_cases h3 : m % 3 = 0")
W("    · simp only [h3, ite_true]")
W("      have hc : (orbSet ⟨13, by decide⟩ m).card = ((Finset.Ioc 0 (2 * (m / 3) - 1)).sigma (fun x => Finset.Ioc 0 (min (2 * (m / 3)) (3 * (m / 3) - x) - 1))).card := by")
W("        apply orbCount_eq_card _ (fun p => (m / 3, p.1, p.2, m / 3)) (fun c => ⟨c.2.1, c.2.2.1⟩)")
W("        · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
W("          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("        · intro p _; rcases p with ⟨x, y⟩; rfl")
W("        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("      rw [hc, Finset.card_sigma]; simp only [Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]")
W("      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ 2 * (m / 3) - 1)]")
W("      have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * (m / 3)) (3 * (m / 3) - x) - 1 : ℕ) : ℤ) =")
W("          ∑ _ ∈ Finset.Ioc 0 (m / 3), (2 * ((m / 3 : ℕ) : ℤ) - 1) := by")
W("        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega")
W("      have h2 : ∑ x ∈ Finset.Ioc (m / 3) (2 * (m / 3) - 1), ((min (2 * (m / 3)) (3 * (m / 3) - x) - 1 : ℕ) : ℤ) =")
W("          ∑ x ∈ Finset.Ioc (m / 3) (2 * (m / 3) - 1), ((3 * ((m / 3 : ℕ) : ℤ) - 1) - (x : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega")
W("      rw [h1, h2]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have s2 := two_mul_sum_Ioc_id (m / 3) (2 * (m / 3) - 1) (by omega)")
W("      have hb1 : ((2 * (m / 3) - 1 : ℕ) : ℤ) = 2 * ((m / 3 : ℕ) : ℤ) - 1 := by omega")
W("      have hb2 : ((2 * (m / 3) - 1 - m / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega")
W("      rw [hb1] at s2; rw [hb2]; ring_nf at s2 ⊢; linarith")
W("    · simp only [h3, ite_false]")
W("      have hempty : orbSet ⟨13, by decide⟩ m = ∅ := by")
W("        ext c; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      rw [hempty]; simp")
W("")

emit_dim2_sigma(14, "m / 4", "(m - 1) / 2", "0", "min (2 * m - 4 * x) (m - x) - 1", "(m - 2 * x, 4 * x - m, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma L_orb_14 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨14, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m =>",
    "      ((0:ℤ) + 0*(m:ℤ) + (-6)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 4*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +",
    "      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))) +",
    "      ((0:ℤ) + 0*(m:ℤ) + 3*((m/4:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/4:ℕ):ℤ)) + 1*(((m/4:ℕ):ℤ)*((m/4:ℕ):ℤ))))]",
    "  · rw [L_add, L_add]",
    "    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-6) 0 4 (-4) n hn]",
    "    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]",
    "    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => ((m/4:ℕ):ℤ)) 4 1 (shift_id_step 4) shift_a4_step4 0 0 3 0 (-2) 1 n hn]; ring",
    "  · intro m hm; rw [orb_14_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]",
    "    rw [sum_Ioc_split (by omega : m / 4 ≤ m / 3) (by omega : m / 3 ≤ (m - 1) / 2)]",
    "    have h1 : ∑ x ∈ Finset.Ioc (m / 4) (m / 3), ((min (2 * m - 4 * x) (m - x) - 1 : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc (m / 4) (m / 3), (((m : ℤ) - 1) - (x : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * m - 4 * x) (m - x) - 1 : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((2 * (m : ℤ) - 1) - 4 * (x : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, h2]",
    "    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]",
    "    have s1 := two_mul_sum_Ioc_id (m / 4) (m / 3) (by omega)",
    "    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)",
    "    have hb1 : ((m / 3 - m / 4 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - ((m / 4 : ℕ) : ℤ) := by omega",
    "    have hb2 : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega",
    "    rw [hb1, hb2]; ring_nf at s1 s2 ⊢; linarith",
])

emit_dim2_sigma(15, "0", "(m - 1) / 2", "0", "min (2 * x) (m - x) - 1", "(m - 2 * x, 2 * x - y, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma L_orb_15 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨15, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]",
    "  · exact L_common_10 n hn",
    "  · intro m hm; rw [orb_15_card m hm]; simp",
])

emit_dim2_sigma(16, "0", "(m - 1) / 2", "0", "min (2 * x) (m - x) - 1", "(m - 2 * x, y, x, x)", "⟨c.2.2.2, c.2.1⟩", [
    "lemma L_orb_16 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨16, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]",
    "  · exact L_common_10 n hn",
    "  · intro m hm; rw [orb_16_card m hm]; simp",
])

emit_dim2_sigma(17, "0", "(m - 1) / 2", "0", "min (2 * x - 1) ((m - 1) / 2)", "(m - 2 * x, y, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma orb_17_closed (m : ℕ) (hm : 12 ≤ m) :",
    "    ((orbSet ⟨17, by decide⟩ m).card : ℤ) =",
    "      (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ) * (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ))) +",
    "      ((((m - 1) / 2 : ℕ) : ℤ) - (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ))) * (((m - 1) / 2 : ℕ) : ℤ) := by",
    "  rw [orb_17_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]",
    "  set M := (m - 1) / 2; set K := (M + 1) / 2",
    "  rw [sum_Ioc_split (Nat.zero_le K) (by omega : K ≤ M)]",
    "  have h1 : ∑ x ∈ Finset.Ioc 0 K, ((min (2 * x - 1) M : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 K, (2 * (x : ℤ) - 1) := by",
    "    apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "  have h2 : ∑ x ∈ Finset.Ioc K M, ((min (2 * x - 1) M : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc K M, (M : ℤ) := by",
    "    apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "  rw [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]",
    "  have s1 := two_mul_sum_Ioc_id 0 K (Nat.zero_le _)",
    "  have hsub : ((M - K : ℕ) : ℤ) = (M : ℤ) - (K : ℤ) := by omega",
    "  rw [hsub]; ring_nf at s1 ⊢; linarith",
    "",
    "lemma L_orb_17 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨17, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*(((((m-1)/2+1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((((m-1)/2+1)/2:ℕ):ℤ))) + 1*((((((m-1)/2+1)/2:ℕ):ℤ))*(((((m-1)/2+1)/2:ℕ):ℤ))))]",
    "  · exact L_deg2_p4 (fun m => (((m-1)/2:ℕ):ℤ)) (fun m => (((((m-1)/2)+1)/2:ℕ):ℤ)) 2 1 shift_m_step4 shift_m2p_step4 0 0 0 1 (-1) 1 n hn",
    "  · intro m hm; rw [orb_17_closed m hm]; ring",
])

W("lemma L_common_18 (n : ℕ) (hn : 46 ≤ n) :")
W("    L (fun m => 2 * (∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))) n = 0 := by")
W("  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]")
W("  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn")
W("  · intro m hm")
W("    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ)) := by")
W("      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega")
W("    rw [h1, Finset.sum_sub_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    ring_nf at s1 ⊢; linarith")
W("")

emit_dim2_sigma(18, "0", "(m - 1) / 2", "0", "m - 1 - x", "(m - 2 * x, x, y, x)", "⟨c.2.2.2, c.2.2.1⟩", [
    "lemma L_orb_18 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨18, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]",
    "  · exact L_common_18 n hn",
    "  · intro m hm; rw [orb_18_card m hm]; simp",
])

emit_dim2_sigma(19, "0", "(m - 1) / 2", "x / 2", "min (2 * x - 1) ((m - 1) / 2)", "(m - 2 * y, x, m - 2 * x, y)", "⟨c.2.1, c.2.2.2⟩", [
    "lemma L_orb_19 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨19, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m => ((orbSet ⟨17, by decide⟩ m).card : ℤ) - ((((m-1)/2)/2 : ℕ) : ℤ) * (((((m-1)/2)+1)/2 : ℕ) : ℤ))]",
    "  · rw [L_sub, L_orb_17 n hn, L_mul_p4 _ _ 1 1 shift_m2_step4 shift_m2p_step4 n hn]; ring",
    "  · intro m hm; rw [orb_19_card m hm, orb_17_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]",
    "    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x - 1) ((m - 1) / 2) - x / 2 : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((min (2 * x - 1) ((m - 1) / 2) : ℕ) : ℤ) - ((x / 2 : ℕ) : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, Finset.sum_sub_distrib, sum_Ioc_div2]",
])

emit_dim2_sigma(20, "0", "(m - 1) / 2", "m / 2 - x", "(m - 1) / 2", "(m - 2 * y, m - 2 * x, x, y)", "⟨c.2.2.1, c.2.2.2⟩", [
    "lemma L_orb_20 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨20, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => (0:ℤ) + 1*(((m-1)/2:ℕ):ℤ) + 0*((m/2:ℕ):ℤ) + 3*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-2)*((((m-1)/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 0*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)))]",
    "  · exact L_deg2_p4 (fun m => (((m-1)/2:ℕ):ℤ)) (fun m => ((m/2:ℕ):ℤ)) 2 2 shift_m_step4 shift_h_step4 0 1 0 3 (-2) 0 n hn",
    "  · intro m hm; rw [orb_20_card m hm]; simp only [Nat.cast_sum]",
    "    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m - 1) / 2 - (m / 2 - x) : ℕ) : ℤ) =",
    "        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((((m - 1) / 2 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) + (x : ℤ)) := by",
    "      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega",
    "    rw [h1, Finset.sum_add_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]",
    "    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)",
    "    ring_nf at s1 ⊢; linarith",
])

emit_dim2_sigma(21, "0", "(m - 1) / 2", "0", "m - 1 - x", "(x, y, x, x)", "⟨c.2.2.2, c.2.1⟩", [
    "lemma L_orb_21 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨21, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]",
    "  · exact L_common_18 n hn",
    "  · intro m hm; rw [orb_21_card m hm]; simp",
])

emit_dim2_sigma(22, "0", "(m - 1) / 2", "0", "m - 1 - x", "(m - x - y, y, x, x)", "⟨c.2.2.2, c.2.1⟩", [
    "lemma L_orb_22 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨22, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  apply L_eq_zero_of_mul (c := 2) (by decide)",
    "  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]",
    "  · exact L_common_18 n hn",
    "  · intro m hm; rw [orb_22_card m hm]; simp",
])

emit_dim2_sigma(23, "0", "m - 2", "0", "m - 1 - x", "(x, m - x - y, x, y)", "⟨c.2.2.1, c.2.2.2⟩", [
    "lemma L_orb_23 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨23, by decide⟩ m).card : ℤ)) n = 0 := by",
    "  rw [L_congr hn (g := fun m => ((orbSet ⟨7, by decide⟩ m).card : ℤ))]",
    "  · exact L_orb_7 n hn",
    "  · intro m hm; rw [orb_23_card m hm, orb_7_card m hm]",
])

# Dim 3: Orbs 1..5
W("-- Dim 3: Orbs 1..5")

W("lemma L_orb_1 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨1, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 12) (by decide)")
W("  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 16*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-18)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]")
W("  · exact L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 16 0 (-18) 0 0 6 0 (-4) n hn")
W("  · intro m hm")
W("    have hc : (orbSet ⟨1, by decide⟩ m).card =")
W("        ((Finset.Ioc 0 ((m - 1) / 2)).sigma (fun x => (Finset.Ioc 0 (m - 1 - x)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.1, p.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)")
W("      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]")
W("    rw [Finset.mul_sum]")
W("    have hinner : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),")
W("        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("        6 * ((m : ℤ) - 1) * ((m : ℤ) - 2) + 12 * (x : ℤ) - 12 * (x : ℤ) ^ 2 := by")
W("      intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 1 - x)]")
W("      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      have hb : ∑ y ∈ Finset.Ioc x (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (m - 1 - x), (((m : ℤ) - 1) - (y : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have s1 := two_mul_sum_Ioc_id x (m - 1 - x) (by omega)")
W("      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega")
W("      have hb2 : ((m - 1 - x - x : ℕ) : ℤ) = (m : ℤ) - 1 - 2 * (x : ℤ) := by omega")
W("      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith")
W("    rw [Finset.sum_congr rfl hinner]")
W("    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    have s2 := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    ring_nf at s1 s2 ⊢; linarith")
W("")

W("lemma L_orb_2 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨2, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 6) (by decide)")
W("  rw [L_congr hn (g := fun m => (-6 : ℤ) + 13*(m:ℤ) + (-9)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4)]")
W("  · exact L_poly4 (-6) 13 (-9) 2 0 n hn")
W("  · intro m hm")
W("    have hc : (orbSet ⟨2, by decide⟩ m).card =")
W("        ((Finset.Ioc 0 (m - 2)).sigma (fun x => Finset.Ioc 0 (m - 1 - x) ×ˢ Finset.Ioc 0 (m - 1 - x))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.1, p.2.1, p.1, p.2.2)) (fun c => ⟨c.1, (c.2.1, c.2.2.2)⟩)")
W("      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc] at hp")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum, Nat.cast_mul]")
W("    have h1 : ∑ x ∈ Finset.Ioc 0 (m - 2), (((m - 1 - x : ℕ) : ℤ) * ((m - 1 - x : ℕ) : ℤ)) =")
W("        ∑ x ∈ Finset.Ioc 0 (m - 2), (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (x : ℤ) + (x : ℤ) ^ 2) := by")
W("      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      have : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega")
W("      rw [this]; ring")
W("    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]")
W("    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)")
W("    have s2 := six_mul_sum_Ioc_sq 0 (m - 2) (Nat.zero_le _)")
W("    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("    rw [hm2] at s1 s2 ⊢; have s1m := congr_arg ((m : ℤ) * ·) s1; ring_nf at s1 s2 s1m ⊢; linarith")
W("")

W("lemma L_orb_3 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨3, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 12) (by decide)")
W("  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 4*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-18)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 12*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-10)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]")
W("  · exact L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 4 0 0 (-18) 0 0 12 (-10) n hn")
W("  · intro m hm")
W("    have hc : (orbSet ⟨3, by decide⟩ m).card =")
W("        ((Finset.Ioc 0 ((m - 1) / 2)).sigma (fun x => (Finset.Ioc 0 (2 * x - 1)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.1, m - 2 * p.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)")
W("      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]")
W("    rw [Finset.mul_sum]")
W("    have hinner : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),")
W("        12 * (∑ y ∈ Finset.Ioc 0 (2 * x - 1), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("        (-12) * ((m : ℤ) - 1) + (24 * (m : ℤ) - 6) * (x : ℤ) - 30 * (x : ℤ) ^ 2 := by")
W("      intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ 2 * x - 1)]")
W("      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      have hb : ∑ y ∈ Finset.Ioc x (2 * x - 1), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (2 * x - 1), (((m : ℤ) - 1) - (y : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have s1 := two_mul_sum_Ioc_id x (2 * x - 1) (by omega)")
W("      have hb1 : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega")
W("      have hb2 : ((2 * x - 1 - x : ℕ) : ℤ) = (x : ℤ) - 1 := by omega")
W("      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith")
W("    rw [Finset.sum_congr rfl hinner]")
W("    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    have s2 := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    have s1m := congr_arg ((m : ℤ) * ·) s1; ring_nf at s1 s2 s1m ⊢; linarith")
W("")

W("lemma L_orb_4 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨4, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 12) (by decide)")
W("  rw [L_congr hn (g := fun m =>")
W("      ((0:ℤ) + 0*(m:ℤ) + 16*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-18)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +")
W("      ((-12:ℤ) + 26*(m:ℤ) + (-18)*(m:ℤ)^2 + 4*(m:ℤ)^3 + 0*(m:ℤ)^4) -")
W("      ((0:ℤ) + 0*(m:ℤ) + 26*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-36)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 18*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 12*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-12)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 4*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))))]")
W("  · rw [L_sub, L_add]")
W("    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 16 0 (-18) 0 0 6 0 (-4) n hn]")
W("    rw [L_poly4 (-12) 26 (-18) 4 0 n hn]")
W("    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 26 0 (-36) 18 0 12 (-12) 4 n hn]; ring")
W("  · intro m hm")
W("    have hc : (orbSet ⟨4, by decide⟩ m).card =")
W("        ((Finset.Ioc 0 (m - 2)).sigma (fun x => (Finset.Ioc 0 (m - 1 - x)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.1, m - p.1 - p.2.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)")
W("      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]")
W("    rw [sum_Ioc_split (Nat.zero_le ((m - 1) / 2)) (by omega : (m - 1) / 2 ≤ m - 2), mul_add, Finset.mul_sum, Finset.mul_sum]")
W("    have hpart1 : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),")
W("        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("        6 * ((m : ℤ) - 1) * ((m : ℤ) - 2) + 12 * (x : ℤ) - 12 * (x : ℤ) ^ 2 := by")
W("      intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 1 - x)]")
W("      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      have hb : ∑ y ∈ Finset.Ioc x (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (m - 1 - x), (((m : ℤ) - 1) - (y : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have s1 := two_mul_sum_Ioc_id x (m - 1 - x) (by omega)")
W("      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega")
W("      have hb2 : ((m - 1 - x - x : ℕ) : ℤ) = (m : ℤ) - 1 - 2 * (x : ℤ) := by omega")
W("      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith")
W("    have hpart2 : ∀ x ∈ Finset.Ioc ((m - 1) / 2) (m - 2),")
W("        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("        12 * (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (x : ℤ) + (x : ℤ) ^ 2) := by")
W("      intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      have ha : ∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (m - 1 - x), (((m : ℤ) - 1) - (x : ℤ)) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega")
W("      rw [ha]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega")
W("      rw [hb1]; ring")
W("    rw [Finset.sum_congr rfl hpart1, Finset.sum_congr rfl hpart2]")
W("    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1a := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    have s2a := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)")
W("    have s1b := two_mul_sum_Ioc_id ((m - 1) / 2) (m - 2) (by omega)")
W("    have s2b := six_mul_sum_Ioc_sq ((m - 1) / 2) (m - 2) (by omega)")
W("    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("    have hsub : ((m - 2 - (m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) - 2 - (((m - 1) / 2 : ℕ) : ℤ) := by omega")
W("    rw [hm2] at s1b s2b; have s1bm := congr_arg ((m : ℤ) * ·) s1b; rw [hsub]; ring_nf at s1a s2a s1b s2b s1bm ⊢; linarith")
W("")

W("lemma L_orb_5 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨5, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 6) (by decide)")
W("  rw [L_congr hn (g := fun m =>")
W("      ((-6:ℤ) + 13*(m:ℤ) + (-9)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4) -")
W("      ((0:ℤ) + 4*(m:ℤ) + (-6)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4) +")
W("      ((0:ℤ) + 0*(m:ℤ) + (-2)*((m/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-6)*((m:ℤ)*((m/2:ℕ):ℤ)) + 6*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*((m/2:ℕ):ℤ)) + (-12)*((m:ℤ)*((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 8*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ))))]")
W("  · rw [L_add, L_sub]")
W("    rw [L_poly4 (-6) 13 (-9) 2 0 n hn, L_poly4 0 4 (-6) 2 0 n hn]")
W("    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => ((m/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_h_step2 0 0 (-2) 0 (-6) 6 0 6 (-12) 8 n hn]; ring")
W("  · intro m hm")
W("    have hc : (orbSet ⟨5, by decide⟩ m).card =")
W("        ((Finset.Ioc 1 (m - 1)).sigma (fun s => (Finset.Ioc 0 (s - 1)).sigma (fun a => Finset.Ioc (s + a - m) (min (s - 1) (a + m - s - 1))))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.2.1, p.1 - p.2.1, p.2.2, p.1 - p.2.2)) (fun c => ⟨c.1 + c.2.1, ⟨c.1, c.2.2.1⟩⟩)")
W("      · intro p hp; rcases p with ⟨s, ⟨a, b⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega")
W("      · intro p hp; rcases p with ⟨s, ⟨a, b⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp")
W("        dsimp only; have hs : a + (s - a) = s := by omega")
W("        simp [hs]")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc")
W("        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.cast_sum]")
W("    rw [sum_Ioc_split (by omega : 1 ≤ m / 2) (by omega : m / 2 ≤ m - 1)]")
W("    have hp1 : ∀ s ∈ Finset.Ioc 1 (m / 2),")
W("        (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ)) = ((s : ℤ) - 1) ^ 2 := by")
W("      intro s hs; simp only [Finset.mem_Ioc] at hs")
W("      have ha : ∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (s - 1), ((s : ℤ) - 1) := by")
W("        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      rw [ha]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega")
W("      rw [this]; ring")
W("    have hp2 : ∀ s ∈ Finset.Ioc (m / 2) (m - 1),")
W("        (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ)) =")
W("        ((s : ℤ) - 1) ^ 2 - (2 * (s : ℤ) - (m : ℤ) - 1) * (2 * (s : ℤ) - (m : ℤ)) := by")
W("      intro s hs; simp only [Finset.mem_Ioc] at hs")
W("      have hsep : ∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ) =")
W("          (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ)) -")
W("          (∑ a ∈ Finset.Ioc 0 (s - 1), ((s + a - m : ℕ) : ℤ)) := by")
W("        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      rw [hsep]")
W("      rw [sum_Ioc_split (Nat.zero_le (2 * s - m - 1)) (by omega : 2 * s - m - 1 ≤ s - 1) (f := fun a => ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ))]")
W("      rw [sum_Ioc_split (Nat.zero_le (m - s)) (by omega : m - s ≤ s - 1) (f := fun a => ((s + a - m : ℕ) : ℤ))]")
W("      have h1 : ∑ a ∈ Finset.Ioc 0 (2 * s - m - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ) =")
W("          ∑ a ∈ Finset.Ioc 0 (2 * s - m - 1), ((a : ℤ) + ((m : ℤ) - (s : ℤ) - 1)) := by")
W("        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      have h2 : ∑ a ∈ Finset.Ioc (2 * s - m - 1) (s - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ) =")
W("          ∑ _ ∈ Finset.Ioc (2 * s - m - 1) (s - 1), ((s : ℤ) - 1) := by")
W("        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      have h3 : ∑ a ∈ Finset.Ioc 0 (m - s), ((s + a - m : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (m - s), (0 : ℤ) := by")
W("        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      have h4 : ∑ a ∈ Finset.Ioc (m - s) (s - 1), ((s + a - m : ℕ) : ℤ) =")
W("          ∑ a ∈ Finset.Ioc (m - s) (s - 1), ((a : ℤ) + ((s : ℤ) - (m : ℤ))) := by")
W("        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega")
W("      rw [h1, h2, h3, h4]")
W("      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_zero]")
W("      have s1 := two_mul_sum_Ioc_id 0 (2 * s - m - 1) (Nat.zero_le _)")
W("      have s4 := two_mul_sum_Ioc_id (m - s) (s - 1) (by omega)")
W("      have c1 : ((2 * s - m - 1 : ℕ) : ℤ) = 2 * (s : ℤ) - (m : ℤ) - 1 := by omega")
W("      have c2 : ((m - s : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by omega")
W("      have c3 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega")
W("      have c4 : ((s - 1 - (2 * s - m - 1) : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by omega")
W("      have c5 : ((s - 1 - (m - s) : ℕ) : ℤ) = 2 * (s : ℤ) - (m : ℤ) - 1 := by omega")
W("      rw [c1] at s1; rw [c2, c3] at s4; rw [c1, c4, c5]; ring_nf at s1 s4 ⊢; linarith")
W("    rw [Finset.sum_congr rfl hp1, Finset.sum_congr rfl hp2, Finset.sum_sub_distrib]")
W("    rw [← add_sub_assoc, ← sum_Ioc_split (by omega : 1 ≤ m / 2) (by omega : m / 2 ≤ m - 1) (f := fun s => ((s : ℤ) - 1) ^ 2)]")
W("    have htot1 : ∑ s ∈ Finset.Ioc 1 (m - 1), ((s : ℤ) - 1) ^ 2 = ∑ s ∈ Finset.Ioc 1 (m - 1), ((s : ℤ) ^ 2 - 2 * (s : ℤ) + 1) := by")
W("      apply Finset.sum_congr rfl; intro s _; ring")
W("    have htot2 : ∑ s ∈ Finset.Ioc (m / 2) (m - 1), (2 * (s : ℤ) - (m : ℤ) - 1) * (2 * (s : ℤ) - (m : ℤ)) =")
W("        ∑ s ∈ Finset.Ioc (m / 2) (m - 1), (4 * (s : ℤ) ^ 2 - (4 * (m : ℤ) + 2) * (s : ℤ) + (m : ℤ) * ((m : ℤ) + 1)) := by")
W("      apply Finset.sum_congr rfl; intro s _; ring")
W("    rw [htot1, htot2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]")
W("    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]")
W("    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]")
W("    have a1 := two_mul_sum_Ioc_id 1 (m - 1) (by omega)")
W("    have a2 := six_mul_sum_Ioc_sq 1 (m - 1) (by omega)")
W("    have b1 := two_mul_sum_Ioc_id (m / 2) (m - 1) (by omega)")
W("    have b2 := six_mul_sum_Ioc_sq (m / 2) (m - 1) (by omega)")
W("    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega")
W("    have hm2 : ((m - 1 - 1 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("    have hmh : ((m - 1 - m / 2 : ℕ) : ℤ) = (m : ℤ) - 1 - ((m / 2 : ℕ) : ℤ) := by omega")
W("    rw [hm1] at a1 a2 b1 b2; have b1m := congr_arg ((m : ℤ) * ·) b1; rw [hm2, hmh]; ring_nf at a1 a2 b1 b2 b1m ⊢; linarith")
W("")

# Dim 4: Orbit 0
W("-- Dim 4: Orbit 0 (Full Box)")
W("lemma L_orb_0 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨0, by decide⟩ m).card : ℤ)) n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 12) (by decide)")
W("  rw [L_congr hn (g := fun m => (12 : ℤ) + (-30)*(m:ℤ) + 28*(m:ℤ)^2 + (-12)*(m:ℤ)^3 + 2*(m:ℤ)^4)]")
W("  · exact L_poly4 12 (-30) 28 (-12) 2 n hn")
W("  · intro m hm")
W("    have hc : (orbSet ⟨0, by decide⟩ m).card =")
W("        ((Finset.Ioc 0 (m - 2)).sigma (fun x => (Finset.Ioc 0 (m - 2)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y)) ×ˢ Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by")
W("      apply orbCount_eq_card _ (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, (c.2.1, c.2.2.2)⟩⟩)")
W("      · intro p hp; rcases p with ⟨x, ⟨y, ⟨z1, z2⟩⟩⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc, le_min_iff] at hp")
W("        rw [mem_orbSet]; refine ⟨?_, fun r hr => by cases hr⟩; unfold Valid; dsimp only; omega")
W("      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc]")
W("        simp only [mem_orbSet, Valid, orbOk, orbRows_0] at hc; omega")
W("      · intro p _; rcases p with ⟨x, ⟨y, ⟨z1, z2⟩⟩⟩; rfl")
W("      · intro c _; rcases c with ⟨c0, c1, c2, c3⟩; rfl")
W("    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Finset.card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum, Nat.cast_mul]")
W("    rw [Finset.mul_sum]")
W("    have hinner : ∀ x ∈ Finset.Ioc 0 (m - 2),")
W("        12 * (∑ y ∈ Finset.Ioc 0 (m - 2), (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ))) =")
W("        (4 * (m : ℤ) ^ 3 - 18 * (m : ℤ) ^ 2 + 26 * (m : ℤ) - 12) +")
W("        (12 * (m : ℤ) - 14) * (x : ℤ) +")
W("        (-12 * (m : ℤ) + 6) * (x : ℤ) ^ 2 + 8 * (x : ℤ) ^ 3 := by")
W("      intro x hx; simp only [Finset.mem_Ioc] at hx")
W("      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 2)]")
W("      have ha : ∑ y ∈ Finset.Ioc 0 x, (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("          ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1 - (x : ℤ)) ^ 2) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy")
W("        have : ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega")
W("        rw [this]; ring")
W("      have hb : ∑ y ∈ Finset.Ioc x (m - 2), (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =")
W("          ∑ y ∈ Finset.Ioc x (m - 2), (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (y : ℤ) + (y : ℤ) ^ 2) := by")
W("        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy")
W("        have : ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = (m : ℤ) - 1 - (y : ℤ) := by omega")
W("        rw [this]; ring")
W("      rw [ha, hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]")
W("      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("      have s1 := two_mul_sum_Ioc_id x (m - 2) (by omega)")
W("      have s2 := six_mul_sum_Ioc_sq x (m - 2) (by omega)")
W("      have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("      have hsub : ((m - 2 - x : ℕ) : ℤ) = (m : ℤ) - 2 - (x : ℤ) := by omega")
W("      rw [hm2] at s1 s2; have s1m := congr_arg ((m : ℤ) * ·) s1; rw [hsub]; ring_nf at s1 s2 s1m ⊢; linarith")
W("    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]")
W("    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]")
W("    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]")
W("    have s1 := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)")
W("    have s2 := six_mul_sum_Ioc_sq 0 (m - 2) (Nat.zero_le _)")
W("    have s3 := four_mul_sum_Ioc_cube 0 (m - 2) (Nat.zero_le _)")
W("    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega")
W("    rw [hm2] at s1 s2 s3 ⊢; have s1m := congr_arg ((m : ℤ) * ·) s1; have s2m := congr_arg ((m : ℤ) * ·) s2; ring_nf at s1 s2 s3 s1m s2m ⊢; linarith")
W("")

W("-- Combine all 42 orbits")
W("lemma L_orb_all (r : Fin 42) (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet r m).card : ℤ)) n = 0 := by")
W("  fin_cases r")
for oid in range(42):
    W(f"  · exact L_orb_{oid} n hn")
W("")
W("lemma L_a_eq_zero (n : ℕ) (hn : 46 ≤ n) : L OMA.S_oeis_a380962.a n = 0 := by")
W("  apply L_eq_zero_of_mul (c := 8) (by decide)")
W("  rw [L_congr hn (g := fun m => ∑ r : Fin 42, orbWeight r * ((orbSet r m).card : ℤ))]")
W("  · rw [L_sum]")
W("    apply Finset.sum_eq_zero; intro r _")
W("    rw [L_smul, L_orb_all r n hn, mul_zero]")
W("  · intro m hm; exact eight_mul_a_eq_orbit_sum (by omega)")
W("")
W("end A380962Proof")
W("")
W("theorem OMA.solution : type_of% @OMA.S_oeis_a380962.main := by")
W("  intro n hn")
W("  have h := A380962Proof.L_a_eq_zero n hn")
W("  unfold A380962Proof.L at h")
W("  linarith")

out_path = Path("/home/spinoza/github/research/ledgers/lefttosolve/open-math-agents/proofs/oeis-a380962.lean")
out_path.parent.mkdir(parents=True, exist_ok=True)
text = "\n".join(lines) + "\n"
assert '"' not in text, "Double quote found in generated Lean!"
out_path.write_text(text, encoding="utf-8")
print(f"Wrote {out_path} ({len(lines)} lines, {len(text)} bytes)")
