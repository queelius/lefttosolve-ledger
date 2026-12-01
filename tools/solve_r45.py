#!/usr/bin/env python3
import os, sys, subprocess, time, json
from concurrent.futures import ThreadPoolExecutor

CADICAL = "/scratch/atowell/pnp/tools/cadical2/build/cadical"

g16Mask = 0xcb94e332f53ae143a3b6933356490b
g7Mask = 924864
autsL_g0 = [
    [0,1,2,3,4,5,6],
    [1,0,2,3,4,5,6],
]
autsG_g0 = [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
    [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
    [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
    [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
    [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
    [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
    [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8],
]
specs_g0 = [(0,1,14),(0,2,14),(0,3,14),(0,4,14),(0,5,14),(0,6,14),(0,7,14),
            (1,0,14),(1,1,14),(1,2,14),(1,3,14),(1,4,14),(1,5,14),(1,6,14),(1,7,14)]

def edgeBit(mask, i, j):
    return ((mask >> (j * (j - 1) // 2 + i)) & 1) == 1

def cliquesAux(mask, c, k, rem, start, acc):
    if k == 0:
        return [list(reversed(acc))]
    if rem == 0:
        return []
    res = []
    if all(edgeBit(mask, prev, start) == c for prev in acc):
        res.extend(cliquesAux(mask, c, k - 1, rem - 1, start + 1, [start] + acc))
    res.extend(cliquesAux(mask, c, k, rem - 1, start + 1, acc))
    return res

def crossBits(S, T):
    b = 0
    for i in S:
        for j in T:
            b |= 1 << (i * 16 + j)
    return b

def ramseyClauses(n, mask):
    out = []
    for c, sizes in [(True, [(1,3),(2,2),(3,1)]), (False, [(1,4),(2,3),(3,2),(4,1)])]:
        for sl, tl in sizes:
            ss = cliquesAux(mask, c, sl, n, 0, [])
            ts = cliquesAux(g16Mask, c, tl, 16, 0, [])
            for S in ss:
                for T in ts:
                    bits = crossBits(S, T)
                    out.append((0, bits) if c else (bits, 0))
    return out

def colOrderNat(n):
    order = [8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]
    return [(i, j) for i in range(n) for j in order]

def diffPairsAux(al, ag, L, d):
    res = []
    for i, j in L:
        if d == 0: break
        u = i * 16 + j
        v = al[i] * 16 + ag[j]
        if u != v:
            res.append((u, v))
            d -= 1
    return res

def symChainClauses(prev, pairs, nv):
    if not pairs:
        return [], nv
    u, v = pairs[0]
    pneg = 0 if prev is None else (1 << prev)
    cIneq = (1 << u, pneg | (1 << v))
    if len(pairs) == 1:
        return [cIneq], nv
    e = nv
    cEq1 = (1 << e, pneg | (1 << u) | (1 << v))
    cEq2 = ((1 << u) | (1 << v) | (1 << e), pneg)
    more, nv2 = symChainClauses(e, pairs[1:], nv + 1)
    return [cIneq, cEq1, cEq2] + more, nv2

def symClausesAux(n, autsL, autsG, specs, nv):
    out = []
    col = colOrderNat(n)
    for ai, gi, d in specs:
        pairs = diffPairsAux(autsL[ai], autsG[gi], col, d)
        cls, nv = symChainClauses(None, pairs, nv)
        out.extend(cls)
    return out, nv

r_clauses = ramseyClauses(7, g7Mask)
s_clauses, total_vars = symClausesAux(7, autsL_g0, autsG_g0, specs_g0, 7 * 16)
baseF = r_clauses + s_clauses
print(f"ramsey={len(r_clauses)}, sym={len(s_clauses)}, baseF={len(baseF)}, total_vars={total_vars}", flush=True)

def clause_to_dimacs(p, n):
    lits = []
    x = p
    while x:
        lb = x & -x
        v = lb.bit_length() - 1
        lits.append(v + 1)
        x ^= lb
    x = n
    while x:
        lb = x & -x
        v = lb.bit_length() - 1
        lits.append(-(v + 1))
        x ^= lb
    return lits

def res_step(c1, c2):
    p1, n1 = c1
    p2, n2 = c2
    d1 = p1 & n2
    d2 = n1 & p2
    if d2 == 0:
        if d1 != 0 and (d1 & (d1 - 1)) == 0:
            return ((p1 | p2) ^ d1, (n1 | n2) ^ d1)
        return None
    if d1 == 0:
        if (d2 & (d2 - 1)) == 0:
            return ((p1 | p2) ^ d2, (n1 | n2) ^ d2)
        return None
    return None

def lrat_to_res_steps(orig_clauses, lrat_path):
    # Parse LRAT
    clauses = {i + 1: orig_clauses[i] for i in range(len(orig_clauses))}
    raw_steps = [] # (cid, hints)
    empty_id = None
    with open(lrat_path) as f:
        for line in f:
            toks = line.split()
            if not toks: continue
            if len(toks) >= 2 and toks[1] == 'd':
                continue
            cid = int(toks[0])
            # find first 0
            z = toks.index('0', 1)
            lits = [int(x) for x in toks[1:z]]
            hints = [int(x) for x in toks[z+1:-1]]
            raw_steps.append((cid, lits, hints))
            if not lits:
                empty_id = cid
                break
    if empty_id is None:
        return None

    # Forward simulate resolution chain for each step to get actual derived clause & exact minimal hints!
    derived = {} # cid -> (p, n, used_hints_list)
    all_cl = dict(clauses)
    for cid, lits, hints in raw_steps:
        # Backward resolution along hints
        hs = [h for h in hints if h > 0]
        if not hs:
            return None
        acc = all_cl[hs[-1]]
        used = [hs[-1]]
        for h in reversed(hs[:-1]):
            c2 = all_cl[h]
            nxt = res_step(acc, c2)
            if nxt is not None:
                acc = nxt
                used.append(h)
        all_cl[cid] = acc
        derived[cid] = (acc, used)
        if acc == (0, 0):
            empty_id = cid
            break

    # Backward reachability from empty_id!
    needed = set()
    stack = [empty_id]
    while stack:
        x = stack.pop()
        if x in needed: continue
        needed.add(x)
        if x in derived:
            for h in derived[x][1]:
                if h not in needed:
                    stack.append(h)

    used_orig = sorted(i for i in needed if i <= len(orig_clauses))
    kept_steps = [(cid, derived[cid][1]) for cid, _, _ in raw_steps if cid in needed and cid in derived]

    # Compute last-use time of each cid so we can recycle BTree slots!
    last_use = {}
    for step_idx, (cid, used) in enumerate(kept_steps):
        for h in used:
            last_use[h] = step_idx

    # Slot allocation with recycling!
    cid_to_slot = {}
    free_slots = []
    next_slot = 0
    for i in used_orig:
        cid_to_slot[i] = next_slot
        next_slot += 1

    # Free any orig slots never used (shouldn't happen)
    # Process steps
    enc_steps = [] # (dst_slot, [slot0, slot1, ...])
    max_chain = 0
    for step_idx, (cid, used) in enumerate(kept_steps):
        slots = [cid_to_slot[h] for h in used]
        if len(slots) > max_chain: max_chain = len(slots)
        # reclaim slots whose last_use == step_idx
        for h in used:
            if last_use.get(h, -1) == step_idx and h in cid_to_slot:
                free_slots.append(cid_to_slot.pop(h))
        if free_slots:
            dst = free_slots.pop()
        else:
            dst = next_slot
            next_slot += 1
        cid_to_slot[cid] = dst
        enc_steps.append((dst, slots))

    # Calculate tokBits and hex bytes
    max_tok = next_slot # since tokens are sl + 1, 0 is terminator!
    tok_bits = max_tok.bit_length()
    total_toks = sum(2 + len(slots) for _, slots in enc_steps) # dst+1, h0+1, ..., 0
    est_hex_bytes = (total_toks * tok_bits) // 4
    return {
        "used_orig": len(used_orig),
        "orig_indices": used_orig,
        "steps": len(enc_steps),
        "max_slot": next_slot,
        "tok_bits": tok_bits,
        "max_chain": max_chain,
        "total_toks": total_toks,
        "est_hex_bytes": est_hex_bytes,
        "enc_steps": enc_steps,
    }

def run_one(cube_name, cube_cl, cfg_name, extra_args):
    orig = baseF + [cube_cl]
    cnf_path = f"/tmp/r45_{cube_name}_{cfg_name}.cnf"
    lrat_path = f"/tmp/r45_{cube_name}_{cfg_name}.lrat"
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {total_vars} {len(orig)}\n")
        for p, n in orig:
            lits = clause_to_dimacs(p, n)
            f.write(" ".join(map(str, lits)) + " 0\n")
    t0 = time.time()
    p = subprocess.run(
        [CADICAL, "--unsat", "--lrat=true", "--binary=false"] + extra_args + [cnf_path, lrat_path],
        capture_output=True, text=True, timeout=180
    )
    dt = time.time() - t0
    if p.returncode != 20:
        print(f"[{cube_name}/{cfg_name}] rc={p.returncode} dt={dt:.2f}s", flush=True)
        return None
    info = lrat_to_res_steps(orig, lrat_path)
    os.remove(cnf_path)
    os.remove(lrat_path)
    if not info:
        print(f"[{cube_name}/{cfg_name}] FAILED parse", flush=True)
        return None
    print(f"[{cube_name}/{cfg_name}] UNSAT dt={dt:.2f}s | orig={info['used_orig']} steps={info['steps']} maxSlot={info['max_slot']} tokBits={info['tok_bits']} maxChain={info['max_chain']} estHex={info['est_hex_bytes']}B", flush=True)
    return (info['est_hex_bytes'], cfg_name, info)

configs = [
    ("def", []),
    ("s1", ["--seed=1"]),
    ("s2", ["--seed=2"]),
    ("s3", ["--seed=3"]),
    ("s4", ["--seed=4"]),
    ("s5", ["--seed=5"]),
    ("noelim", ["--elim=false"]),
    ("noelim_s1", ["--elim=false", "--seed=1"]),
    ("phase0", ["--phase=false"]),
    ("red50", ["--reduceint=50"]),
    ("red20", ["--reduceint=20", "--seed=7"]),
    ("plain", ["--plain"]),
]

for cname, ccl in [("cube1", (1 << 10, 0)), ("cube2", (0, 1 << 10))]:
    print(f"\n=== Solving {cname} ===", flush=True)
    best = None
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(run_one, cname, ccl, cfg, args) for cfg, args in configs]
        for fu in futs:
            r = fu.result()
            if r is not None and (best is None or r[0] < best[0]):
                best = r
    if best:
        sz, cfg, info = best
        print(f"BEST {cname}: cfg={cfg} estHex={sz}B steps={info['steps']} maxSlot={info['max_slot']} tokBits={info['tok_bits']}", flush=True)
        with open(f"best_{cname}.json", "w") as f:
            json.dump({"cfg": cfg, "info": info}, f)
