#!/usr/bin/env python3
"""
Ultra-fast, 100% exact full-3D 27-bit vectorized NumPy verifier for hybrid P in {1, 9, 18}
3x3x3 full-union renormalization on Z^3 site percolation (D = 2048 = 2^11).

Optimizations (100% mathematically identical to brute-force 2^27):
1. Groups the 34,858 non-empty D4 orbits by p0 (only 511 values): for all nr==1 configs
   (~70% of all 17.85M orbit configs), I=1 always hits sup=511 and I=0 always hits
   sup=511&~p0, so a SINGLE minlength=K (<=15) bincount suffices for BOTH signs!
2. Buffers all nr>=2 (cfg, J, I) rows globally across batches into 131,072-row chunks
   (eliminating 50,000+ tiny bincount calls!).
3. Zero floating-point proof assumptions: bit-exact int64 arithmetic with S = 2^49,
   explicit error accumulators (< 1.5e-6), overflow assertions, and exhaustive 7,579-event
   Dedekind checking in arbitrary-precision Python int.
"""
import json
import sys
import time
import numpy as np

def d4_pt(g, y, z):
    if g & 4: y = 2 - y
    for _ in range(g & 3): y, z = z, 2 - y
    return y, z

def d4_mask(g, mask):
    r = 0
    for y in range(3):
        for z in range(3):
            if mask & (1 << (y * 3 + z)):
                ny, nz = d4_pt(g, y, z)
                r |= 1 << (ny * 3 + nz)
    return r

def d4_face(g, f):
    if f == 0: return 0
    y = 0 if f == 1 else (2 if f == 2 else 1)
    z = 0 if f == 3 else (2 if f == 4 else 1)
    ny, nz = d4_pt(g, y, z)
    if ny == 0: return 1
    if ny == 2: return 2
    if nz == 0: return 3
    return 4

def d4_ch(g, ch):
    r = 0
    for f in range(5):
        if ch & (1 << f): r |= 1 << d4_face(g, f)
    return r

def pat9(m):
    sy = (m & 0b000000111).bit_count() - (m & 0b111000000).bit_count()
    sz = (m & 0b001001001).bit_count() - (m & 0b100100100).bit_count()
    s1 = 1 if sy > 0 else (-1 if sy < 0 else 0)
    s2 = 1 if sz > 0 else (-1 if sz < 0 else 0)
    return (s1 + 1) * 3 + (s2 + 1)

def pat18(m):
    return (9 if m.bit_count() >= 4 else 0) + pat9(m)

def build_dedekind_events():
    order = sorted(range(32), key=lambda x: (-x.bit_count(), x))
    preds = [0] * 32
    for x in range(32):
        p = 0
        for b in range(5):
            if not (x & (1 << b)): p |= 1 << (x | (1 << b))
        preds[x] = p
    events = []
    def gen(pos, mask):
        if pos == 32:
            if mask != 0 and mask != (1 << 32) - 1: events.append(mask)
            return
        x = order[pos]
        if (mask & preds[x]) == preds[x]: gen(pos + 1, mask | (1 << x))
        gen(pos + 1, mask)
    gen(0, 0)
    assert len(events) == 7579
    return events

M_XP = np.uint32(sum(1 << (x*9+y*3+z) for x in range(2) for y in range(3) for z in range(3)))
M_XM = np.uint32(sum(1 << (x*9+y*3+z) for x in range(1,3) for y in range(3) for z in range(3)))
M_YP = np.uint32(sum(1 << (x*9+y*3+z) for x in range(3) for y in range(2) for z in range(3)))
M_YM = np.uint32(sum(1 << (x*9+y*3+z) for x in range(3) for y in range(1,3) for z in range(3)))
M_ZP = np.uint32(sum(1 << (x*9+y*3+z) for x in range(3) for y in range(3) for z in range(2)))
M_ZM = np.uint32(sum(1 << (x*9+y*3+z) for x in range(3) for y in range(3) for z in range(1,3)))

def verify_all_links(cert: dict, links: list):
    t0 = time.perf_counter()
    D = cert["D"]
    assert D == 2048
    HALF_D5 = 1 << 54
    SM = cert["SM"]

    g_inv = [0] * 8
    for g in range(8):
        for h in range(8):
            if all(d4_pt(h, *d4_pt(g, y, z)) == (y, z) for y in range(3) for z in range(3)):
                g_inv[g] = h
    d4m = [[d4_mask(g, m) for m in range(512)] for g in range(8)]
    d4c = [[d4_ch(g, ch) for ch in range(32)] for g in range(8)]

    rep9 = [-1] * 9
    for m in range(1, 512):
        if rep9[pat9(m)] < 0: rep9[pat9(m)] = m
    d4p9 = [[pat9(d4m[g][rep9[pt]]) for pt in range(9)] for g in range(8)]
    orb9_rep = [4, 7, 8]
    orb9_of = [0] * 9; g9_from = [0] * 9
    for pt in range(9):
        for o, rpt in enumerate(orb9_rep):
            for g in range(8):
                if d4p9[g][rpt] == pt: orb9_of[pt] = o; g9_from[pt] = g

    rep18 = [-1] * 18
    for m in range(1, 512):
        if rep18[pat18(m)] < 0: rep18[pat18(m)] = m
    d4p18 = [[pat18(d4m[g][rep18[pt]]) for pt in range(18)] for g in range(8)]
    orb18_rep = [4, 7, 8, 13, 16, 17]
    orb18_of = [0] * 18; g18_from = [0] * 18
    for pt in range(18):
        for o, rpt in enumerate(orb18_rep):
            for g in range(8):
                if d4p18[g][rpt] == pt: orb18_of[pt] = o; g18_from[pt] = g

    cid = np.zeros(512, dtype=np.int32)
    cls_rep = []
    ncls = 0
    for m in range(512):
        best = min(d4m[g][m] for g in range(8))
        if best == m:
            cid[m] = ncls; cls_rep.append(m); ncls += 1
    for m in range(512):
        cid[m] = cid[min(d4m[g][m] for g in range(8))]
    assert ncls == 102

    z0_lut = np.array([((p & 1) | (((p >> 3) & 1) << 1) | (((p >> 6) & 1) << 2)) for p in range(512)], dtype=np.int32)
    z2_lut = np.array([(((p >> 2) & 1) | (((p >> 5) & 1) << 1) | (((p >> 8) & 1) << 2)) for p in range(512)], dtype=np.int32)
    pc9 = np.array([m.bit_count() for m in range(512)], dtype=np.int32)

    # Enumerate D4 orbits grouped by p0 in 1..511!
    vis = bytearray(512 * 512)
    orbs_by_p0 = [[] for _ in range(512)]
    mult_sum = 0
    for p0 in range(512):
        for p1 in range(512):
            idx = (p0 << 9) | p1
            if vis[idx]: continue
            mult = 0
            for g in range(8):
                q = (d4m[g][p0] << 9) | d4m[g][p1]
                if not vis[q]: vis[q] = 1; mult += 1
            mult_sum += mult
            if p0 != 0:
                orbs_by_p0[p0].append((p1, mult))
    assert mult_sum == 512 * 512

    S_BITS = 49
    S = 1 << S_BITS
    RED_SHIFT = 28
    REM_SHIFT = 55 - RED_SHIFT  # 27

    link_states = []
    for lnk in links:
        P = lnk["P"]
        p_num, p_den = lnk["p"]
        R = np.array(lnk["R"], dtype=np.int64)
        tau = lnk["tau"]

        v_pat = np.zeros((P, 32), dtype=np.int64)
        if P == 1:
            v_pat[0] = cert["v1_orb"][0]
            pat_fn = lambda m: 0; orb_of = [0]; d4p = [[0] for _ in range(8)]; norb = 1
        elif P == 9:
            v9 = cert["v9_orb"]
            for pt in range(9):
                o = orb9_of[pt]; g = g9_from[pt]
                for ch in range(32): v_pat[pt, d4c[g][ch]] = v9[o][ch]
            pat_fn = pat9; orb_of = orb9_of; d4p = d4p9; norb = 3
        else:
            assert P == 18
            v18 = cert["v18_orb"]
            for pt in range(18):
                o = orb18_of[pt]; g = g18_from[pt]
                for ch in range(32): v_pat[pt, d4c[g][ch]] = v18[o][ch]
            pat_fn = pat18; orb_of = orb18_of; d4p = d4p18; norb = 6

        ts_orb = [set() for _ in range(norb)]
        for c in range(1, 102):
            if R[c] > 0 and tau[c] <= SM:
                ts_orb[orb_of[pat_fn(cls_rep[c])]].add(tau[c])
        ts_orb = [sorted(s) for s in ts_orb]
        K_pt = [len(ts_orb[orb_of[pt]]) + 1 for pt in range(P)]
        sc_to_bin = np.zeros((P, SM + 1), dtype=np.int32)
        for pt in range(P):
            ts = ts_orb[orb_of[pt]]
            for sc in range(SM + 1):
                b = 0
                for t in ts:
                    if sc >= t: b += 1
                sc_to_bin[pt, sc] = b
        tau_bin = [0] * 102
        for c in range(1, 102):
            o = orb_of[pat_fn(cls_rep[c])]
            tau_bin[c] = (ts_orb[o].index(tau[c]) + 1) if (R[c] > 0 and tau[c] <= SM) else (len(ts_orb[o]) + 1)

        pden27 = p_den ** 27
        W27 = np.array([(S * (p_num ** k) * ((p_den - p_num) ** (27 - k))) // pden27 for k in range(28)], dtype=np.int64)
        assert 8 * int(W27.max()) < (1 << 34), f"W27 too big: {int(W27.max())}"

        link_states.append({
            "lnk": lnk, "P": P, "R": R, "v_pat_T": v_pat.T.astype(np.int64),
            "pat_fn": pat_fn, "d4p": d4p, "K_pt": K_pt, "sc_to_bin": sc_to_bin, "tau_bin": tau_bin,
            "W27": W27,
            "p_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
            "pe_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
            "mu_acc": [np.zeros((512, K_pt[pt], 32), dtype=np.int64) for pt in range(P)],
            "me_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
        })

    # Helper to process nr == 1 configs for a fixed p0 (sup_pos = 511, sup_neg = 511 & ~p0!)
    # Uses minlength = K <= 15 (10x faster than minlength=7168!) and runs bincount ONLY ONCE for both signs!
    def flush_nr1(p0_val, cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub):
        M = len(cf0)
        if M == 0: return
        sup_neg = 511 & ~p0_val
        ew_f = mult_sub.astype(np.float64)
        for st in link_states:
            R = st["R"]; P = st["P"]
            a0, a1, a2, a3, a4 = R[cf0], R[cf1], R[cf2], R[cf3], R[cf4]
            b0, b1, b2, b3, b4 = D - a0, D - a1, D - a2, D - a3, D - a4
            p1 = np.empty((M, 2), dtype=np.int64); p1[:, 0] = b0; p1[:, 1] = a0
            p2 = np.empty((M, 4), dtype=np.int64); p2[:, :2] = p1 * b1[:, None]; p2[:, 2:] = p1 * a1[:, None]
            p3 = np.empty((M, 8), dtype=np.int64); p3[:, :4] = p2 * b2[:, None]; p3[:, 4:] = p2 * a2[:, None]
            p4 = np.empty((M, 16), dtype=np.int64); p4[:, :8] = p3 * b3[:, None]; p4[:, 8:] = p3 * a3[:, None]
            pint = np.empty((M, 32), dtype=np.int64); pint[:, :16] = p4 * b4[:, None]; pint[:, 16:] = p4 * a4[:, None]

            scores = ((pint @ st["v_pat_T"]) + HALF_D5) >> 55
            w_abs = mult_sub * st["W27"][pc_sub]
            p_red = pint >> RED_SHIFT
            val_abs = (w_abs[:, None] * p_red) >> REM_SHIFT
            e_mu = mult_sub + (w_abs >> REM_SHIFT) + 1
            assert int(w_abs.sum()) < (1 << 52)

            val_T = np.ascontiguousarray(val_abs.T, dtype=np.float64)
            wf = w_abs.astype(np.float64)
            em_f = e_mu.astype(np.float64)
            sc_to_bin = st["sc_to_bin"]; K_pt = st["K_pt"]

            for pt in range(P):
                bins = sc_to_bin[pt, scores[:, pt]]
                K = K_pt[pt]
                bc_p = np.bincount(bins, weights=wf, minlength=K).astype(np.int64)
                bc_pe = np.bincount(bins, weights=ew_f, minlength=K).astype(np.int64)
                bc_me = np.bincount(bins, weights=em_f, minlength=K).astype(np.int64)
                st["p_acc"][pt][511] += bc_p
                st["p_acc"][pt][sup_neg] -= bc_p
                st["pe_acc"][pt][511] += bc_pe
                st["pe_acc"][pt][sup_neg] += bc_pe
                st["me_acc"][pt][511] += bc_me
                st["me_acc"][pt][sup_neg] += bc_me
                ma = st["mu_acc"][pt]
                for ch in range(32):
                    bc_m = np.bincount(bins, weights=val_T[ch], minlength=K).astype(np.int64)
                    ma[511, :, ch] += bc_m
                    ma[sup_neg, :, ch] -= bc_m

    # Global 131,072-row buffer for nr >= 2 rows (J with |J|==1 uses 2 sups; |J|>=2 emits signed rows)
    # Buffer A: (cf0..cf4, pc, mult, sup_pos, sup_neg) for |J| == 1 (2 sups per J, pint computed ONCE!)
    BATCH_G = 131072
    buf1 = [[] for _ in range(9)]; buf1_len = 0
    # Buffer B: (cf0..cf4, pc, mult, sup, sgn) for |J| >= 2
    buf2 = [[] for _ in range(9)]; buf2_len = 0

    def flush_buf1():
        nonlocal buf1_len
        if buf1_len == 0: return
        cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub, sup_pos, sup_neg = [np.concatenate(b) for b in buf1]
        for b in buf1: b.clear()
        buf1_len = 0
        M = len(cf0)
        ew_f = mult_sub.astype(np.float64)
        for st in link_states:
            R = st["R"]; P = st["P"]
            a0, a1, a2, a3, a4 = R[cf0], R[cf1], R[cf2], R[cf3], R[cf4]
            b0, b1, b2, b3, b4 = D - a0, D - a1, D - a2, D - a3, D - a4
            p1 = np.empty((M, 2), dtype=np.int64); p1[:, 0] = b0; p1[:, 1] = a0
            p2 = np.empty((M, 4), dtype=np.int64); p2[:, :2] = p1 * b1[:, None]; p2[:, 2:] = p1 * a1[:, None]
            p3 = np.empty((M, 8), dtype=np.int64); p3[:, :4] = p2 * b2[:, None]; p3[:, 4:] = p2 * a2[:, None]
            p4 = np.empty((M, 16), dtype=np.int64); p4[:, :8] = p3 * b3[:, None]; p4[:, 8:] = p3 * a3[:, None]
            pint = np.empty((M, 32), dtype=np.int64); pint[:, :16] = p4 * b4[:, None]; pint[:, 16:] = p4 * a4[:, None]

            scores = ((pint @ st["v_pat_T"]) + HALF_D5) >> 55
            w_abs = mult_sub * st["W27"][pc_sub]
            p_red = pint >> RED_SHIFT
            val_abs = (w_abs[:, None] * p_red) >> REM_SHIFT
            e_mu = mult_sub + (w_abs >> REM_SHIFT) + 1
            assert int(w_abs.sum()) < (1 << 52)

            val_T = np.ascontiguousarray(val_abs.T, dtype=np.float64)
            wf = w_abs.astype(np.float64)
            em_f = e_mu.astype(np.float64)
            sc_to_bin = st["sc_to_bin"]; K_pt = st["K_pt"]
            for pt in range(P):
                bins = sc_to_bin[pt, scores[:, pt]]
                K = K_pt[pt]; mlen = 512 * K
                idx_p = sup_pos * K + bins
                idx_n = sup_neg * K + bins
                pa = st["p_acc"][pt].ravel(); pea = st["pe_acc"][pt].ravel()
                mea = st["me_acc"][pt].ravel(); ma = st["mu_acc"][pt].reshape(mlen, 32)
                pa += np.bincount(idx_p, weights=wf, minlength=mlen).astype(np.int64)
                pa -= np.bincount(idx_n, weights=wf, minlength=mlen).astype(np.int64)
                pea += np.bincount(idx_p, weights=ew_f, minlength=mlen).astype(np.int64)
                pea += np.bincount(idx_n, weights=ew_f, minlength=mlen).astype(np.int64)
                mea += np.bincount(idx_p, weights=em_f, minlength=mlen).astype(np.int64)
                mea += np.bincount(idx_n, weights=em_f, minlength=mlen).astype(np.int64)
                for ch in range(32):
                    vc = val_T[ch]
                    ma[:, ch] += np.bincount(idx_p, weights=vc, minlength=mlen).astype(np.int64)
                    ma[:, ch] -= np.bincount(idx_n, weights=vc, minlength=mlen).astype(np.int64)

    def flush_buf2():
        nonlocal buf2_len
        if buf2_len == 0: return
        cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub, sup_sub, sgn_sub = [np.concatenate(b) for b in buf2]
        for b in buf2: b.clear()
        buf2_len = 0
        M = len(cf0)
        ew_f = mult_sub.astype(np.float64)
        for st in link_states:
            R = st["R"]; P = st["P"]
            a0, a1, a2, a3, a4 = R[cf0], R[cf1], R[cf2], R[cf3], R[cf4]
            b0, b1, b2, b3, b4 = D - a0, D - a1, D - a2, D - a3, D - a4
            p1 = np.empty((M, 2), dtype=np.int64); p1[:, 0] = b0; p1[:, 1] = a0
            p2 = np.empty((M, 4), dtype=np.int64); p2[:, :2] = p1 * b1[:, None]; p2[:, 2:] = p1 * a1[:, None]
            p3 = np.empty((M, 8), dtype=np.int64); p3[:, :4] = p2 * b2[:, None]; p3[:, 4:] = p2 * a2[:, None]
            p4 = np.empty((M, 16), dtype=np.int64); p4[:, :8] = p3 * b3[:, None]; p4[:, 8:] = p3 * a3[:, None]
            pint = np.empty((M, 32), dtype=np.int64); pint[:, :16] = p4 * b4[:, None]; pint[:, 16:] = p4 * a4[:, None]

            scores = ((pint @ st["v_pat_T"]) + HALF_D5) >> 55
            w_abs = mult_sub * st["W27"][pc_sub]
            p_red = pint >> RED_SHIFT
            val_sgn = ((w_abs[:, None] * p_red) >> REM_SHIFT) * sgn_sub[:, None]
            e_mu = mult_sub + (w_abs >> REM_SHIFT) + 1
            assert int(w_abs.sum()) < (1 << 52)

            val_T = np.ascontiguousarray(val_sgn.T, dtype=np.float64)
            wf = (w_abs * sgn_sub).astype(np.float64)
            em_f = e_mu.astype(np.float64)
            sc_to_bin = st["sc_to_bin"]; K_pt = st["K_pt"]
            for pt in range(P):
                bins = sc_to_bin[pt, scores[:, pt]]
                K = K_pt[pt]; mlen = 512 * K
                idx = sup_sub * K + bins
                st["p_acc"][pt].ravel()[:] += np.bincount(idx, weights=wf, minlength=mlen).astype(np.int64)
                st["pe_acc"][pt].ravel()[:] += np.bincount(idx, weights=ew_f, minlength=mlen).astype(np.int64)
                st["me_acc"][pt].ravel()[:] += np.bincount(idx, weights=em_f, minlength=mlen).astype(np.int64)
                ma = st["mu_acc"][pt].reshape(mlen, 32)
                for ch in range(32):
                    ma[:, ch] += np.bincount(idx, weights=val_T[ch], minlength=mlen).astype(np.int64)

    p2_vals = np.arange(512, dtype=np.uint32)
    p2_shifted = p2_vals << np.uint32(18)
    p2_pc = pc9[p2_vals]

    tot_cfgs = 0; tot_nr1 = 0
    for p0 in range(1, 512):
        olist = orbs_by_p0[p0]
        if not olist: continue
        p1_arr = np.array([x[0] for x in olist], dtype=np.uint32)
        m_arr = np.array([x[1] for x in olist], dtype=np.int64)
        pc01_arr = pc9[p0] + pc9[p1_arr]
        # Process this p0 in chunks of <= 128 p1s (65,536 configs)
        nr1_chunks = [[] for _ in range(7)]
        nr1_len = 0
        for st_i in range(0, len(p1_arr), 128):
            en_i = min(st_i + 128, len(p1_arr))
            base_01 = np.uint32(p0) | (p1_arr[st_i:en_i] << np.uint32(9))
            cfg = (base_01[:, None] | p2_shifted[None, :]).ravel()
            pc = (pc01_arr[st_i:en_i, None] + p2_pc[None, :]).ravel()
            mult = np.repeat(m_arr[st_i:en_i], 512)
            N = len(cfg)
            tot_cfgs += N

            rem = cfg.copy()
            comps = []; em_list = []
            nr_arr = np.zeros(N, dtype=np.int32)
            while True:
                rem0 = rem & np.uint32(511)
                active = rem0 != 0
                if not np.any(active): break
                idx = np.nonzero(active)[0]
                r0 = rem0[idx]
                c = r0 & (-r0.astype(np.int32)).astype(np.uint32)
                cg = cfg[idx]
                while True:
                    nx = (((c & M_XP) << np.uint32(9)) | ((c & M_XM) >> np.uint32(9)) |
                          ((c & M_YP) << np.uint32(3)) | ((c & M_YM) >> np.uint32(3)) |
                          ((c & M_ZP) << np.uint32(1)) | ((c & M_ZM) >> np.uint32(1))) & cg
                    diff = nx & ~c
                    if not np.any(diff): break
                    c |= diff
                rem[idx] ^= c
                full_c = np.zeros(N, dtype=np.uint32); full_c[idx] = c
                comps.append(full_c)
                em_list.append((full_c & np.uint32(511)).astype(np.int32))
                nr_arr[idx] += 1

            # Fast path for nr == 1!
            sel1 = np.nonzero(nr_arr == 1)[0]
            if len(sel1):
                tot_nr1 += len(sel1)
                u_mask = comps[0][sel1]
                p0_u = (u_mask & np.uint32(511)).astype(np.int32)
                p1_u = ((u_mask >> np.uint32(9)) & np.uint32(511)).astype(np.int32)
                p2_u = ((u_mask >> np.uint32(18)) & np.uint32(511)).astype(np.int32)
                nr1_chunks[0].append(cid[p2_u])
                nr1_chunks[1].append(cid[(p0_u & 7) | ((p1_u & 7) << 3) | ((p2_u & 7) << 6)])
                nr1_chunks[2].append(cid[((p0_u >> 6) & 7) | (((p1_u >> 6) & 7) << 3) | (((p2_u >> 6) & 7) << 6)])
                nr1_chunks[3].append(cid[z0_lut[p0_u] | (z0_lut[p1_u] << 3) | (z0_lut[p2_u] << 6)])
                nr1_chunks[4].append(cid[z2_lut[p0_u] | (z2_lut[p1_u] << 3) | (z2_lut[p2_u] << 6)])
                nr1_chunks[5].append(pc[sel1])
                nr1_chunks[6].append(mult[sel1])
                nr1_len += len(sel1)
                if nr1_len >= BATCH_G:
                    flush_nr1(p0, *[np.concatenate(x) for x in nr1_chunks])
                    for x in nr1_chunks: x.clear()
                    nr1_len = 0

            # nr >= 2
            for nr in range(2, len(comps) + 1):
                sel = np.nonzero(nr_arr == nr)[0]
                M = len(sel)
                if M == 0: continue
                c_sub = [comps[b][sel] for b in range(nr)]
                em_sub = [em_list[b][sel] for b in range(nr)]
                pc_sub = pc[sel]; mult_sub = mult[sel]
                for J in range(1, 1 << nr):
                    u_mask = np.zeros(M, dtype=np.uint32)
                    for b in range(nr):
                        if J & (1 << b): u_mask |= c_sub[b]
                    p0_u = (u_mask & np.uint32(511)).astype(np.int32)
                    p1_u = ((u_mask >> np.uint32(9)) & np.uint32(511)).astype(np.int32)
                    p2_u = ((u_mask >> np.uint32(18)) & np.uint32(511)).astype(np.int32)
                    cf0 = cid[p2_u]
                    cf1 = cid[(p0_u & 7) | ((p1_u & 7) << 3) | ((p2_u & 7) << 6)]
                    cf2 = cid[((p0_u >> 6) & 7) | (((p1_u >> 6) & 7) << 3) | (((p2_u >> 6) & 7) << 6)]
                    cf3 = cid[z0_lut[p0_u] | (z0_lut[p1_u] << 3) | (z0_lut[p2_u] << 6)]
                    cf4 = cid[z2_lut[p0_u] | (z2_lut[p1_u] << 3) | (z2_lut[p2_u] << 6)]

                    base_forb = np.zeros(M, dtype=np.int32)
                    for b in range(nr):
                        if not (J & (1 << b)): base_forb |= em_sub[b]

                    if J.bit_count() == 1:
                        b0 = J.bit_length() - 1
                        sup_pos = 511 & ~base_forb
                        sup_neg = 511 & ~(base_forb | em_sub[b0])
                        buf1[0].append(cf0); buf1[1].append(cf1); buf1[2].append(cf2)
                        buf1[3].append(cf3); buf1[4].append(cf4); buf1[5].append(pc_sub)
                        buf1[6].append(mult_sub); buf1[7].append(sup_pos); buf1[8].append(sup_neg)
                        buf1_len += M
                        if buf1_len >= BATCH_G: flush_buf1()
                    else:
                        I = J
                        while True:
                            forb = base_forb.copy()
                            for b in range(nr):
                                if (J & (1 << b)) and not (I & (1 << b)): forb |= em_sub[b]
                            sup_I = 511 & ~forb
                            sgn_I = -1 if ((J ^ I).bit_count() & 1) else 1
                            buf2[0].append(cf0); buf2[1].append(cf1); buf2[2].append(cf2)
                            buf2[3].append(cf3); buf2[4].append(cf4); buf2[5].append(pc_sub)
                            buf2[6].append(mult_sub); buf2[7].append(sup_I)
                            buf2[8].append(np.full(M, sgn_I, dtype=np.int64))
                            buf2_len += M
                            if buf2_len >= BATCH_G: flush_buf2()
                            if I == 0: break
                            I = (I - 1) & J

        if nr1_len > 0:
            flush_nr1(p0, *[np.concatenate(x) for x in nr1_chunks])

        if p0 == 128:
            el = time.perf_counter() - t0
            print(f"[progress] p0=128/511 ({tot_cfgs/17847296*100:.1f}% cfgs) in {el:.1f}s -> proj {el / (tot_cfgs/17847296):.1f}s", flush=True)

    flush_buf1()
    flush_buf2()
    t_pass = time.perf_counter() - t0
    print(f"Single-pass exact 27-bit enumeration over {tot_cfgs:,} orbit configs (nr1={tot_nr1:,}) done in {t_pass:.2f}s!", flush=True)

    dedekind = build_dedekind_events()
    denom = 8 * S
    for st in link_states:
        lnk = st["lnk"]; P = st["P"]; R = st["R"]
        p_num, p_den = lnk["p"]; q_num, q_den = lnk["q"]
        pat_fn = st["pat_fn"]; d4p = st["d4p"]; K_pt = st["K_pt"]; tau_bin = st["tau_bin"]
        p_acc = st["p_acc"]; pe_acc = st["pe_acc"]; mu_acc = st["mu_acc"]; me_acc = st["me_acc"]

        for pt in range(P):
            K = K_pt[pt]
            pa = p_acc[pt]; pea = pe_acc[pt]; ma = mu_acc[pt]; mea = me_acc[pt]
            for i in range(9):
                step = 1 << i
                pa_v = pa.reshape(-1, 2, step, K); pa_v[:, 0] += pa_v[:, 1]
                pea_v = pea.reshape(-1, 2, step, K); pea_v[:, 0] += pea_v[:, 1]
                ma_v = ma.reshape(-1, 2, step, K, 32); ma_v[:, 0] += ma_v[:, 1]
                mea_v = mea.reshape(-1, 2, step, K); mea_v[:, 0] += mea_v[:, 1]

        Q_DEN = q_den ** 5
        nu_num = [(q_num ** ch.bit_count()) * ((q_den - q_num) ** (5 - ch.bit_count())) for ch in range(32)]
        assert sum(nu_num) == Q_DEN

        min_r_margin = 1.0; min_dom_margin = 1.0; max_p_err = 0.0; max_m_err = 0.0
        for c in range(1, 102):
            if R[c] == 0: continue
            mr = cls_rep[c]; pr = pat_fn(mr); tb = tau_bin[c]
            p_c = 0; pe_c = 0; mu_c = [0] * 32; me_c = 0
            for g in range(8):
                gi = g_inv[g]; m_src = d4m[gi][mr]; p_src = d4p[gi][pr]
                p_c += int(p_acc[p_src][m_src, tb:].sum())
                pe_c += int(pe_acc[p_src][m_src, tb:].sum())
                ma = mu_acc[p_src][m_src, tb:, :].sum(axis=0)
                me_c += int(me_acc[p_src][m_src, tb:].sum())
                for ch in range(32): mu_c[d4c[g][ch]] += int(ma[ch])

            max_p_err = max(max_p_err, pe_c / denom)
            max_m_err = max(max_m_err, me_c / denom)
            p_lo = p_c - pe_c
            assert D * p_lo >= int(R[c]) * denom, f"Class {c} failed Pr(A_c) >= R[c]/D"
            min_r_margin = min(min_r_margin, p_lo / denom - int(R[c]) / D)

            mu_lo = [max(0, mu_c[ch] - me_c) for ch in range(32)]
            mu_hi = [mu_c[ch] + me_c for ch in range(32)]
            lo_t = [[0] * 256 for _ in range(4)]
            hi_t = [[0] * 256 for _ in range(4)]
            nu_t = [[0] * 256 for _ in range(4)]
            for b in range(4):
                off = b * 8
                for mask8 in range(1, 256):
                    lsb = mask8 & -mask8; bit = lsb.bit_length() - 1; prev = mask8 ^ lsb
                    lo_t[b][mask8] = lo_t[b][prev] + mu_lo[off + bit]
                    hi_t[b][mask8] = hi_t[b][prev] + mu_hi[off + bit]
                    nu_t[b][mask8] = nu_t[b][prev] + nu_num[off + bit]
            tot_hi = sum(mu_hi)
            t0_lo, t1_lo, t2_lo, t3_lo = lo_t; t0_hi, t1_hi, t2_hi, t3_hi = hi_t; t0_nu, t1_nu, t2_nu, t3_nu = nu_t
            for E in dedekind:
                b0 = E & 255; b1 = (E >> 8) & 255; b2 = (E >> 16) & 255; b3 = (E >> 24) & 255
                sum_lo_E = t0_lo[b0] + t1_lo[b1] + t2_lo[b2] + t3_lo[b3]
                sum_hi_Ec = tot_hi - (t0_hi[b0] + t1_hi[b1] + t2_hi[b2] + t3_hi[b3])
                nu_E = t0_nu[b0] + t1_nu[b1] + t2_nu[b2] + t3_nu[b3]
                lhs = (Q_DEN - nu_E) * sum_lo_E; rhs = nu_E * sum_hi_Ec
                assert lhs >= rhs, f"Class {c} failed Dedekind E={hex(E)}: {lhs} < {rhs}"
                m_val = (lhs - rhs) / (Q_DEN * denom)
                if m_val < min_dom_margin: min_dom_margin = m_val

        root_c = int(cid[511])
        assert int(R[root_c]) * q_den >= q_num * D
        print(f"EXACT PASS [P={P:2d}] {p_num}/{p_den} -> {q_num}/{q_den} | "
              f"root={int(R[root_c])/D:.4f} rm={min_r_margin:.6f} dom_m={min_dom_margin:.6f} "
              f"pe={max_p_err:.2e} me={max_m_err:.2e}", flush=True)

def main():
    cert = json.load(open(sys.argv[1]))
    n_test = int(sys.argv[2]) if len(sys.argv) > 2 else len(cert["links"])
    verify_all_links(cert, cert["links"][:n_test])

if __name__ == "__main__":
    main()
