#!/usr/bin/env python3
"""
Certified rigorous upper bound p_c^{site}(Z^3) <= 849/2000 = 0.4245
via exact-integer 3x3x3 full-union block renormalization with LP-dual
monotone 32-entry scoring and D4-equivariant center-of-mass pattern splitting.

Paired with the published lower bound p_c^{site}(Z^3) > 1261/5000 = 0.2522
(Georgakopoulos & Panagiotis, Combin. Probab. Comput. 32 (2023), 912-955;
using Barequet & Shalah 2022), this script certifies the rigorous enclosure

    p_c^{site}(Z^3) in [1261/5000, 849/2000] = [0.2522, 0.4245].

Verification architecture (100% mathematically exact integer arithmetic):
  1. Exact 6-link finite bootstrap chain starting from Campanino-Russo (1985)
     theta(1/2) > 0:
       Link 0 (P=1):  23/50    (0.4600) -> 1/2      (0.5000)
       Link 1 (P=1):  11/25    (0.4400) -> 23/50    (0.4600)
       Link 2 (P=1):  433/1000 (0.4330) -> 11/25    (0.4400)
       Link 3 (P=9):  107/250  (0.4280) -> 433/1000 (0.4330)
       Link 4 (P=9):  851/2000 (0.4255) -> 107/250  (0.4280)
       Link 5 (P=9):  849/2000 (0.4245) -> 851/2000 (0.4255)
  2. Partition of all 34,858 non-empty D4 orbits of (p0, p1) into:
     (A) All 30,183 orbits with <= 1 component reaching plane x=1 (86.6%):
         exact 18-bit (x=1, x=2) reachability compression over all 1,164 active
         (seed, float1) pairs, accounting for 3D backtracking into float1 with
         zero approximation and exact binomial-sum invariants.
     (B) The remaining 4,675 orbits with >= 2 components reaching x=1 (13.4%):
         exact vectorized 27-bit 3D flood-fill over all 512 plane-2 masks.
  3. Exact scaled-integer arithmetic (S = 2^48, RED_SHIFT = 33, REM_SHIFT = 22)
     with explicit rigorous per-class truncation/rounding error accumulators
     (pe <= 2.2e-6, me <= 3.3e-6), exact Python-int handling of static terms,
     bit-exact OpenBLAS score screening with exact int64 boundary refinement,
     and runtime assertions that every intermediate integer and batch sum stays
     strictly within exact representable bounds.
  4. Exhaustive exact Python-integer verification of Strassen's stochastic
     domination condition over all 7,579 nontrivial increasing events in {0,1}^5
     (Dedekind number M(5) - 2 = 7581 - 2 = 7579) for every active entry class.

Author: Alexander Richard Towell (queelius, ORCID 0000-0001-6443-9897)
License: Apache-2.0
"""
from fractions import Fraction
import json
import math
import os
import sys
import time

# Prevent OpenBLAS/OMP thread oversubscription inside --cpus 1 containers
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import numpy as np

CERT_JSON = '{"D":2048,"SM":160,"v1_orb":[[0,152,16,154,16,154,32,156,16,154,27,156,27,156,34,159,16,154,27,156,27,156,34,159,32,156,34,159,34,159,36,160]],"v9_orb":[[0,146,14,150,14,150,26,154,14,150,24,154,24,154,30,158,14,150,24,154,24,154,30,158,26,154,30,158,30,158,34,160],[0,150,12,150,88,156,94,156,14,152,18,154,94,158,96,158,14,152,18,154,94,158,96,158,48,154,48,154,98,160,98,160],[0,150,6,150,68,154,74,154,6,150,8,150,68,154,74,154,68,154,68,154,88,158,88,160,74,154,74,154,88,160,88,160]],"links":[{"P":1,"p":[23,50],"q":[1,2],"ok":true,"min_q":0.5000526,"min_rm":2.45e-05,"R":[0,658,737,1030,1100,1267,1154,1255,1208,1372,1409,1474,835,1177,1186,1327,1417,1475,1386,1448,1463,1534,1535,1581,1275,1448,1501,1561,1547,1611,1477,1578,1587,1654,1675,1713,1241,1442,1450,1555,1609,1635,1535,1662,1607,1693,1688,1738,1510,1555,1649,1660,1604,1731,1612,1673,1717,1664,1742,1762,1793,1647,1666,1719,1782,1730,1785,1693,1739,1760,1746,1791,1815,1824,1696,1771,1797,1829,1731,1798,1829,1859,1807,1860,1848,1901,1851,1885,1867,1914,1727,1809,1865,1825,1866,1898,1873,1912,1903,1930,1945,1954],"tau":[161,21,19,19,19,19,19,19,17,18,17,18,13,18,16,18,18,18,17,18,16,18,17,18,13,16,16,17,18,18,13,16,15,16,17,17,13,18,16,18,16,18,13,16,16,17,16,17,16,13,16,16,16,16,16,15,16,15,16,15,16,16,13,16,15,15,16,16,13,16,15,16,13,16,13,13,13,15,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13]},{"P":1,"p":[11,25],"q":[23,50],"ok":true,"min_q":0.4601264,"min_rm":2.09e-05,"R":[0,564,653,902,963,1142,1054,1131,1086,1237,1274,1337,764,1051,1045,1190,1278,1336,1252,1307,1311,1425,1398,1443,1128,1325,1368,1424,1413,1478,1358,1453,1453,1526,1534,1573,1069,1334,1300,1449,1455,1501,1383,1509,1492,1559,1537,1604,1385,1396,1524,1508,1490,1582,1485,1521,1591,1472,1592,1576,1647,1523,1501,1598,1603,1582,1672,1570,1574,1639,1591,1676,1657,1712,1535,1609,1631,1679,1569,1638,1668,1703,1626,1684,1664,1730,1674,1714,1718,1749,1518,1632,1695,1654,1697,1736,1700,1749,1739,1774,1757,1808],"tau":[161,22,19,20,20,19,18,19,17,18,17,18,14,18,17,18,18,18,17,18,17,17,17,18,16,16,16,17,18,18,15,16,16,16,17,17,17,17,17,17,17,18,16,17,16,17,17,17,16,16,16,17,16,17,16,16,16,17,17,17,17,16,16,16,17,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,17,17,17,17,17,17,16,17,18,17,17,17,17,17,17,17,17,17,18,17]},{"P":1,"p":[433,1000],"q":[11,25],"ok":true,"min_q":0.4400646,"min_rm":2.48e-05,"R":[0,547,640,885,946,1123,1038,1113,1053,1199,1238,1298,756,1036,1038,1174,1270,1327,1213,1293,1308,1390,1396,1439,1122,1293,1337,1420,1409,1476,1338,1421,1422,1495,1527,1540,1062,1301,1293,1416,1448,1500,1342,1504,1451,1553,1532,1597,1354,1366,1494,1500,1448,1574,1454,1490,1563,1464,1583,1570,1639,1493,1500,1568,1597,1542,1639,1540,1580,1610,1550,1642,1618,1680,1544,1581,1603,1652,1579,1650,1640,1676,1619,1676,1657,1723,1668,1707,1682,1742,1517,1603,1669,1625,1690,1729,1674,1725,1730,1766,1771,1800],"tau":[161,21,18,19,19,18,17,18,17,18,17,18,12,17,16,17,17,17,17,17,16,17,16,17,15,16,16,16,17,17,14,16,16,16,16,17,16,17,16,17,16,17,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,15,16,16,16,16,16,15,16,16,16,16,16,15,16,16,16,15,15,16,16,16,16,16,16,16,16,16,16,17,17,17,17,16,16,17,17,16,16,17,16]},{"P":9,"p":[107,250],"q":[433,1000],"ok":true,"min_q":0.4330621,"min_rm":2.95e-05,"R":[0,528,622,866,931,1093,1016,1095,1049,1179,1225,1280,727,1027,1016,1169,1255,1311,1235,1289,1293,1373,1383,1417,1068,1267,1323,1386,1395,1464,1247,1401,1405,1467,1502,1542,1014,1266,1245,1390,1412,1470,1303,1455,1427,1513,1497,1553,1302,1326,1440,1434,1405,1524,1418,1456,1520,1396,1526,1527,1580,1450,1430,1539,1552,1502,1595,1514,1526,1584,1515,1600,1580,1625,1465,1552,1557,1614,1499,1582,1608,1639,1551,1612,1587,1667,1600,1657,1612,1688,1445,1544,1616,1580,1630,1672,1596,1668,1666,1706,1694,1739],"tau":[161,34,17,32,18,18,26,31,18,32,18,32,12,25,21,28,17,17,25,26,19,31,17,31,14,31,19,31,18,17,14,31,28,31,18,17,15,32,33,31,31,31,14,32,32,31,32,31,34,14,33,33,35,31,32,33,32,15,34,32,33,33,14,32,32,35,31,31,32,31,14,33,32,33,14,33,33,31,14,33,32,31,15,35,15,36,15,34,15,36,16,37,37,15,35,36,16,35,15,34,16,15]},{"P":9,"p":[851,2000],"q":[107,250],"ok":true,"min_q":0.4281209,"min_rm":2.08e-05,"R":[0,507,603,836,901,1064,981,1055,1000,1145,1190,1244,695,999,993,1133,1222,1274,1197,1248,1243,1325,1336,1369,1024,1222,1270,1344,1351,1420,1224,1354,1368,1424,1437,1492,967,1209,1204,1330,1359,1420,1249,1400,1370,1456,1439,1506,1253,1266,1385,1387,1359,1461,1362,1400,1466,1363,1464,1472,1522,1397,1367,1477,1489,1459,1531,1454,1467,1525,1445,1539,1524,1567,1410,1492,1495,1547,1445,1521,1549,1583,1490,1557,1555,1606,1539,1599,1580,1626,1375,1492,1549,1522,1571,1605,1519,1609,1605,1645,1613,1675],"tau":[161,40,19,33,21,20,31,32,28,32,24,32,13,30,27,31,19,20,30,31,28,32,27,32,15,33,29,32,25,20,14,33,29,32,28,22,16,34,35,33,33,32,15,34,34,33,34,32,38,15,37,35,39,34,35,36,35,15,37,34,35,36,15,36,35,38,34,34,35,34,15,36,34,35,15,38,36,35,15,37,35,34,16,37,15,38,16,36,15,38,17,40,42,16,39,41,17,38,16,37,17,16]},{"P":9,"p":[849,2000],"q":[851,2000],"ok":true,"min_q":0.4255474,"min_rm":2.2e-05,"R":[0,501,600,831,893,1053,976,1049,995,1137,1175,1236,689,990,981,1127,1213,1267,1184,1224,1219,1317,1318,1361,1019,1210,1245,1338,1326,1408,1219,1343,1343,1418,1432,1467,962,1204,1188,1316,1333,1412,1243,1383,1354,1437,1434,1480,1223,1260,1376,1369,1335,1452,1343,1385,1458,1357,1455,1461,1514,1389,1361,1453,1481,1446,1522,1437,1448,1510,1439,1518,1513,1559,1404,1473,1488,1539,1438,1516,1525,1565,1482,1539,1520,1589,1531,1581,1574,1621,1368,1471,1537,1514,1555,1579,1512,1588,1598,1628,1607,1624],"tau":[161,41,19,33,22,22,31,32,27,32,27,32,13,31,27,31,20,21,30,32,30,32,27,32,15,35,30,32,27,22,14,34,30,32,27,27,16,34,36,33,33,32,15,35,35,33,34,33,39,15,37,36,40,34,36,37,35,15,37,34,36,36,15,37,35,39,34,35,36,35,15,37,34,36,15,39,36,35,15,38,36,35,16,38,16,39,16,37,15,38,17,41,42,16,39,42,17,39,16,38,17,17]}]}'


def d4_pt(g: int, y: int, z: int) -> tuple[int, int]:
    if g & 4:
        y = 2 - y
    for _ in range(g & 3):
        y, z = z, 2 - y
    return y, z


def d4_mask(g: int, mask: int) -> int:
    r = 0
    for y in range(3):
        for z in range(3):
            if mask & (1 << (y * 3 + z)):
                ny, nz = d4_pt(g, y, z)
                r |= 1 << (ny * 3 + nz)
    return r


def d4_face(g: int, f: int) -> int:
    if f == 0:
        return 0
    y = 0 if f == 1 else (2 if f == 2 else 1)
    z = 0 if f == 3 else (2 if f == 4 else 1)
    ny, nz = d4_pt(g, y, z)
    if ny == 0:
        return 1
    if ny == 2:
        return 2
    if nz == 0:
        return 3
    return 4


def d4_ch(g: int, ch: int) -> int:
    r = 0
    for f in range(5):
        if ch & (1 << f):
            r |= 1 << d4_face(g, f)
    return r


def pat9(m: int) -> int:
    sy = (m & 0b000000111).bit_count() - (m & 0b111000000).bit_count()
    sz = (m & 0b001001001).bit_count() - (m & 0b100100100).bit_count()
    s1 = 1 if sy > 0 else (-1 if sy < 0 else 0)
    s2 = 1 if sz > 0 else (-1 if sz < 0 else 0)
    return (s1 + 1) * 3 + (s2 + 1)


def build_dedekind_events() -> list[int]:
    """Enumerate all 7,579 nontrivial increasing subsets of {0,1}^5."""
    order = sorted(range(32), key=lambda x: (-x.bit_count(), x))
    preds = [0] * 32
    for x in range(32):
        p = 0
        for b in range(5):
            if not (x & (1 << b)):
                p |= 1 << (x | (1 << b))
        preds[x] = p
    events: list[int] = []

    def gen(pos: int, mask: int) -> None:
        if pos == 32:
            if mask != 0 and mask != (1 << 32) - 1:
                events.append(mask)
            return
        x = order[pos]
        if (mask & preds[x]) == preds[x]:
            gen(pos + 1, mask | (1 << x))
        gen(pos + 1, mask)

    gen(0, 0)
    assert len(events) == 7579
    return events


M_XP = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(2) for y in range(3) for z in range(3)))
M_XM = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(1, 3) for y in range(3) for z in range(3)))
M_YP = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(3) for y in range(2) for z in range(3)))
M_YM = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(3) for y in range(1, 3) for z in range(3)))
M_ZP = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(3) for y in range(3) for z in range(2)))
M_ZM = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(3) for y in range(3) for z in range(1, 3)))

M18_XP = np.uint32(sum(1 << (y * 3 + z) for y in range(3) for z in range(3)))
M18_XM = np.uint32(sum(1 << (9 + y * 3 + z) for y in range(3) for z in range(3)))
M18_YP = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(2) for y in range(2) for z in range(3)))
M18_YM = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(2) for y in range(1, 3) for z in range(3)))
M18_ZP = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(2) for y in range(3) for z in range(2)))
M18_ZM = np.uint32(sum(1 << (x * 9 + y * 3 + z) for x in range(2) for y in range(3) for z in range(1, 3)))


def verify_certificate(cert: dict) -> Fraction:
    t0 = time.perf_counter()
    D = int(cert["D"])
    assert D == 2048
    HALF_D5 = 1 << 54
    MASK55 = (1 << 55) - 1
    SM = int(cert["SM"])
    links = cert["links"]

    # Validate exact rational bootstrap chain continuity from Campanino-Russo q_0 = 1/2
    prev_q = Fraction(1, 2)
    for idx_l, lnk in enumerate(links):
        p_frac = Fraction(lnk["p"][0], lnk["p"][1])
        q_frac = Fraction(lnk["q"][0], lnk["q"][1])
        assert q_frac == prev_q, f"Chain discontinuity at link {idx_l}: {q_frac} != {prev_q}"
        assert Fraction(0, 1) < p_frac < q_frac <= Fraction(1, 2)
        prev_q = p_frac
    final_ub = prev_q

    # Build D4 group tables on 3x3 entry masks, 5 exit faces, and 9 CoM patterns
    g_inv = [0] * 8
    for g in range(8):
        for h in range(8):
            if all(d4_pt(h, *d4_pt(g, y, z)) == (y, z) for y in range(3) for z in range(3)):
                g_inv[g] = h
    d4m = [[d4_mask(g, m) for m in range(512)] for g in range(8)]
    d4c = [[d4_ch(g, ch) for ch in range(32)] for g in range(8)]

    rep9 = [-1] * 9
    for m in range(1, 512):
        if rep9[pat9(m)] < 0:
            rep9[pat9(m)] = m
    d4p9 = [[pat9(d4m[g][rep9[pt]]) for pt in range(9)] for g in range(8)]
    # Verify pat9 is genuinely D4-equivariant on all 511 nonempty entry masks
    for g in range(8):
        for m in range(1, 512):
            assert pat9(d4m[g][m]) == d4p9[g][pat9(m)]
    orb9_rep = [4, 7, 8]
    orb9_of = [0] * 9
    g9_from = [0] * 9
    for pt in range(9):
        for o, rpt in enumerate(orb9_rep):
            for g in range(8):
                if d4p9[g][rpt] == pt:
                    orb9_of[pt] = o
                    g9_from[pt] = g

    # Build 102 D4-equivalence classes of 3x3 face masks (class 0 = empty mask)
    cid = np.zeros(512, dtype=np.int32)
    cls_rep: list[int] = []
    ncls = 0
    for m in range(512):
        best = min(d4m[g][m] for g in range(8))
        if best == m:
            cid[m] = ncls
            cls_rep.append(m)
            ncls += 1
    for m in range(512):
        cid[m] = cid[min(d4m[g][m] for g in range(8))]
    assert ncls == 102 and cls_rep[0] == 0

    z0_lut = np.array([((p & 1) | (((p >> 3) & 1) << 1) | (((p >> 6) & 1) << 2)) for p in range(512)], dtype=np.int32)
    z2_lut = np.array([(((p >> 2) & 1) | (((p >> 5) & 1) << 1) | (((p >> 8) & 1) << 2)) for p in range(512)], dtype=np.int32)
    pc9 = np.array([m.bit_count() for m in range(512)], dtype=np.int32)

    side1 = np.zeros((5, 512), dtype=np.int32)
    side2 = np.zeros((5, 512), dtype=np.int32)
    for r in range(512):
        side1[1, r] = (r & 0b111) << 3
        side1[2, r] = ((r >> 6) & 0b111) << 3
        side1[3, r] = ((r & 1) << 3) | (((r >> 3) & 1) << 4) | (((r >> 6) & 1) << 5)
        side1[4, r] = (((r >> 2) & 1) << 3) | (((r >> 5) & 1) << 4) | (((r >> 8) & 1) << 5)
        side2[0, r] = r
        side2[1, r] = (r & 0b111) << 6
        side2[2, r] = ((r >> 6) & 0b111) << 6
        side2[3, r] = ((r & 1) << 6) | (((r >> 3) & 1) << 7) | (((r >> 6) & 1) << 8)
        side2[4, r] = (((r >> 2) & 1) << 6) | (((r >> 5) & 1) << 7) | (((r >> 8) & 1) << 8)

    # Enumerate all D4 orbits of (p0, p1) and check exact orbit-sum = 512^2
    vis = bytearray(512 * 512)
    orbits = []
    mult_sum = 0
    for p0 in range(512):
        for p1 in range(512):
            idx = (p0 << 9) | p1
            if vis[idx]:
                continue
            mult = 0
            for g in range(8):
                q = (d4m[g][p0] << 9) | d4m[g][p1]
                if not vis[q]:
                    vis[q] = 1
                    mult += 1
            mult_sum += mult
            if p0 != 0:
                orbits.append((p0, p1, mult))
    assert mult_sum == 512 * 512

    adj18 = [0] * 18
    ex01 = [[0] * 18 for _ in range(5)]
    for x in range(2):
        for y in range(3):
            for z in range(3):
                u = x * 9 + y * 3 + z
                if x > 0:
                    adj18[u] |= 1 << ((x - 1) * 9 + y * 3 + z)
                if x < 1:
                    adj18[u] |= 1 << ((x + 1) * 9 + y * 3 + z)
                if y > 0:
                    adj18[u] |= 1 << (x * 9 + (y - 1) * 3 + z)
                if y < 2:
                    adj18[u] |= 1 << (x * 9 + (y + 1) * 3 + z)
                if z > 0:
                    adj18[u] |= 1 << (x * 9 + y * 3 + z - 1)
                if z < 2:
                    adj18[u] |= 1 << (x * 9 + y * 3 + z + 1)
                if y == 0:
                    ex01[1][u] = 1 << (x * 3 + z)
                if y == 2:
                    ex01[2][u] = 1 << (x * 3 + z)
                if z == 0:
                    ex01[3][u] = 1 << (x * 3 + y)
                if z == 2:
                    ex01[4][u] = 1 << (x * 3 + y)

    # Partition orbits into exact kt<=1 (Part A) and exact kt>=2 direct 27-bit (Part B)
    st_map: dict[tuple[int, int, int, int, int], list[int]] = {}
    k1_sf_maps: dict[tuple[int, int], dict[tuple[int, int, int, int, int], list[int]]] = {}
    direct_by_p0: list[list[tuple[int, int]]] = [[] for _ in range(512)]
    n_k1_orbs = 0
    n_dir_orbs = 0

    for p0, p1, mult in orbits:
        k01 = p0.bit_count() + p1.bit_count()
        cfg18 = p0 | (p1 << 9)
        rem = cfg18
        comps = []
        touched_p1 = 0
        while rem & 511:
            s0 = rem & 511
            s0 = (s0 & -s0).bit_length() - 1
            c = 1 << s0
            fr = c
            while fr:
                u = (fr & -fr).bit_length() - 1
                fr ^= 1 << u
                nx = (adj18[u] & cfg18) & ~c
                c |= nx
                fr |= nx
            rem ^= c
            em = c & 511
            t1 = (c >> 9) & 511
            touched_p1 |= t1
            s1 = s2 = s3 = s4 = 0
            tmp = c
            while tmp:
                u = (tmp & -tmp).bit_length() - 1
                tmp ^= 1 << u
                s1 |= ex01[1][u]
                s2 |= ex01[2][u]
                s3 |= ex01[3][u]
                s4 |= ex01[4][u]
            comps.append((em, t1, s1, s2, s3, s4))

        float1 = p1 & ~touched_p1
        touch_idx = [i for i, cp in enumerate(comps) if cp[1] != 0]
        nr = len(comps)
        if len(touch_idx) <= 1:
            n_k1_orbs += 1
            bt = touch_idx[0] if touch_idx else -1
            sf_key = (comps[bt][1], float1) if bt >= 0 else None
            if sf_key is not None and sf_key not in k1_sf_maps:
                k1_sf_maps[sf_key] = {}
            for J in range(1, 1 << nr):
                e1 = e2 = e3 = e4 = 0
                for b in range(nr):
                    if J & (1 << b):
                        e1 |= comps[b][2]
                        e2 |= comps[b][3]
                        e3 |= comps[b][4]
                        e4 |= comps[b][5]
                uses_t = (bt >= 0) and bool(J & (1 << bt))
                c1 = int(cid[e1])
                c2 = int(cid[e2])
                c3 = int(cid[e3])
                c4 = int(cid[e4])
                I = J
                while True:
                    forb = 0
                    for b in range(nr):
                        if not (I & (1 << b)):
                            forb |= comps[b][0]
                    sup = 511 & ~forb
                    sgn = -1 if ((J ^ I).bit_count() & 1) else 1
                    ms = sgn * mult
                    if not uses_t:
                        key = (sup, c1, c2, c3, c4)
                        rec = st_map.get(key)
                        if rec is None:
                            rec = [0] * 20
                            st_map[key] = rec
                        rec[k01] += ms
                        rec[19] += mult
                    else:
                        key = (sup, e1, e2, e3, e4)
                        mp = k1_sf_maps[sf_key]
                        rec = mp.get(key)
                        if rec is None:
                            rec = [0] * 20
                            mp[key] = rec
                        rec[k01] += ms
                        rec[19] += mult
                    if I == 0:
                        break
                    I = (I - 1) & J
        else:
            n_dir_orbs += 1
            direct_by_p0[p0].append((p1, mult))

    st_keys = list(st_map.keys())
    st_sup = np.array([k[0] for k in st_keys], dtype=np.int32)
    st_cf = np.array(
        [[0] * len(st_keys), [k[1] for k in st_keys], [k[2] for k in st_keys], [k[3] for k in st_keys], [k[4] for k in st_keys]],
        dtype=np.int32,
    )
    st_poly = np.array([st_map[k][:19] for k in st_keys], dtype=np.int64)
    st_err = np.array([st_map[k][19] for k in st_keys], dtype=np.int64)

    # Precompute exact 18-bit (x=1,2) reachability delta tables for all active (seed, float1) pairs
    p2_vals = np.arange(512, dtype=np.uint32)
    p2_sh9 = p2_vals << np.uint32(9)
    p2_pc = pc9[p2_vals]
    comb9 = np.array([math.comb(9, k2) for k2 in range(10)], dtype=np.int64)

    k1_entries = []
    tot_k1_rows = 0
    for (seed, float1), mp in k1_sf_maps.items():
        if not mp:
            continue
        p1_avail = np.uint32(seed | float1)
        cg = p1_avail | p2_sh9
        c = np.full(512, np.uint32(seed), dtype=np.uint32)
        while True:
            nx = (
                ((c & M18_XP) << np.uint32(9))
                | ((c & M18_XM) >> np.uint32(9))
                | ((c & M18_YP) << np.uint32(3))
                | ((c & M18_YM) >> np.uint32(3))
                | ((c & M18_ZP) << np.uint32(1))
                | ((c & M18_ZM) >> np.uint32(1))
            ) & cg
            diff = nx & ~c
            if not np.any(diff):
                break
            c |= diff
        ex1 = ((c & np.uint32(511)) & ~np.uint32(seed)).astype(np.int32)
        r2 = ((c >> np.uint32(9)) & np.uint32(511)).astype(np.int32)
        d0 = cid[r2]
        d1 = side1[1, ex1] | side2[1, r2]
        d2 = side1[2, ex1] | side2[2, r2]
        d3 = side1[3, ex1] | side2[3, r2]
        d4 = side1[4, ex1] | side2[4, r2]
        packed = (
            d0.astype(np.int64)
            | (d1.astype(np.int64) << 9)
            | (d2.astype(np.int64) << 18)
            | (d3.astype(np.int64) << 27)
            | (d4.astype(np.int64) << 36)
        )
        u_pack, inv = np.unique(packed, return_inverse=True)
        U = len(u_pack)
        cnt = np.zeros((U, 10), dtype=np.int64)
        np.add.at(cnt, (inv, p2_pc), 1)
        assert np.array_equal(cnt.sum(axis=0), comb9)
        u_d0 = (u_pack & 511).astype(np.int32)
        u_d1 = ((u_pack >> 9) & 511).astype(np.int32)
        u_d2 = ((u_pack >> 18) & 511).astype(np.int32)
        u_d3 = ((u_pack >> 27) & 511).astype(np.int32)
        u_d4 = ((u_pack >> 36) & 511).astype(np.int32)
        tot_u = cnt.sum(axis=1)

        ks = list(mp.keys())
        tot_k1_rows += len(ks) * U
        k1_entries.append(
            (
                u_d0,
                u_d1,
                u_d2,
                u_d3,
                u_d4,
                cnt,
                tot_u,
                np.array(ks, dtype=np.int32),
                np.array([mp[k][:19] for k in ks], dtype=np.int64),
                np.array([mp[k][19] for k in ks], dtype=np.int64),
            )
        )

    print(
        f"Partitioned {len(orbits):,} orbits in {time.perf_counter()-t0:.2f}s: "
        f"kt<=1={n_k1_orbs:,} ({len(k1_entries)} sf-pairs, k1_rows={tot_k1_rows:,}), "
        f"kt>=2={n_dir_orbs:,} ({n_dir_orbs*512:,} cfgs)",
        file=sys.stderr,
        flush=True,
    )

    # Exact integer scaling parameters
    S_BITS = 48
    S = 1 << S_BITS
    RED_SHIFT = 33
    REM_SHIFT = 55 - RED_SHIFT  # 22
    MAX_W_ABS = 1 << (62 - REM_SHIFT)  # 2^40

    link_states = []
    for lnk in links:
        P = int(lnk["P"])
        p_num, p_den = int(lnk["p"][0]), int(lnk["p"][1])
        R = np.array(lnk["R"], dtype=np.int64)
        tau = [int(t) for t in lnk["tau"]]
        assert len(R) == 102 and len(tau) == 102
        assert R[0] == 0 and int(R.min()) >= 0 and int(R.max()) <= D

        v_pat = np.zeros((P, 32), dtype=np.int64)
        if P == 1:
            v_pat[0] = cert["v1_orb"][0]
            pat_fn = lambda m: 0
            orb_of = [0]
            d4p = [[0] for _ in range(8)]
            norb = 1
        elif P == 9:
            v9 = cert["v9_orb"]
            for pt in range(9):
                o = orb9_of[pt]
                g = g9_from[pt]
                for ch in range(32):
                    v_pat[pt, d4c[g][ch]] = v9[o][ch]
            pat_fn = pat9
            orb_of = orb9_of
            d4p = d4p9
            norb = 3
        else:
            raise ValueError(f"Unexpected P={P}")

        # Verify score weights are nonnegative, vanish on empty exit (ch=0), and are D4-equivariant
        assert int(v_pat.min()) >= 0 and int(v_pat[:, 0].max()) == 0
        for g in range(8):
            for pt in range(P):
                for ch in range(32):
                    assert v_pat[d4p[g][pt], d4c[g][ch]] == v_pat[pt, ch]
        max_vsum = int(v_pat.sum(axis=1).max())
        assert max_vsum * (1 << (55 - RED_SHIFT)) < (1 << 50)
        max_srem = max_vsum * ((1 << RED_SHIFT) - 1)
        safe_rem_thr = (1 << 55) - max_srem

        ts_orb: list[set[int]] = [set() for _ in range(norb)]
        for c in range(1, 102):
            if R[c] > 0:
                assert 1 <= tau[c] <= SM, f"Active class {c} has invalid tau={tau[c]}"
                ts_orb[orb_of[pat_fn(cls_rep[c])]].add(tau[c])
        ts_orb_sorted = [sorted(s) for s in ts_orb]
        K_pt = [len(ts_orb_sorted[orb_of[pt]]) + 1 for pt in range(P)]
        sc_to_bin = np.zeros((P, SM + 1), dtype=np.int32)
        for pt in range(P):
            ts = ts_orb_sorted[orb_of[pt]]
            for sc in range(SM + 1):
                b = 0
                for t in ts:
                    if sc >= t:
                        b += 1
                sc_to_bin[pt, sc] = b
        tau_bin = [0] * 102
        for c in range(1, 102):
            o = orb_of[pat_fn(cls_rep[c])]
            tau_bin[c] = (ts_orb_sorted[o].index(tau[c]) + 1) if (R[c] > 0 and tau[c] <= SM) else (len(ts_orb_sorted[o]) + 1)
            if R[c] > 0:
                assert tau_bin[c] >= 1

        B = D - R
        p2_lut = np.empty((4, 102 * 102), dtype=np.int64)
        p2_lut[0] = (B[:, None] * B[None, :]).ravel()
        p2_lut[1] = (R[:, None] * B[None, :]).ravel()
        p2_lut[2] = (B[:, None] * R[None, :]).ravel()
        p2_lut[3] = (R[:, None] * R[None, :]).ravel()

        pden27 = p_den ** 27
        W27 = np.array([(S * (p_num ** k) * ((p_den - p_num) ** (27 - k))) // pden27 for k in range(28)], dtype=np.int64)
        W27_mat = np.array([[W27[k01 + k2] for k2 in range(10)] for k01 in range(19)], dtype=np.int64)
        W01_st = W27_mat @ comb9

        link_states.append(
            {
                "lnk": lnk,
                "P": P,
                "R": R,
                "B": B,
                "p2_lut": p2_lut,
                "v_pat": np.ascontiguousarray(v_pat, dtype=np.int64),
                "v_f64": np.ascontiguousarray(v_pat, dtype=np.float64),
                "safe_rem_thr": safe_rem_thr,
                "pat_fn": pat_fn,
                "d4p": d4p,
                "K_pt": K_pt,
                "sc_to_bin": sc_to_bin,
                "tau_bin": tau_bin,
                "W27": W27,
                "W27_mat": W27_mat,
                "W01_st": W01_st,
                "p_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
                "pe_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
                "mu_acc": [np.zeros((32, 512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
                "me_acc": [np.zeros((512, K_pt[pt]), dtype=np.int64) for pt in range(P)],
            }
        )

    def compute_pred_scores_exact(st, cf0, cf1, cf2, cf3, cf4):
        M = len(cf0)
        p2_lut = st["p2_lut"]
        p01 = p2_lut[:, cf0 * 102 + cf1]
        p34 = p2_lut[:, cf3 * 102 + cf4]
        p012 = np.empty((8, M), dtype=np.int64)
        p012[:4] = p01 * st["B"][cf2]
        p012[4:] = p01 * st["R"][cf2]
        pint_T = (p34[:, None, :] * p012[None, :, :]).reshape(32, M)
        p_red_T = pint_T >> RED_SHIFT
        # Bit-exact integer BLAS screening on p_red_T (max sum < 2^50 << 2^53)
        s_red = (st["v_f64"] @ p_red_T.astype(np.float64)).astype(np.int64)
        hi_s = (s_red << RED_SHIFT) + HALF_D5
        scores = hi_s >> 55
        # Refine every column within exact max_srem of a 2^55 rounding boundary in int64
        bad_cols = np.nonzero(np.any((hi_s & MASK55) >= st["safe_rem_thr"], axis=0))[0]
        if len(bad_cols):
            scores[:, bad_cols] = ((st["v_pat"] @ pint_T[:, bad_cols]) + HALF_D5) >> 55
        return p_red_T, scores

    def eval_static_exact(st):
        M = len(st_sup)
        p2_lut = st["p2_lut"]
        p01 = p2_lut[:, st_cf[0] * 102 + st_cf[1]]
        p34 = p2_lut[:, st_cf[3] * 102 + st_cf[4]]
        p012 = np.empty((8, M), dtype=np.int64)
        p012[:4] = p01 * st["B"][st_cf[2]]
        p012[4:] = p01 * st["R"][st_cf[2]]
        pint_T = (p34[:, None, :] * p012[None, :, :]).reshape(32, M)
        scores = ((st["v_pat"] @ pint_T) + HALF_D5) >> 55
        w_sgn = st_poly @ st["W01_st"]
        e_w = st_err * 512
        P = st["P"]
        sc_to_bin = st["sc_to_bin"]
        for i in range(M):
            sup = int(st_sup[i])
            w = int(w_sgn[i])
            ew = int(e_w[i])
            wa = abs(w)
            sg = -1 if w < 0 else 1
            for pt in range(P):
                b = int(sc_to_bin[pt, int(scores[pt, i])])
                if b == 0:
                    continue
                st["p_acc"][pt][sup, b] += w
                st["pe_acc"][pt][sup, b] += ew
                st["me_acc"][pt][sup, b] += ew + 1
                for ch in range(32):
                    st["mu_acc"][pt][ch, sup, b] += ((wa * int(pint_T[ch, i])) >> 55) * sg

    def eval_signed_stream(st, cf0, cf1, cf2, cf3, cf4, w_sgn, e_w, sup_arr):
        M = len(cf0)
        if M == 0:
            return
        p_red_T, scores = compute_pred_scores_exact(st, cf0, cf1, cf2, cf3, cf4)
        w_abs = np.abs(w_sgn)
        sgn = np.where(w_sgn < 0, -1, 1).astype(np.int64)
        max_w = int(w_abs.max())
        split_big = max_w >= MAX_W_ABS
        if split_big:
            assert max_w < (1 << 50), f"w_abs overflow guard triggered: {max_w}"
            w_hi = w_abs >> 12
            w_lo = w_abs & 4095
            e_mu = e_w + (w_abs >> REM_SHIFT) + 2
        else:
            e_mu = e_w + (w_abs >> REM_SHIFT) + 1
        assert int(w_abs.sum()) < (1 << 52)
        assert int(e_mu.sum()) < (1 << 52)

        wf = w_sgn.astype(np.float64)
        ew_f = e_w.astype(np.float64)
        em_f = e_mu.astype(np.float64)
        P = st["P"]
        sc_to_bin = st["sc_to_bin"]
        K_pt = st["K_pt"]

        plan = []
        for pt in range(P):
            K = K_pt[pt]
            mlen = 512 * K
            bins = sc_to_bin[pt, scores[pt]]
            sel = np.nonzero(bins > 0)[0]
            if len(sel) == 0:
                continue
            idx = sup_arr[sel] * K + bins[sel]
            st["p_acc"][pt].ravel()[:] += np.bincount(idx, weights=wf[sel], minlength=mlen).astype(np.int64)
            st["pe_acc"][pt].ravel()[:] += np.bincount(idx, weights=ew_f[sel], minlength=mlen).astype(np.int64)
            st["me_acc"][pt].ravel()[:] += np.bincount(idx, weights=em_f[sel], minlength=mlen).astype(np.int64)
            plan.append((st["mu_acc"][pt].reshape(32, mlen), idx, mlen, sel))

        if not plan:
            return
        for ch in range(32):
            pr = p_red_T[ch]
            if split_big:
                vc = ((((pr * w_hi) >> (REM_SHIFT - 12)) + ((pr * w_lo) >> REM_SHIFT)) * sgn).astype(np.float64)
            else:
                vc = (((pr * w_abs) >> REM_SHIFT) * sgn).astype(np.float64)
            for ma_f, idx, mlen, sel in plan:
                ma_f[ch] += np.bincount(idx, weights=vc[sel], minlength=mlen).astype(np.int64)

    # PART A: Exact kt <= 1 compression (86.6% of all orbits)
    tA = time.perf_counter()
    BATCH_A = 65536
    for st in link_states:
        eval_static_exact(st)

    buf_g: list[list[np.ndarray]] = [[] for _ in range(7)]
    buf_w: list[list[np.ndarray]] = [[] for _ in range(len(link_states))]
    blen = 0

    def fl_k1():
        nonlocal blen
        if blen == 0:
            return
        sup_a, c0, c1, c2, c3, c4, ew = [np.concatenate(b) for b in buf_g]
        for b in buf_g:
            b.clear()
        for li, st in enumerate(link_states):
            ws = np.concatenate(buf_w[li])
            buf_w[li].clear()
            eval_signed_stream(st, c0, c1, c2, c3, c4, ws, ew, sup_a)
        blen = 0

    for u_d0, u_d1, u_d2, u_d3, u_d4, cnt, tot_u, meta, poly, absm in k1_entries:
        U = len(u_d0)
        WC_list = [st["W27_mat"] @ cnt.T for st in link_states]
        chunk = max(1, BATCH_A // U)
        for s_i in range(0, len(meta), chunk):
            e_i = min(s_i + chunk, len(meta))
            sub = meta[s_i:e_i]
            C = e_i - s_i
            buf_g[0].append(np.repeat(sub[:, 0], U))
            buf_g[1].append(np.tile(u_d0, C))
            buf_g[2].append(cid[(sub[:, 1][:, None] | u_d1[None, :]).ravel()])
            buf_g[3].append(cid[(sub[:, 2][:, None] | u_d2[None, :]).ravel()])
            buf_g[4].append(cid[(sub[:, 3][:, None] | u_d3[None, :]).ravel()])
            buf_g[5].append(cid[(sub[:, 4][:, None] | u_d4[None, :]).ravel()])
            buf_g[6].append((absm[s_i:e_i, None] * tot_u[None, :]).ravel())
            p_sub = poly[s_i:e_i]
            for li, WC in enumerate(WC_list):
                buf_w[li].append((p_sub @ WC).ravel())
            blen += C * U
            if blen >= BATCH_A:
                fl_k1()
    fl_k1()
    print(f"Part A done in {time.perf_counter()-tA:.2f}s", file=sys.stderr, flush=True)

    # PART B: Exact direct 27-bit flood-fill on remaining 4,675 kt >= 2 orbits (13.4%)
    tB = time.perf_counter()
    BATCH_B = 65536

    def eval_multi_sup(cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub, sup_cols, sgn_cols, is_nr1_pair=False):
        M = len(cf0)
        if M == 0:
            return
        ew_f = mult_sub.astype(np.float64)
        for st in link_states:
            p_red_T, scores = compute_pred_scores_exact(st, cf0, cf1, cf2, cf3, cf4)
            w_abs = mult_sub * st["W27"][pc_sub]
            assert int(w_abs.max()) < MAX_W_ABS
            assert int(w_abs.sum()) < (1 << 52)
            e_mu = mult_sub + (w_abs >> REM_SHIFT) + 1
            wf = w_abs.astype(np.float64)
            em_f = e_mu.astype(np.float64)
            P = st["P"]
            sc_to_bin = st["sc_to_bin"]
            K_pt = st["K_pt"]

            if is_nr1_pair:
                s_pos, s_neg = sup_cols[0], sup_cols[1]
                bins_list = []
                for pt in range(P):
                    bins = sc_to_bin[pt, scores[pt]]
                    sel = np.nonzero(bins > 0)[0]
                    if len(sel) == 0:
                        continue
                    b_s = bins[sel]
                    K = K_pt[pt]
                    bc_p = np.bincount(b_s, weights=wf[sel], minlength=K).astype(np.int64)
                    bc_pe = np.bincount(b_s, weights=ew_f[sel], minlength=K).astype(np.int64)
                    bc_me = np.bincount(b_s, weights=em_f[sel], minlength=K).astype(np.int64)
                    st["p_acc"][pt][s_pos] += bc_p
                    st["pe_acc"][pt][s_pos] += bc_pe
                    st["me_acc"][pt][s_pos] += bc_me
                    st["p_acc"][pt][s_neg] -= bc_p
                    st["pe_acc"][pt][s_neg] += bc_pe
                    st["me_acc"][pt][s_neg] += bc_me
                    bins_list.append((pt, sel, b_s, K))
                if not bins_list:
                    continue
                for ch in range(32):
                    vc = ((p_red_T[ch] * w_abs) >> REM_SHIFT).astype(np.float64)
                    for pt, sel, b_s, K in bins_list:
                        bc_m = np.bincount(b_s, weights=vc[sel], minlength=K).astype(np.int64)
                        st["mu_acc"][pt][ch, s_pos] += bc_m
                        st["mu_acc"][pt][ch, s_neg] -= bc_m
                continue

            # Group by pattern so vc[sel] is sliced ONCE per pattern across all sup_cols!
            pt_plan = []
            for pt in range(P):
                bins = sc_to_bin[pt, scores[pt]]
                sel = np.nonzero(bins > 0)[0]
                if len(sel) == 0:
                    continue
                K = K_pt[pt]
                mlen = 512 * K
                pa = st["p_acc"][pt].ravel()
                pea = st["pe_acc"][pt].ravel()
                mea = st["me_acc"][pt].ravel()
                ma_f = st["mu_acc"][pt].reshape(32, mlen)
                b_s = bins[sel]
                ew_s = ew_f[sel]
                em_s = em_f[sel]
                wf_s = wf[sel]
                sup_items = []
                for sup_c, sgn_c in zip(sup_cols, sgn_cols):
                    idx = sup_c[sel] * K + b_s
                    pea += np.bincount(idx, weights=ew_s, minlength=mlen).astype(np.int64)
                    mea += np.bincount(idx, weights=em_s, minlength=mlen).astype(np.int64)
                    bc_p = np.bincount(idx, weights=wf_s, minlength=mlen).astype(np.int64)
                    if sgn_c > 0:
                        pa += bc_p
                    else:
                        pa -= bc_p
                    sup_items.append((idx, sgn_c))
                pt_plan.append((ma_f, mlen, sel, sup_items))
            if not pt_plan:
                continue
            for ch in range(32):
                vc = ((p_red_T[ch] * w_abs) >> REM_SHIFT).astype(np.float64)
                for ma_f, mlen, sel, sup_items in pt_plan:
                    vc_s = vc[sel]
                    for idx, sgn_c in sup_items:
                        bc_m = np.bincount(idx, weights=vc_s, minlength=mlen).astype(np.int64)
                        if sgn_c > 0:
                            ma_f[ch] += bc_m
                        else:
                            ma_f[ch] -= bc_m

    bJ1: list[list[np.ndarray]] = [[] for _ in range(9)]
    nJ1 = 0
    bJ2: list[list[np.ndarray]] = [[] for _ in range(11)]
    nJ2 = 0
    bJ3: list[list[np.ndarray]] = [[] for _ in range(15)]
    nJ3 = 0
    bJ4: list[list[np.ndarray]] = [[] for _ in range(9)]
    nJ4 = 0

    def fl_J1():
        nonlocal nJ1
        if nJ1 == 0:
            return
        arrs = [np.concatenate(x) for x in bJ1]
        for x in bJ1:
            x.clear()
        nJ1 = 0
        eval_multi_sup(arrs[0], arrs[1], arrs[2], arrs[3], arrs[4], arrs[5], arrs[6], [arrs[7], arrs[8]], [1, -1])

    def fl_J2():
        nonlocal nJ2
        if nJ2 == 0:
            return
        arrs = [np.concatenate(x) for x in bJ2]
        for x in bJ2:
            x.clear()
        nJ2 = 0
        eval_multi_sup(
            arrs[0], arrs[1], arrs[2], arrs[3], arrs[4], arrs[5], arrs[6], [arrs[7], arrs[8], arrs[9], arrs[10]], [1, -1, -1, 1]
        )

    def fl_J3():
        nonlocal nJ3
        if nJ3 == 0:
            return
        arrs = [np.concatenate(x) for x in bJ3]
        for x in bJ3:
            x.clear()
        nJ3 = 0
        eval_multi_sup(
            arrs[0], arrs[1], arrs[2], arrs[3], arrs[4], arrs[5], arrs[6], arrs[7:15], [1, -1, -1, 1, -1, 1, 1, -1]
        )

    def fl_J4():
        nonlocal nJ4
        if nJ4 == 0:
            return
        c0, c1, c2, c3, c4, pcs, ms, sups, sgns = [np.concatenate(x) for x in bJ4]
        for x in bJ4:
            x.clear()
        nJ4 = 0
        for st in link_states:
            eval_signed_stream(st, c0, c1, c2, c3, c4, ms * st["W27"][pcs] * sgns, ms, sups)

    p2_shifted = p2_vals << np.uint32(18)

    for p0 in range(1, 512):
        olist = direct_by_p0[p0]
        if not olist:
            continue
        p1_arr = np.array([x[0] for x in olist], dtype=np.uint32)
        m_arr = np.array([x[1] for x in olist], dtype=np.int64)
        pc01_arr = pc9[p0] + pc9[p1_arr]
        nr1_c: list[list[np.ndarray]] = [[] for _ in range(7)]
        nr1_n = 0
        sup_neg_p0 = 511 & ~p0

        for st_i in range(0, len(p1_arr), 128):
            en_i = min(st_i + 128, len(p1_arr))
            base_01 = np.uint32(p0) | (p1_arr[st_i:en_i] << np.uint32(9))
            cfg = (base_01[:, None] | p2_shifted[None, :]).ravel()
            pc = (pc01_arr[st_i:en_i, None] + p2_pc[None, :]).ravel()
            mult = np.repeat(m_arr[st_i:en_i], 512)
            N = len(cfg)

            rem = cfg.copy()
            comps = []
            em_list = []
            nr_arr = np.zeros(N, dtype=np.int32)
            while True:
                rem0 = rem & np.uint32(511)
                idx = np.nonzero(rem0)[0]
                if len(idx) == 0:
                    break
                r0 = rem0[idx]
                c = r0 & (-r0.astype(np.int32)).astype(np.uint32)
                cg = cfg[idx]
                while True:
                    nx = (
                        ((c & M_XP) << np.uint32(9))
                        | ((c & M_XM) >> np.uint32(9))
                        | ((c & M_YP) << np.uint32(3))
                        | ((c & M_YM) >> np.uint32(3))
                        | ((c & M_ZP) << np.uint32(1))
                        | ((c & M_ZM) >> np.uint32(1))
                    ) & cg
                    diff = nx & ~c
                    if not np.any(diff):
                        break
                    c |= diff
                rem[idx] ^= c
                full_c = np.zeros(N, dtype=np.uint32)
                full_c[idx] = c
                comps.append(full_c)
                em_list.append((full_c & np.uint32(511)).astype(np.int32))
                nr_arr[idx] += 1

            sel1 = np.nonzero(nr_arr == 1)[0]
            if len(sel1):
                u_mask = comps[0][sel1]
                p0_u = (u_mask & np.uint32(511)).astype(np.int32)
                p1_u = ((u_mask >> np.uint32(9)) & np.uint32(511)).astype(np.int32)
                p2_u = ((u_mask >> np.uint32(18)) & np.uint32(511)).astype(np.int32)
                nr1_c[0].append(cid[p2_u])
                nr1_c[1].append(cid[(p0_u & 7) | ((p1_u & 7) << 3) | ((p2_u & 7) << 6)])
                nr1_c[2].append(cid[((p0_u >> 6) & 7) | (((p1_u >> 6) & 7) << 3) | (((p2_u >> 6) & 7) << 6)])
                nr1_c[3].append(cid[z0_lut[p0_u] | (z0_lut[p1_u] << 3) | (z0_lut[p2_u] << 6)])
                nr1_c[4].append(cid[z2_lut[p0_u] | (z2_lut[p1_u] << 3) | (z2_lut[p2_u] << 6)])
                nr1_c[5].append(pc[sel1])
                nr1_c[6].append(mult[sel1])
                nr1_n += len(sel1)
                if nr1_n >= BATCH_B:
                    a = [np.concatenate(x) for x in nr1_c]
                    for x in nr1_c:
                        x.clear()
                    nr1_n = 0
                    eval_multi_sup(a[0], a[1], a[2], a[3], a[4], a[5], a[6], [511, sup_neg_p0], [1, -1], is_nr1_pair=True)

            for nr in range(2, len(comps) + 1):
                sel = np.nonzero(nr_arr == nr)[0]
                M = len(sel)
                if M == 0:
                    continue
                c_sub = [comps[b][sel] for b in range(nr)]
                em_sub = [em_list[b][sel] for b in range(nr)]
                pc_sub = pc[sel]
                mult_sub = mult[sel]
                for J in range(1, 1 << nr):
                    u_mask = np.zeros(M, dtype=np.uint32)
                    j_bits = []
                    for b in range(nr):
                        if J & (1 << b):
                            u_mask |= c_sub[b]
                            j_bits.append(b)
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
                        if not (J & (1 << b)):
                            base_forb |= em_sub[b]

                    kJ = len(j_bits)
                    if kJ == 1:
                        e0 = em_sub[j_bits[0]]
                        for i, v in enumerate(
                            (cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub, 511 & ~base_forb, 511 & ~(base_forb | e0))
                        ):
                            bJ1[i].append(v)
                        nJ1 += M
                        if nJ1 >= BATCH_B:
                            fl_J1()
                    elif kJ == 2:
                        e0 = em_sub[j_bits[0]]
                        e1 = em_sub[j_bits[1]]
                        for i, v in enumerate(
                            (
                                cf0,
                                cf1,
                                cf2,
                                cf3,
                                cf4,
                                pc_sub,
                                mult_sub,
                                511 & ~base_forb,
                                511 & ~(base_forb | e0),
                                511 & ~(base_forb | e1),
                                511 & ~(base_forb | e0 | e1),
                            )
                        ):
                            bJ2[i].append(v)
                        nJ2 += M
                        if nJ2 >= BATCH_B:
                            fl_J2()
                    elif kJ == 3:
                        e0 = em_sub[j_bits[0]]
                        e1 = em_sub[j_bits[1]]
                        e2 = em_sub[j_bits[2]]
                        sups = [
                            511 & ~base_forb,
                            511 & ~(base_forb | e0),
                            511 & ~(base_forb | e1),
                            511 & ~(base_forb | e0 | e1),
                            511 & ~(base_forb | e2),
                            511 & ~(base_forb | e0 | e2),
                            511 & ~(base_forb | e1 | e2),
                            511 & ~(base_forb | e0 | e1 | e2),
                        ]
                        for i, v in enumerate((cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub) + tuple(sups)):
                            bJ3[i].append(v)
                        nJ3 += M
                        if nJ3 >= BATCH_B:
                            fl_J3()
                    else:
                        I = J
                        while True:
                            forb = base_forb.copy()
                            for b in j_bits:
                                if not (I & (1 << b)):
                                    forb |= em_sub[b]
                            sgn_I = -1 if ((J ^ I).bit_count() & 1) else 1
                            for i, v in enumerate(
                                (cf0, cf1, cf2, cf3, cf4, pc_sub, mult_sub, 511 & ~forb, np.full(M, sgn_I, dtype=np.int64))
                            ):
                                bJ4[i].append(v)
                            nJ4 += M
                            if nJ4 >= BATCH_B:
                                fl_J4()
                            if I == 0:
                                break
                            I = (I - 1) & J

        if nr1_n > 0:
            a = [np.concatenate(x) for x in nr1_c]
            eval_multi_sup(a[0], a[1], a[2], a[3], a[4], a[5], a[6], [511, sup_neg_p0], [1, -1], is_nr1_pair=True)

    fl_J1()
    fl_J2()
    fl_J3()
    fl_J4()
    print(f"Part B done in {time.perf_counter()-tB:.2f}s (total={time.perf_counter()-t0:.2f}s)", file=sys.stderr, flush=True)

    # Exact superset Mobius SOS + exhaustive 7,579 Dedekind Strassen checks in exact Python int
    dedekind = build_dedekind_events()
    denom = 8 * S
    for st in link_states:
        lnk = st["lnk"]
        P = st["P"]
        R = st["R"]
        p_num, p_den = int(lnk["p"][0]), int(lnk["p"][1])
        q_num, q_den = int(lnk["q"][0]), int(lnk["q"][1])
        pat_fn = st["pat_fn"]
        d4p = st["d4p"]
        K_pt = st["K_pt"]
        tau_bin = st["tau_bin"]
        p_acc = st["p_acc"]
        pe_acc = st["pe_acc"]
        mu_acc = st["mu_acc"]
        me_acc = st["me_acc"]

        for pt in range(P):
            K = K_pt[pt]
            pa = p_acc[pt]
            pea = pe_acc[pt]
            ma = mu_acc[pt]
            mea = me_acc[pt]
            for i in range(9):
                step = 1 << i
                pa_v = pa.reshape(-1, 2, step, K)
                pa_v[:, 0] += pa_v[:, 1]
                pea_v = pea.reshape(-1, 2, step, K)
                pea_v[:, 0] += pea_v[:, 1]
                ma_v = ma.reshape(32, -1, 2, step, K)
                ma_v[:, :, 0] += ma_v[:, :, 1]
                mea_v = mea.reshape(-1, 2, step, K)
                mea_v[:, 0] += mea_v[:, 1]

        Q_DEN = q_den ** 5
        nu_num = [(q_num ** ch.bit_count()) * ((q_den - q_num) ** (5 - ch.bit_count())) for ch in range(32)]
        assert sum(nu_num) == Q_DEN

        min_r_margin = 1.0
        min_dom_margin = 1.0
        max_p_err = 0.0
        max_m_err = 0.0
        for c in range(1, 102):
            if R[c] == 0:
                continue
            mr = cls_rep[c]
            pr = pat_fn(mr)
            tb = tau_bin[c]
            p_c = 0
            pe_c = 0
            mu_c = [0] * 32
            me_c = 0
            for g in range(8):
                gi = g_inv[g]
                m_src = d4m[gi][mr]
                p_src = d4p[gi][pr]
                p_c += int(p_acc[p_src][m_src, tb:].sum())
                pe_c += int(pe_acc[p_src][m_src, tb:].sum())
                ma = mu_acc[p_src][:, m_src, tb:].sum(axis=1)
                me_c += int(me_acc[p_src][m_src, tb:].sum())
                for ch in range(32):
                    mu_c[d4c[g][ch]] += int(ma[ch])

            max_p_err = max(max_p_err, pe_c / denom)
            max_m_err = max(max_m_err, me_c / denom)
            # Rigorous lower bound: P_p(A_c) >= (p_c - pe_c) / denom >= R[c] / D
            p_lo = p_c - pe_c
            assert D * p_lo >= int(R[c]) * denom, f"Class {c} failed Pr(A_c) >= R[c]/D"
            min_r_margin = min(min_r_margin, p_lo / denom - int(R[c]) / D)

            # Rigorous Strassen domination for all 7,579 nontrivial increasing events E in {0,1}^5:
            # We verify mu_lo(E) / (mu_lo(E) + mu_hi(E^c)) >= nu(E) <=> (Q_DEN - nu_E)*mu_lo(E) >= nu_E*mu_hi(E^c)
            mu_lo = [max(0, mu_c[ch] - me_c) for ch in range(32)]
            mu_hi = [mu_c[ch] + me_c for ch in range(32)]
            lo_t = [[0] * 256 for _ in range(4)]
            hi_t = [[0] * 256 for _ in range(4)]
            nu_t = [[0] * 256 for _ in range(4)]
            for b in range(4):
                off = b * 8
                for mask8 in range(1, 256):
                    lsb = mask8 & -mask8
                    bit = lsb.bit_length() - 1
                    prev = mask8 ^ lsb
                    lo_t[b][mask8] = lo_t[b][prev] + mu_lo[off + bit]
                    hi_t[b][mask8] = hi_t[b][prev] + mu_hi[off + bit]
                    nu_t[b][mask8] = nu_t[b][prev] + nu_num[off + bit]
            tot_hi = sum(mu_hi)
            t0_lo, t1_lo, t2_lo, t3_lo = lo_t
            t0_hi, t1_hi, t2_hi, t3_hi = hi_t
            t0_nu, t1_nu, t2_nu, t3_nu = nu_t
            for E in dedekind:
                b0 = E & 255
                b1 = (E >> 8) & 255
                b2 = (E >> 16) & 255
                b3 = (E >> 24) & 255
                sum_lo_E = t0_lo[b0] + t1_lo[b1] + t2_lo[b2] + t3_lo[b3]
                sum_hi_Ec = tot_hi - (t0_hi[b0] + t1_hi[b1] + t2_hi[b2] + t3_hi[b3])
                nu_E = t0_nu[b0] + t1_nu[b1] + t2_nu[b2] + t3_nu[b3]
                lhs = (Q_DEN - nu_E) * sum_lo_E
                rhs = nu_E * sum_hi_Ec
                assert lhs >= rhs, f"Class {c} failed Dedekind E={hex(E)}: {lhs} < {rhs}"
                m_val = (lhs - rhs) / (Q_DEN * denom)
                if m_val < min_dom_margin:
                    min_dom_margin = m_val

        # Root block (full 3x3 entry face mask = 511) must activate with probability >= q
        root_c = int(cid[511])
        assert int(R[root_c]) * q_den >= q_num * D
        print(
            f"EXACT PASS [P={P}] {p_num}/{p_den} -> {q_num}/{q_den} | "
            f"root={int(R[root_c])/D:.4f} rm={min_r_margin:.6f} dom_m={min_dom_margin:.6f} "
            f"pe={max_p_err:.2e} me={max_m_err:.2e}",
            file=sys.stderr,
            flush=True,
        )

    print(f"All {len(links)} links verified in {time.perf_counter()-t0:.2f}s.", file=sys.stderr, flush=True)
    return final_ub


def main() -> None:
    cert = json.loads(CERT_JSON)
    ub = verify_certificate(cert)
    # Lower bound: Georgakopoulos & Panagiotis (Combin. Probab. Comput. 32 (2023), 912-955)
    # prove p_c^{site}(Z^3) > 0.2522 = 1261/5000 (via Barequet-Shalah lambda_3 < 9.3835).
    lb = Fraction(1261, 5000)
    assert lb < ub
    print(json.dumps({"interval": [f"{lb.numerator}/{lb.denominator}", f"{ub.numerator}/{ub.denominator}"]}))


if __name__ == "__main__":
    main()
