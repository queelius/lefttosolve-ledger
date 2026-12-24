"""Generate a compact kernel-search proof for Green14.W_3_10 (W(3,10) = 97).

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
Adapts the packed-convolution kernel search and outer-fork memory splitter of
ledger/tools/greedy_green.py, split_green.py, and branch_green.py
(Shannon, Codex GPT-6, Apache-2.0) to k = 10, n = 97.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from greedy_green import Case, render as render_single


@dataclass(frozen=True)
class Leaf:
    calls: int


@dataclass(frozen=True)
class Fork:
    calls: int
    point: int
    red: Tree
    blue: Tree


Tree = Leaf | Fork


def simulate_direct(n: int, k: int, limit: int = 6000) -> tuple[Tree, int, int, int]:
    width = 7
    bits = [1 << (width * i) for i in range(n)]
    points = sum(bits)
    inner = sum(bits[3 * n // 8 : 5 * n // 8])
    mid = sum(bits[n // 3 : 2 * n // 3])
    outer = sum(bits[n // 4 : 3 * n // 4])
    steps = range(1, (n - 1) // (k - 1) + 1)
    conv = sum(1 << (width * (n * (d - 1) + t * d)) for d in steps for t in range(k))
    patterns = {
        n * (d - 1) + j: sum(bits[j - t * d] for t in range(k))
        for d in steps
        for j in range((k - 1) * d, n)
    }
    flags = sum(1 << (width * i) for i in patterns)
    high = flags << 6
    mask = flags * 127
    thresholds = [high + i * flags for i in range(6)]
    calls = splits = depth = 0

    def solve(
        rev: int, dbl: int, even: int, odd: int, allowed: int, red: int, level: int
    ) -> Tree:
        nonlocal calls, depth, splits
        before = calls
        calls += 1
        if calls > 2_000_000 or level > 50:
            raise OverflowError((calls, level))
        if level > depth:
            depth = level
        votes = ((allowed + red * 5) * conv) & mask
        remaining = allowed ^ red
        forced = False
        for j, threshold in enumerate(thresholds):
            lows = (threshold - votes) & high
            if lows:
                slot = (lows & -lows).bit_length() // width - 1
                remaining = patterns[slot] & allowed
                if not remaining:
                    return Leaf(1)
                forced = j == 1
                break
        candidates = (
            (remaining & inner)
            or (remaining & mid)
            or (remaining & outer)
            or remaining
        )
        bp = candidates & -candidates
        if not bp or (bp & red) or not (bp & allowed):
            raise ArithmeticError(level)
        i = (bp.bit_length() - 1) // width
        bad = (
            ((rev << (2 * width * i)) >> (width * (n - 1)))
            | (dbl >> (width * i))
            | ((odd if i % 2 else even) << (width * ((i + 1) // 2)))
        )
        if bad & red:
            raise ArithmeticError(i)
        bit = bits[i // 2]
        left = solve(
            rev | bits[n - 1 - i],
            dbl | (bp * bp),
            even | (0 if i % 2 else bit),
            odd | (bit if i % 2 else 0),
            allowed & ~bad,
            red | bp,
            level + 1,
        )
        if not forced:
            splits += 1
            right = solve(rev, dbl, even, odd, allowed ^ bp, red, level + 1)
        else:
            right = Leaf(1)
        size = calls - before
        return Leaf(size) if size <= limit else Fork(size, i, left, right)

    root = solve(0, 0, 0, 0, points, 0, 0)
    return root, calls, splits, depth


def count_leaves(t: Tree) -> int:
    if isinstance(t, Leaf):
        return 1
    return count_leaves(t.red) + count_leaves(t.blue)


def max_leaf(t: Tree) -> int:
    if isinstance(t, Leaf):
        return t.calls
    return max(max_leaf(t.red), max_leaf(t.blue))


def central_choose(n: int, k: int) -> str:
    slots = n * ((n - 1) // (k - 1))

    def band(a: int, b: int) -> str:
        return hex(sum(1 << (7 * i) for i in range(a, b)))

    return f"""-- When several choices survive, prefer successively wider central bands.
private def choose (s : State) (slot rest : Nat) : Nat :=
  let a := bif Nat.ble slot {slots - 1} then rest else Nat.xor s.1.2 s.2
  let x := Nat.land a {band(3 * n // 8, 5 * n // 8)}
  let y := Nat.land a {band(n // 3, 2 * n // 3)}
  let z := Nat.land a {band(n // 4, 3 * n // 4)}
  pointIndex (bif !(Nat.beq x 0) then x else
    bif !(Nat.beq y 0) then y else
    bif !(Nat.beq z 0) then z else a)

"""


FORK = """private theorem fork {s : State} (p : Nat)
    (a : Closed (leftStep s p)) (b : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact a R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact b R bound hn hit hs (erase_safe ha hp)

-- Each leaf runs the remaining search in the kernel to bound peak memory.
"""


def render_term(t: Tree, fuel: int, depth: int = 1) -> str:
    if isinstance(t, Leaf):
        return f"visit_sound {fuel} _ (by decide +kernel)"
    indent = "\n" + "  " * (depth + 1)
    left = render_term(t.red, fuel, depth + 1)
    right = render_term(t.blue, fuel, depth + 1)
    return f"fork {t.point}" + indent + f"({left})" + indent + f"({right})"


def build(template: Path, limit: int = 6000, fuel: int = 48) -> tuple[str, dict]:
    k, n = 10, 97
    red_witness = 0x4033030805008406609080
    credit = "#4315 (@drobison00)"
    s = render_single(template, Case(k, n, red_witness, credit, 5))

    # Accurate attribution & description
    s = s.replace(
        "Alexander Richard Towell (@queelius), with Shannon (Codex, GPT-6).",
        "Alexander Richard Towell (@queelius), with Shannon (Antigravity), adapting\n"
        "the packed-convolution search and outer-fork splitting of Shannon (Codex, GPT-6)\n"
        "in #325195 and #326086-#326105.",
    )
    s = s.replace(
        "This search needs no external decisions or stored refutation.",
        "Only the outer splits are written out to bound peak kernel memory.",
    )

    # Replace choose with central-band choose
    lo = s.index("-- Prefer an unset")
    hi = s.index("private def visit :", lo)
    s = s[:lo] + central_choose(n, k) + s[hi:]

    # Speed up kernel arithmetic in suggest
    s = s.replace("(a + 5 * red)", "(Nat.add a (Nat.mul 5 red))")
    s = s.replace("(high + 1 * slots)", "(Nat.add high slots)")
    for i in range(2, 6):
        s = s.replace(f"(high + {i} * slots)", f"(Nat.add high (Nat.mul {i} slots))")

    # Generate outer-fork tree and replace complete
    tree, calls, splits, depth = simulate_direct(n, k, limit=limit)
    lo = s.index("set_option maxHeartbeats 1600000 in")
    hi = s.index("private def Mono (", lo)
    complete_block = (
        FORK
        + "\nset_option maxHeartbeats 32000000 in\n"
        + "set_option maxRecDepth 4096 in\n"
        + "private theorem complete : Closed initial :=\n"
        + f"  {render_term(tree, fuel)}\n\n"
    )
    s = s[:lo] + complete_block + s[hi:]

    assert '"' not in s, "Double quote found in output!"
    meta = {
        "calls": calls,
        "splits": splits,
        "depth": depth,
        "leaves": count_leaves(tree),
        "max_leaf": max_leaf(tree),
        "bytes": len(s.encode()),
        "lines": s.count("\n"),
        "sha256": sha256(s.encode()).hexdigest(),
    }
    return s, meta


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("template", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--limit", type=int, default=6000)
    ap.add_argument("--fuel", type=int, default=48)
    args = ap.parse_args()
    src, meta = build(args.template, limit=args.limit, fuel=args.fuel)
    args.output.write_text(src, encoding="utf-8")
    print("Generated:", args.output, meta)
