"""Reproduce the two outer split trees for the kernel computations at k = 12.

The node counts are diagnostics of this Python search only. The Lean proof
uses the split positions, checking both branches even when one is forced.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Window:
    size: int
    red: int
    gap: int


@dataclass(frozen=True)
class Leaf:
    calls: int

    def data(self) -> list[int]:
        return [self.calls]


@dataclass(frozen=True)
class Branch:
    calls: int
    position: int
    red: Branch | Leaf
    blue: Branch | Leaf

    def data(self) -> list[object]:
        return [self.calls, self.position, self.red.data(), self.blue.data()]


WINDOWS = (Window(131, 61, 3), Window(134, 66, 1))


def simulate(window: Window, limit: int = 9500) -> Leaf | Branch:
    n = window.size
    width = 7
    bits = [1 << (width * i) for i in range(n)]
    points = sum(bits)
    inner = sum(bits[3 * n // 8 : 5 * n // 8])
    mid = sum(bits[n // 3 : 2 * n // 3])
    outer = sum(bits[n // 4 : 3 * n // 4])
    # One block per candidate difference. Valid final positions leave
    # enough space for every term of the progression on their left.
    steps = range(1, (n - 1) // 11 + 1)
    conv = sum(1 << (width * (n * (d - 1) + t * d)) for d in steps for t in range(12))
    patterns = {
        n * (d - 1) + j: sum(bits[j - t * d] for t in range(12))
        for d in steps
        for j in range(11 * d, n)
    }
    flags = sum(1 << (width * i) for i in patterns)
    high = flags << 6
    mask = flags * 127
    thresholds = [high + i * flags for i in range(6)]
    calls = splits = depth = 0

    def solve(
        rev: int, dbl: int, even: int, odd: int, allowed: int, red: int, level: int
    ) -> Leaf | Branch:
        nonlocal calls, depth, splits
        before = calls
        calls += 1
        if calls > 1000000 or level > 55:
            raise OverflowError(window)
        depth = max(depth, level)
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
            remaining & inner or remaining & mid or remaining & outer or remaining
        )
        bp = candidates & -candidates
        if not bp or bp & red or not bp & allowed:
            raise ArithmeticError(level)
        i = (bp.bit_length() - 1) // width
        # A new red point rules out a third point completing a red triple.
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
            # The omitted branch is an immediate contradiction.
            right = Leaf(1)
        size = calls - before
        return Leaf(size) if size <= limit else Branch(size, i, left, right)

    k = window.red
    b = bits[k // 2]
    root = solve(
        bits[n - 1 - k],
        bits[k] ** 2,
        0 if k % 2 else b,
        b if k % 2 else 0,
        points ^ sum(bits[k + 1 : k + window.gap + 1]),
        bits[k],
        0,
    )
    print(n, calls, splits, depth, flush=True)
    return root


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dest", type=Path)
    args = p.parse_args()
    args.dest.mkdir()
    for case in WINDOWS:
        tree = simulate(case)
        path = args.dest / f"{case.size}.json"
        with path.open("x", encoding="utf-8") as file:
            print(json.dumps(tree.data(), separators=(",", ":")), file=file)
