"""A second finite calculation via integer lattice cells and quadratic residues.

Use the command in near.md to build square_filter before running this file.
Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from bisect import bisect_left
from collections.abc import Iterator
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from math import isqrt
from pathlib import Path

from flint import arb, ctx, fmpq, fmpz

from fraction_chain import Chain, certified, product


def independent_bounds(chain: Chain, depth: int) -> None:
    """Check the prefix directly against the analytic function using Arb."""
    col = product(chain.digits, 0, chain.depth + 1)
    assert col.q > fmpz(10) ** (depth + 2)
    assert abs(col.p * col.s - col.q * col.r) == 1
    with ctx.workprec(2 * col.q.bit_length() + 512):
        c = arb(1).sinh() / 6
        p = arb(fmpq(col.p, col.q))
        q = arb(fmpq(col.p + col.r, col.q + col.s))
        if not (p < c < q or q < c < p):
            raise ArithmeticError("cylinder mismatch")


@dataclass(frozen=True, order=True)
class Column:
    k: int
    multiplier: int

    def coordinates(self) -> tuple[int, int]:
        p, r, q, s = 3, 1, 1, 1
        for j in range(self.k):
            p, r, q, s = (4 * j + 6) * p + r, p, (4 * j + 6) * q + s, q
        return (self.multiplier * q + 1) // 2, (self.multiplier * p - 1) // 2


@dataclass(frozen=True)
class Coefficients:
    index: int
    a: int
    b: int

    def resolve(self, chain: Chain) -> Column | None:
        i = self.index
        assert 0 <= i < chain.depth
        col = product(chain.digits, 0, i + 1)
        x = self.a * col.q + self.b * col.s
        y = self.a * col.p + self.b * col.r
        assert x % 8 == 6 and y % 8 == 1
        if x < 262 or not col.q <= x < chain.digits[i + 1] * col.q + col.s:
            return None
        if y <= 0 or not y.is_square():
            return None
        return Column(int((x - 6) // 4), int(y.sqrt()))


def screen(chain: Chain) -> set[Column]:
    digits = "\n".join(map(str, chain.digits[: chain.depth + 1]))
    executable = Path(__file__).resolve().with_name("square_filter")
    out = subprocess.run(
        [executable],
        input=f"{chain.depth}\n{digits}\n",
        text=True,
        check=True,
        stdout=subprocess.PIPE,
    )
    result: set[Column] = set()
    for line in out.stdout.splitlines():
        values = json.loads(line)
        if (
            not isinstance(values, list)
            or len(values) != 3
            or not all(type(x) is int for x in values)
        ):
            raise ValueError(values)
        col = Coefficients(*values).resolve(chain)
        if col is not None:
            result.add(col)
    return result


class Window(Enum):
    ROOT = "root"
    LOG = "log"
    CRITICAL = "critical"


@dataclass(frozen=True)
class Hit:
    n: int
    m: int
    column: Column | None
    negative: bool
    normalized: float

    def label(self) -> str:
        if self.n.bit_length() <= 200:
            return f"{self.n} {self.m}"
        return str(self.column)


def score(n: int, m: int, col: Column | None, y: arb) -> dict[Window, Hit]:
    ln = arb(n).log()
    radii = {
        Window.ROOT: 1 / arb(n).sqrt(),
        Window.LOG: 1 / ln**2,
        Window.CRITICAL: (ln.log() / ln) ** 2,
    }
    hits: dict[Window, Hit] = {}
    for w, radius in radii.items():
        if abs(y) <= radius:
            if not (y > 0 or y < 0):
                raise ArithmeticError((n, m, w))
            hits[w] = Hit(n, m, col, y < 0, float(abs(y) / radius))
        elif not abs(y) > radius:
            raise ArithmeticError((n, m, w))
    return hits


def initial() -> Iterator[dict[Window, Hit]]:
    # Use exact harmonic sums and walk out from the first crossing.
    h = [Fraction(0)]
    for j in range(1, 4001):
        h.append(h[-1] + Fraction(1, j))
    for n in range(2, 1000):
        cross = bisect_left(h, h[n - 1] + 1)
        assert n <= cross < 4 * n
        for step, first in [(-1, cross - 1), (1, cross)]:
            m = first
            while m >= n:
                assert m <= 4 * n
                t = (h[m] - h[n - 1] - 1) * (n * n)
                hits = score(n, m, None, arb(fmpq(t.numerator, t.denominator)))
                if not hits:
                    break
                yield hits
                m += step


def selected(col: Column) -> dict[Window, Hit]:
    n, m = col.coordinates()
    if n < 1000:
        return {}
    # Direct midpoint enclosure, independent of the digamma evaluation.
    with ctx.workprec(2 * n.bit_length() + 160):
        u, v = arb(2 * m + 1), arb(2 * n - 1)
        y = (
            ((u / v).log() - 1 + (1 / u**2 - 1 / v**2) / 6 + arb(0, 1) / (4 * v**4))
            * n
            * n
        )
        if col.k % 2 == 0:
            c = arb(1).sinh() / 6
            below = col.multiplier**2 < c * (4 * col.k + 6)
            if not (
                (below and y < 0) or (col.multiplier**2 > c * (4 * col.k + 6) and y > 0)
            ):
                raise ArithmeticError(col)
        return score(n, m, col, y)


def main(depth: int) -> None:
    ctx.prec = 192
    chain = certified(depth)
    independent_bounds(chain, depth)
    print("Arb cylinder checked", chain.depth, chain.digest(), flush=True)
    candidates = screen(chain)
    print("resolved at X >= 262", sorted(candidates))
    candidates.update(
        Column(k, g) for k in range(2, 64) for g in range(1, isqrt(4 * k + 6) + 1, 2)
    )
    tables = {w: [] for w in Window}
    for row in initial():
        for w, hit in row.items():
            tables[w].append(hit)
    for col in sorted(candidates):
        for w, hit in selected(col).items():
            tables[w].append(hit)
    for w, hits in tables.items():
        print(w.value, len(hits))
        for h in sorted(hits, key=lambda item: (item.n, item.m)):
            print(h.label(), "-" if h.negative else "+", f"{h.normalized:.12g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=1000)
    main(parser.parse_args().depth)
