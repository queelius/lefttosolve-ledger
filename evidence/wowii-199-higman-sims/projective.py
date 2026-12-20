"""Build and audit the point-hyperplane joins for the robust variant."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

from check import Example, load, require

# 0, 1, X, X+1 in F_2[X]/(X^2+X+1). Addition is XOR.
TIMES = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
Vector = tuple[int, ...]


def orthogonal(a: Vector, b: Vector) -> bool:
    s = 0
    for i, j in zip(a, b, strict=True):
        s ^= TIMES[i][j]
    return s == 0


@dataclass(frozen=True)
class Join:
    dimension: int
    rows: tuple[int, ...]

    @classmethod
    def make(cls, d: int) -> Join:
        require(d >= 3, "vector dimension")
        # Representatives with first nonzero entry equal to one.
        vectors = [
            (0,) * j + (1,) + tail
            for j in range(d)
            for tail in product(range(4), repeat=d - j - 1)
        ]
        rows = tuple(
            sum(1 << i for i, y in enumerate(vectors) if orthogonal(x, y))
            for x in vectors
        )
        return cls(d, rows)

    def audit(self) -> tuple[int, ...]:
        m = (4**self.dimension - 1) // 3
        degree = (m - 1) // 4
        common = (m - 5) // 16
        require(len(self.rows) == m, "order")
        for i, row in enumerate(self.rows):
            require(row.bit_count() == degree, "degree")
            for j in range(i):
                require((row >> j & 1) == (self.rows[j] >> i & 1), "symmetry")
                require((row & self.rows[j]).bit_count() == common, "codegree")
        require(degree - 2 * common == (m + 3) // 8 and (m + 3) % 8 == 0, "local bound")
        return (
            self.dimension,
            m,
            degree,
            common,
            100 * m,
            21 * m + degree,
            22 * m,
            21 * m + degree + 1,
        )


def minimum_paths(b: Example) -> int:
    """Fewest directed pairs of middle labels used in the path count."""
    counts = []
    for i, j in combinations(range(len(b.graph)), 2):
        choices = b.solid[i] & ~(b.graph[j] | (1 << j))
        counts.append(
            sum(
                (b.solid[u] & b.solid[j]).bit_count()
                for u in range(len(b.graph))
                if choices >> u & 1
            )
        )
        # The reverse order can give a different count.
        reverse = b.solid[j] & ~(b.graph[i] | (1 << i))
        counts.append(
            sum(
                (b.solid[u] & b.solid[i]).bit_count()
                for u in range(len(b.graph))
                if reverse >> u & 1
            )
        )
    return min(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", type=int, nargs="*", default=[3, 4, 5])
    args = parser.parse_args()
    base = load(Path(__file__).with_name("certificate.json"))
    paths = minimum_paths(base)
    require(paths >= 56, "insufficient paths")
    print("d,m,r,lambda,n,connectivity,independence,largest_tree,minimum_label_pairs")
    for dim in args.dimensions:
        print(*Join.make(dim).audit(), paths, sep=",")
