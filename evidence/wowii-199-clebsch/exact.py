"""Count maximum induced trees at m=5 from the occupancy upper-bound search.

All count vectors are supplied by clebsch.cpp. The only interactions within
indices occur on eight disjoint complementary joins. For each join, the number
of equal-index pairs determines the induced graph up to a relabeling, allowing
a count by binomial weights. Check connectivity separately for each type.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import comb, prod
import csv
import sys

M = 5
LABELS = 16
CubeVertex = tuple[int, int]
Occupancy = tuple[int, ...]


@dataclass(frozen=True)
class Pair:
    vertices: tuple[CubeVertex, ...]
    ways: int


def choices(label: int, left: int, right: int, punctured: bool) -> list[Pair]:
    # Label zero is on the left. Its missing vertex can never be selected.
    # The chosen indices may be relabeled for the adjacency test.
    sites = M - int(label == 0 and punctured)
    out = []
    for overlap in range(max(0, left + right - M), min(left, right) + 1):
        weight = comb(sites, left) * comb(left, overlap) * comb(M - left, right - overlap)
        if weight:
            xs = tuple((label, i) for i in range(left))
            ys = tuple((label ^ 15, i) for i in range(overlap)) + tuple(
                (label ^ 15, i) for i in range(left, left + right - overlap)
            )
            out.append(Pair(xs + ys, weight))
    return out


def tree(vertices: tuple[CubeVertex, ...]) -> bool:
    # Acyclicity by disjoint-set union, with an explicit component count.
    roots = list(range(len(vertices)))

    def find(i: int) -> int:
        while roots[i] != i:
            i = roots[i]
        return i

    components = len(vertices)
    for i, (u, a) in enumerate(vertices):
        for j in range(i):
            v, b = vertices[j]
            if (u ^ v).bit_count() != 1 and (u ^ v != 15 or a == b):
                continue
            x, y = find(i), find(j)
            if x == y:
                return False
            components -= 1
            roots[x] = y
    return components == 1


def count(row: Occupancy, punctured: bool) -> int:
    pairs = [choices(i, row[i], row[i ^ 15], punctured) for i in range(LABELS // 2)]
    result = 0
    for parts in product(*pairs):
        vertices = tuple(v for p in parts for v in p.vertices)
        if tree(vertices):
            result += prod(p.ways for p in parts)
    return result


def main() -> None:
    unpunctured: Counter[Occupancy] = Counter()
    deleted: Counter[Occupancy] = Counter()
    seen: set[Occupancy] = set()
    for item in csv.reader(sys.stdin):
        row = tuple(map(int, item))
        if len(row) != LABELS or any(x < 0 or x > M for x in row) or sum(row) != 5*M or row in seen:
            raise ValueError(row)
        seen.add(row)
        key = tuple(row.count(i) for i in range(1, M+1))
        unpunctured[key] += count(row, False)
        deleted[key] += count(row, True)
    if not seen:
        raise ValueError("empty enumeration")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("singletons", "pairs", "triples", "quadruples", "full", "before", "after"))
    for key in sorted(unpunctured):
        assert 16 * deleted[key] == 11 * unpunctured[key]
        out.writerow((*key, unpunctured[key], deleted[key]))


if __name__ == "__main__":
    main()
