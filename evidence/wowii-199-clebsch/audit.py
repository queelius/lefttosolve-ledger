"""Independent graph-level checks of the punctured matching example. Python 3.10+.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import isqrt
from typing import Iterator

Vertex = tuple[int, int]
Graph = tuple[int, ...]


def members(mask: int) -> Iterator[int]:
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def edge(x: Vertex, y: Vertex) -> bool:
    diff = (x[0] ^ y[0]).bit_count()
    return diff == 1 or (diff == 4 and x[1] != y[1])


@dataclass(frozen=True)
class Example:
    vertices: tuple[Vertex, ...]
    graph: Graph

    @classmethod
    def build(cls, m: int) -> "Example":
        v = tuple((i, j) for i in range(16) for j in range(m) if i or j)
        return cls(v, tuple(sum(1 << i for i, y in enumerate(v) if edge(x, y)) for x in v))


def tour(m: int) -> list[Vertex]:
    short = [3, 2, 6, 7, 5, 4, 11, 10, 8, 12, 14, 15, 13, 9, 1]
    long = [3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 8, 0, 1]
    return [(i, 1-j if i == 11 and j < 2 else j)
            for j in range(m) for i in (long if j else short)]


def independence(g: Graph) -> int:
    @lru_cache(None)
    def best(allowed: int) -> int:
        if not allowed:
            return 0
        v = (allowed & -allowed).bit_length() - 1
        rest = allowed ^ (1 << v)
        return max(1 + best(rest & ~g[v]), best(rest))
    answer = best((1 << len(g)) - 1)
    best.cache_clear()
    return answer


def link_count(split: Graph, a: int, b: int, stop: int) -> int:
    """Unit-capacity augmenting paths in the vertex-split network for a,b."""
    source, target = 2*a+1, 2*b
    residual = list(split)
    for value in range(stop):
        queue = [source]
        unseen = ((1 << len(split)) - 1) ^ (1 << source)
        pred = [-1] * len(split)
        for u in queue:
            if (residual[u] >> target) & 1:
                pred[target] = u
                break
            todo = residual[u] & unseen
            unseen ^= todo
            for v in members(todo):
                pred[v] = u
                queue.append(v)
        else:
            return value
        v = target
        while v != source:
            u = pred[v]
            residual[u] ^= 1 << v
            residual[v] |= 1 << u
            v = u
    return stop


def connectivity(g: Graph) -> tuple[int, int]:
    bound = min(map(int.bit_count, g))
    net: list[int] = []
    for u, nbrs in enumerate(g):
        net.extend([1 << (2*u+1), sum(1 << (2*v) for v in members(nbrs))])
    split = tuple(net)
    pairs = 0
    for a, b in combinations(range(len(g)), 2):
        if g[a] & (1 << b):
            continue
        bound = link_count(split, a, b, bound)
        pairs += 1
    return bound, pairs


def check(m: int) -> None:
    example = Example.build(m)
    g = example.graph
    n = len(g)
    assert all(not (mask >> i) & 1 for i, mask in enumerate(g))
    assert all(not (g[i] & g[j]) and (g[j] >> i) & 1 for i in range(n) for j in members(g[i]))
    degree = list(map(int.bit_count, g))
    assert set(degree) == {5*m-2, 5*m-1}
    order = tour(m)
    assert len(order) == n and set(order) == set(example.vertices)
    assert all(edge(a, b) for a, b in zip(order, order[1:] + order[:1]))
    k, pairs = connectivity(g)
    assert k == 5*m-2
    alpha = independence(g)
    assert alpha == 5*m and n > 3*alpha
    prime = n > 1 and all(n % p for p in range(2, isqrt(n)+1))
    if m == 5:
        assert prime
    print(m, n, sum(degree)//2, min(degree), max(degree), alpha, k, pairs,
          len(order), int(prime), sep=",")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    print("m,order,edges,min_degree,max_degree,independence,connectivity,nonedges,tour,prime")
    for size in (5, 6):
        check(size)
