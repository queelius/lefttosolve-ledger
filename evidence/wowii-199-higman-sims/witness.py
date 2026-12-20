"""Verify the examples directly from ordinary edge lists of the expanded graphs."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
from pathlib import Path

from check import Example, load, require


def verify(example: Example, m: int) -> tuple[int, ...]:
    require(m >= 3, "fiber size")
    n = 100 * m
    k = 21 * m + 1
    adj = [set() for _ in range(n)]
    for x, y in example.edges(m):
        require(0 <= x < y < n and y not in adj[x], "edge list")
        adj[x].add(y)
        adj[y].add(x)
    require(all(len(row) == k for row in adj), "degree")
    require(
        all(adj[u].isdisjoint(adj[v]) for u in range(n) for v in adj[u] if u < v),
        "triangle",
    )
    tour = example.tour(m)
    require(
        len(tour) == n
        and set(tour) == set(range(n))
        and all(tour[i - 1] in adj[u] for i, u in enumerate(tour)),
        "Hamiltonian cycle",
    )
    ind = set(range(m, 23 * m))
    require(all(adj[u].isdisjoint(ind) for u in ind), "independent set")
    star = {0} | adj[0]
    require(len(star) == k + 1 and all(len(star & adj[v]) == 1 for v in adj[0]), "star")
    # Labels 30,33,49,63,91 are the five hexads containing points 1 and 2.
    tree = {m} | {i * m for i in (30, 33, 49, 63, 91)} | set(range(3 * m, 23 * m))
    size = len(tree)
    require(size == 20 * m + 6, "tree size")
    reached: set[int] = set()
    stack = [m]
    twice = 0
    while stack:
        x = stack.pop()
        if x in reached:
            continue
        reached.add(x)
        neighborhood = adj[x] & tree
        twice += len(neighborhood)
        stack.extend(neighborhood - reached)
    require(reached == tree and twice == 2 * (size - 1), "induced tree")
    return (
        m,
        n,
        n * k // 2,
        k,
        len(ind),
        len(star),
        size,
        twice // 2,
        len(reached),
        len(tour),
    )


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("sizes", nargs="*", type=int, default=[3, 4, 5, 7])
    model = load(Path(__file__).with_name("certificate.json"))
    print("m,n,edges,degree,independent,star,second_tree,induced_edges,reached,tour")
    for parameter in args.parse_args().sizes:
        print(*verify(model, parameter), sep=",")
