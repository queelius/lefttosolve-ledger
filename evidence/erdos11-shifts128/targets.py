"""Enumerate distinct prime supports by increasing product (ignoring 2, 3, 5 and 7)."""

import sys
from collections.abc import Iterator
from heapq import heappop, heappush
from math import isqrt, prod

LIMIT = 40000
PRIMES = tuple(
    p for p in range(11, LIMIT, 2) if all(p % q for q in range(3, isqrt(p) + 1, 2))
)


def supports(n: int) -> Iterator[tuple[int, ...]]:
    if not 1 <= n <= len(PRIMES):
        raise ValueError(n)
    # Each increasing index vector is reached by incrementing its coordinates
    # in order from right to left. Every increment increases the product.
    start = tuple(range(n))
    pending = [(prod(PRIMES[:n]), start, n - 1)]
    while pending:
        product, indices, last = heappop(pending)
        yield tuple(PRIMES[i] for i in indices)
        for j in range(last, -1, -1):
            i = indices[j]
            if i + 1 == (indices[j + 1] if j + 1 < n else len(PRIMES)):
                continue
            advanced = indices[:j] + (i + 1,) + indices[j + 1 :]
            heappush(pending, (product // PRIMES[i] * PRIMES[i + 1], advanced, j))


if __name__ == "__main__":
    from itertools import islice

    h, lo, hi = map(int, sys.argv[1:])
    for rank, ps in enumerate(islice(supports(h), lo, hi), lo):
        print(rank, *ps)
