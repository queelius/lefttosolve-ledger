"""Find additional obstructions for a candidate closed adjacency matrix."""

from __future__ import annotations

from collections.abc import Iterator
from itertools import pairwise

from factor import Encoding, Rows, Type, indices


def transpose(rows: Rows) -> Rows:
    return tuple(
        sum(1 << i for i, m in enumerate(rows) if (m >> j) & 1)
        for j in range(len(rows))
    )


def failed_hall(rows: Rows) -> Iterator[tuple[bool, Type]]:
    for flip, masks in ((False, rows), (True, transpose(rows))):
        for group in range(1 << len(rows)):
            size = group.bit_count()
            if size < 2:
                continue
            seen = twice = 0
            for i in indices(group):
                twice |= seen & masks[i]
                seen |= masks[i]
            if twice.bit_count() < size:
                yield flip, tuple(indices(group))


def routes(rows: Rows, bound: int = 300) -> Iterator[Type]:
    n = len(rows)
    full = (1 << n) - 1
    seen = set()
    emitted = 0

    def visit(prefix: Type, remaining: int) -> Iterator[Type]:
        nonlocal emitted
        if not remaining:
            emitted += 1
            yield prefix
            return
        if emitted >= bound:
            return
        state = prefix[-1], remaining
        if state in seen:
            return
        before = emitted
        for y in indices(rows[prefix[-1]] & remaining):
            yield from visit(prefix + (y,), remaining ^ (1 << y))
        if before == emitted:
            seen.add(state)

    for x in range(n):
        yield from visit((x,), full ^ (1 << x))


def strengthen(cnf: Encoding, rows: Rows) -> bool:
    initial = len(cnf.clauses)
    misses = sorted(failed_hall(rows), key=lambda v: (len(v[1]), v))
    for flip, group in misses[:40]:
        cnf.hall(group, flip)
    for path in routes(rows):
        if set(path) != set(cnf.vertices) or len(path) != cnf.n:
            raise ValueError(path)
        cnf.forbid(pairwise(path))
    return len(cnf.clauses) > initial
