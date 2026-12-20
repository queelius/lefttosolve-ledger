"""Check the soundness of each forbidden set of arcs without using cut positions."""

from collections.abc import Iterable, Sequence


def check_obstruction(
    sizes: Sequence[int], assigned: Iterable[tuple[int, int]]
) -> None:
    """Require an improved spanning factor or a Hamiltonian path.

    Override the successor on each specified arc tail. If this defines a
    permutation, count the cycles of that permutation from scratch. Otherwise
    we follow the new map from its only possible starting point. Any vertex
    not assigned a new successor keeps its original cycle edge.
    """
    n = sum(sizes)
    dest = list(range(1, n + 1))
    end = 0
    for d in sizes:
        end += d
        dest[end - 1] = end - d
    for u, v in assigned:
        if not 0 <= u < n or not 0 <= v < n or u == v:
            raise ValueError((u, v))
        dest[u] = v

    missing = set(range(n)).difference(dest)
    if len(missing) > 1:
        raise ValueError("Several vertices have no predecessor", sizes, dest)
    if missing:
        vertex = missing.pop()
        visited: set[int] = set()
        for _ in range(n):
            visited.add(vertex)
            vertex = dest[vertex]
        if len(visited) != n:
            raise ValueError("Incomplete spanning path", sizes, dest)
        return

    unused = set(range(n))
    lengths = []
    while unused:
        vertex = next(iter(unused))
        count = 0
        while vertex in unused:
            unused.remove(vertex)
            count += 1
            vertex = dest[vertex]
        lengths.append(count)
    if (len(lengths), sum(k * k for k in lengths)) >= (
        len(sizes),
        sum(k * k for k in sizes),
    ):
        raise ValueError("No improvement of the factor", sizes, dest)
