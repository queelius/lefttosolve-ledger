"""Generate finite evidence for the pentagon degree-five lemma.

The Lean checker independently enumerates the extensions and checks each
8-vertex witness. Only the final Lean theorem is needed for correctness.
"""
from __future__ import annotations

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from textwrap import fill

Rows = tuple[int, ...]


def extend(rows: Rows, mask: int) -> Rows:
    """Add vertex len(rows) adjacent to mask (symmetric representation)."""
    return tuple(row | (((mask >> i) & 1) << len(rows))
                 for i, row in enumerate(rows)) + (mask,)


def tree_order(rows: Rows) -> int | None:
    """The parent contains no tree of size eight, so include the last vertex."""
    n = len(rows)
    for prefix in combinations(range(n - 1), 7):
        mask = sum(1 << j for j in prefix) | (1 << (n - 1))
        if sum((rows[j] & mask).bit_count() for j in (*prefix, n - 1)) != 14:
            continue
        # Grow a connected set one vertex at a time. The edge-count test
        # together with connectivity certifies each new vertex has one parent.
        reached = 1 << (n - 1)
        fringe = rows[n - 1] & mask
        order = n - 1
        while fringe:
            bit = fringe & -fringe
            j = bit.bit_length() - 1
            order = order * 16 + j
            reached |= bit
            fringe = (fringe | (rows[j] & mask)) & ~reached
        if reached == mask:
            return order
    return None


def independent(rows: Rows) -> list[int]:
    result = [0]
    for i, row in enumerate(rows):
        result = [m for s in result for m in
                  ((s,) if s & row else (s, s | (1 << i)))]
    return result


@dataclass(frozen=True)
class Leaf:
    order: int


@dataclass(frozen=True)
class Request:
    vertex: int
    children: tuple[Leaf | Request, ...]


@dataclass
class Counts:
    requests: int = 0
    witnesses: int = 0


def build(rows: Rows, bound: int, stats: dict[int, Counts]) -> Request | Leaf:
    n = len(rows)
    order = tree_order(rows)
    if order is not None:
        stats[n].witnesses += 1
        return Leaf(order)
    if n < 11:
        u = 5
    else:
        # For an exceptional configuration choose a deficient cycle vertex.
        # Use a degree-three vertex twice, or two at distance two in
        # the cycle when all five vertices have degree four.
        degree_three = [i for i in range(5) if (rows[i] & 2047).bit_count() == 3]
        u = degree_three[0] if degree_three else (0 if n == 11 else 2)
    if n > 12 or rows[u].bit_count() >= 5:
        raise ValueError((n, rows, u, bound))
    stats[n].requests += 1
    children = tuple(build(extend(rows, m), m & 31 if u == 5 else 31, stats)
                     for m in independent(rows)
                     if (m >> u) & 1 and
                     (u != 5 or ((m & 31) <= bound and (n != 6 or m & 31))))
    return Request(u, children)


def lean(node: Request | Leaf) -> str:
    if isinstance(node, Leaf):
        return f'.tree 0x{node.order:08x}'
    return f'.ask {node.vertex} [' + ', '.join(map(lean, node.children)) + ']'


def options(heartbeats: int) -> str:
    return ("set_option maxRecDepth 8192 in\n"
            f"set_option maxHeartbeats {heartbeats} in\n")


def render(root: Request) -> str:
    blocks = []
    for i, child in enumerate(root.children):
        code = fill(lean(child), width=101, initial_indent='  ', subsequent_indent='    ')
        blocks.append(options(8_000_000) + f'private def branch{i} : Cert :=\n{code}')
    names = ', '.join('branch' + str(i) for i in range(len(root.children)))
    blocks.append(f'private def evidence : Cert := .ask {root.vertex} [{names}]')
    blocks.append(options(90_000_000) +
                  'private theorem checked : verify 8 start 6 31 evidence = true := by\n'
                  '  decide +kernel')
    return '\n\n'.join(blocks) + '\n'


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--proof', type=Path, help='check inclusion in the supplied Lean source')
    parser.add_argument('--write', type=Path, help='save the regenerated Lean fragment here')
    args = parser.parse_args()
    cycle = tuple((1 << ((j + 1) % 5)) | (1 << ((j - 1) % 5)) for j in range(5))
    stats: dict[int, Counts] = defaultdict(Counts)
    root = build((*cycle, 0), 31, stats)
    if not isinstance(root, Request) or root.vertex != 5:
        raise ValueError('expected a request at label 5')
    fragment = render(root).encode()
    for n, level in sorted(stats.items()):
        print(n, level.requests, level.witnesses)
    if args.write is not None:
        args.write.write_bytes(fragment)
    if args.proof is not None:
        if args.proof.read_bytes().count(fragment) != 1:
            raise ValueError('the certificate fragment does not occur exactly once in the proof')
        print('Verified every generated byte in the Lean source.')


if __name__ == '__main__':
    main()
