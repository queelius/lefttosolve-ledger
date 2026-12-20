"""Small correctness checks for the publicly replayable finite argument."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from audit import check_obstruction
from factor import Encoding
from gaps import gaps
from replay import DigestMismatch, IncompleteCoverage, generate, load_cases


def propagate(encoding: Encoding, arcs: set[tuple[int, int]]) -> bool:
    """Unit propagation with every matrix entry fixed to a given value."""
    n = encoding.n
    true = {
        encoding.var(i, j) * (1 if (i, j) in arcs else -1)
        for i in range(n)
        for j in range(n)
    }
    while True:
        old = len(true)
        for clause in encoding.clauses:
            if any(lit in true for lit in clause):
                continue
            free = [lit for lit in clause if -lit not in true]
            if not free:
                return False
            if len(free) == 1:
                true.add(free[0])
        if len(true) == old:
            return True


def forced(g: Encoding) -> set[tuple[int, int]]:
    return {(i, j) for i in g.vertices for j in (i, g.succ[i])}


class ReplayTests(TestCase):
    def test_coverage_and_hash(self) -> None:
        file = Path(__file__).with_name("cases.jsonl")
        (row,) = load_cases(file, 6)
        with TemporaryDirectory() as directory:
            f = Path(directory) / "copy"
            lines = file.read_text().splitlines()
            f.write_text("\n".join(lines[1:]))
            with self.assertRaises(IncompleteCoverage):
                load_cases(f, 7)
            f.write_text("\n".join([lines[0], *lines]))
            with self.assertRaises(IncompleteCoverage):
                load_cases(f, 7)
            generate(row, f)
            with self.assertRaises(DigestMismatch):
                generate(replace(row, formula="0" * 64), f)

    def test_obstruction_requires_all_blocks_or_better_permutation(self) -> None:
        sizes = (2, 2, 2)
        check_obstruction(sizes, [(0, 3), (2, 5)])
        check_obstruction(sizes, [(0, 3), (2, 1)])
        with self.assertRaises(ValueError):
            check_obstruction(sizes, [(0, 3)])
        with self.assertRaises(ValueError):
            check_obstruction(sizes, [(0, 1), (2, 3)])

    def test_hall_threshold_in_both_directions(self) -> None:
        # Every column has one forced neighbor in the selected group.
        # Vary the set of columns with a second hit over all 256 possibilities.
        group = (0, 2, 4, 6)
        for compact in False, True:
            for flip in False, True:
                g = Encoding((2, 2, 2, 2), compact)
                g.hall(group, flip)
                for mask in range(256):
                    arcs = forced(g)
                    for j in g.vertices:
                        if mask >> j & 1:
                            i = (j // 2 * 2 + 2) % 8
                            arcs.add((j, i) if flip else (i, j))
                    self.assertEqual(propagate(g, arcs), mask.bit_count() >= len(group))

    def test_gap_order_keeps_two_directions_at_one_position(self) -> None:
        # A gap with a contact in both directions can outrank a gap with
        # three incoming contacts. The symmetry reduction must retain it.
        g = Encoding((2, 2, 4), True)
        gaps(g)
        arcs = forced(g) | {(0, 5), (4, 0), (0, 6), (2, 6), (1, 6)}
        self.assertTrue(propagate(g, arcs))
        swap = {0: 1, 1: 0}
        moved = {(swap.get(i, i), swap.get(j, j)) for i, j in arcs}
        self.assertFalse(propagate(g, moved))
