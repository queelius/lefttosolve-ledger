"""Verify large.txt by recovering the floor digits from the high end.

Only the last digits are used as a hint. Rank and membership certify the term.
Requires python-flint 0.9.0. Alexander Richard Towell and Shannon (Codex), 2026.
"""

from __future__ import annotations

import argparse
import re
from dataclasses import dataclass
from hashlib import sha256
from math import isqrt
from pathlib import Path

from flint import fmpz as Z


@dataclass(frozen=True)
class Record:
    power: int
    exceptions: int
    rank_hash: str
    term_hint: int
    term_hash: str


def read(path: Path) -> list[Record]:
    lines = iter(path.read_text(encoding="ascii").splitlines())
    result: list[Record] = []
    fields = r" (\d+) digits, last (\d{1,32}), sha256 ([a-f0-9]{64})"
    for line in lines:
        header = re.fullmatch(r"10\^ (\d+) exceptions (\d+)", line)
        if header is None:
            if not re.fullmatch(r"[a-f0-9]{64}  \w+\.py|Python [0-9.]+", line):
                raise ValueError(line)
            continue
        rank = re.fullmatch("rank" + fields, next(lines))
        term = re.fullmatch("term" + fields, next(lines))
        if rank is None or term is None:
            raise ValueError(line)
        power = int(header[1])
        if not 1 <= power <= 1_000_000 or int(term[1]) != power + 1:
            raise ValueError(power)
        result.append(Record(power, int(header[2]), rank[3], int(term[2]), term[3]))
    if not result:
        raise ValueError(path)
    return result


@dataclass(frozen=True)
class Tree:
    level: int
    q: Z
    prev: Z
    p: Z
    width: Z
    complete: int
    last_column: Z
    last_width: int

    @staticmethod
    def grow(index: Z) -> Tree:
        q, prev, p, r, width = Z(1), Z(0), Z(0), Z(1), Z(1)
        level, complete, last, last_width = 0, 0, Z(1), 0
        while q <= 32 * index:
            if level > 0 and level % 2 == 0 and q <= 22 * index - 1:
                # The strict rational comparison is firstColumn_iff in BBands.
                x = 4 * level + 6
                if level >= 17_000_000:
                    raise ArithmeticError(level)
                cap = isqrt((19586686559 * x - 1) // 100000000000)
                complete += last_width
                last, last_width = q, (cap + 1) // 2
            a = 7 if level == 0 else 4 * level + 6
            q, prev, p, r = a * q + prev, q, a * p + r, p
            width += q
            level += 1
        return Tree(level, q, prev, p, width, complete, last, last_width)

    def rank(self, n: Z) -> tuple[Z, bool, int]:
        """Return full rank, membership, and number of exceptions."""
        gap = 2 * n
        q, prev, width = self.q, self.prev, self.width
        above, parent, long = Z(0), Z(0), True
        parity_sum = 0
        for j in range(self.level - 1, 0, -1):
            a = 4 * j + 6
            width -= q
            q, prev = prev, q - a * prev
            if parent == 0:
                if gap < width:
                    continue
                gap -= width
                left, last = Z(1), a - 1
            else:
                left, last = a * parent + above + 1, a + int(long) - 1
            step = min(int(gap // q), last)
            gap -= step * q
            long = step == last
            above, parent = parent, left + step
            parity_sum += (1 if j % 2 else -1) * int((above + parent) % 2)
        if parent != 2 * n * self.p // self.q or (parent + parity_sum) % 2 != 0:
            raise ArithmeticError(self.level)
        if parent > 0 and 2 * n - gap != 7 * parent + above + 1:
            raise ArithmeticError(self.level)
        regular = (parent + parity_sum) // 2
        g, rem = divmod(2 * n - 1, self.last_column)
        rare = self.complete + min(self.last_width, int((g + 1) // 2))
        special = rem == 0 and g < 2 * self.last_width
        return regular + rare, bool(special or (parent > 0 and gap == 0)), rare


def verify(record: Record) -> None:
    index = Z(10) ** record.power
    tree = Tree.grow(index)
    estimate = index * tree.q // tree.p
    modulus = 10**32
    n = estimate + (record.term_hint - estimate + modulus // 2) % modulus - modulus // 2
    if not 4 * index <= n <= 11 * index:
        raise ArithmeticError(record.power)
    total, _, rare = tree.rank(index)
    if (
        record.exceptions != rare
        or sha256(str(total).encode()).hexdigest() != record.rank_hash
    ):
        raise ArithmeticError(record.power)
    position, member, _ = tree.rank(n)
    if (
        position != index
        or not member
        or sha256(str(n).encode()).hexdigest() != record.term_hash
    ):
        raise ArithmeticError(record.power)
    print(record.power, tree.level, rare, "rank and term verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=1000)
    args = parser.parse_args()
    rows = read(Path(__file__).with_name("large.txt"))
    for row in rows:
        if row.power <= args.through:
            verify(row)
