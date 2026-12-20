"""End-to-end checks against fractions, a published table and optional OEIS files."""

from __future__ import annotations

import argparse
import itertools
from collections.abc import Iterator
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path

from bobo import Counts, count, exception, select


def harmonic(limit: int) -> Iterator[tuple[int, bool]]:
    """Use only exact sums, with an independent Taylor interval for e."""
    e = sum((Fraction(1, factorial(i)) for i in range(30)), Fraction())
    upper = e + Fraction(1, factorial(29))
    end = 1
    value = Fraction()
    for n in range(2, limit + 1):
        while value <= 1:
            end += 1
            value += Fraction(1, end)
        if end == n * e // 1:
            assert n * upper < end + 1
            assert (2 * n - 1) * upper < 2 * end - 1 or (2 * n - 1) * e > 2 * end - 1
            yield n, (2 * n - 1) * upper < 2 * end - 1
        else:
            assert end + 1 <= n * e
        value -= Fraction(1, n)


def phase_identities(limit: int) -> None:
    """Test the boundary shifts, including a split just beyond the cutoff."""
    e = sum((Fraction(1, factorial(i)) for i in range(30)), Fraction())
    d, beta = (3 - e) / 2, 7 * e - 19
    first = [i * e % 1 for i in range(1, 8)]
    second = [(i * e + beta / 2) % 1 for i in range(-3, 1)]
    for n in itertools.chain(range(1, limit + 1), range(9039, 9050)):
        a = count(n)
        split = count(n + 4).exceptional
        f = (2 * n * d) % 1
        z = 2 * (a.total - a.exceptional) - (2 * n * d // 1)
        u, v = sum(f > r for r in first), sum(f > r for r in second)
        assert 2 * (a.four - split) - beta * n == z + 7 * f - 2 * v
        assert 2 * (a.seven - a.exceptional - (d - beta) * n) == z - 15 * f + 2 * u
        assert beta * n - 2 * (a.eleven + split) == z - 7 * f + 2 * (u - v)


def compare(limit: int) -> None:
    starts = list(harmonic(limit + 11))
    gaps = {
        n: (after - n, rare) for (n, rare), (after, _) in itertools.pairwise(starts)
    }
    tally = {4: 0, 7: 0, 11: 0}
    rare_count = 0
    for n in range(1, limit + 1):
        if n in gaps:
            gap, rare = gaps[n]
            tally[gap] += 1
            rare_count += rare
            assert select(sum(tally.values())) == n
        assert count(n) == Counts(
            sum(tally.values()), rare_count, tally[4], tally[7], tally[11]
        )
    print("direct harmonic starts", limit, "last counts", count(limit))


def table(path: Path) -> Iterator[tuple[int, int]]:
    content = path.read_bytes()
    print(path.name, sha256(content).hexdigest())
    previous = 0
    for j, line in enumerate(content.decode("ascii").splitlines(), 1):
        k, n = map(int, line.split())
        if k != j or n <= previous:
            raise ValueError((k, n))
        previous = n
        yield k, n


def check_files(ordinary: Path, rare: Path) -> None:
    data = list(table(ordinary))
    for i, n in data:
        assert select(i) == n
        assert count(n).total == i and count(n - 1).total == i - 1
    exceptions = list(table(rare))
    for i, n in exceptions:
        assert exception(i) == n
        point, prior = count(n), count(n - 1)
        assert (point.exceptional, prior.exceptional) == (i, i - 1)
        rank = point.total
        assert (select(rank - 1), select(rank), select(rank + 1)) == (n - 4, n, n + 7)
    assert len(data) >= 10000 and len(exceptions) >= 100
    print("A242679", len(data), "A277603", len(exceptions))


def margins() -> None:
    """Exact small cells, then the three resolved squares in the long traversal."""
    for v in range(3, 71, 2):
        b = 2 * ((2718 * v - 1000) // 2000 + 1) + 1
        assert 1000 * v * b >= 2719 * v * v + 400
    e = sum((Fraction(1, factorial(i)) for i in range(30)), Fraction())
    upper = e + Fraction(1, factorial(29))
    c, cap = (e - 1 / e) / 12, (upper - 1 / upper) / 12
    for x in range(14, 262, 8):
        for g in range(1, 17, 2):
            lo, hi = x * (g * g - cap * x), x * (g * g - c * x)
            if (x, g) == (46, 3):
                assert Fraction(-46, 100) < lo < hi < Fraction(-45, 100)
            else:
                assert hi < -1 or lo > 1
    for x, g, bound in [(414, 9, -37), (862, 13, 140), (11278, 47, 152)]:
        assert bound < x * (g * g - cap * x) < x * (g * g - c * x) < bound + 1


def main() -> None:
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, nargs=2, metavar=("A242679", "A277603"))
    args = parser.parse_args()
    margins()
    compare(1100)
    phase_identities(1100)
    published = count(5_000_000)
    assert published == Counts(704298, 2, 69935, 564434, 69929)
    print("Clancy and Kifowit, Table 2", published)
    if args.tables:
        check_files(*args.tables)
    print("A277603(101)", exception(101))


if __name__ == "__main__":
    main()
