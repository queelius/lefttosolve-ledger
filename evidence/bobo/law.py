"""Exact integer distributions for complete positive fibers in the parity recursion.

Use only the standard library. Alexander Richard Towell with Shannon (Codex), 2026.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import product
from math import exp, pi, sqrt


@dataclass(frozen=True)
class State:
    odd: bool
    long: bool

    def weight(self, j: int, q: int, prev: int) -> int:
        if self.long:
            return (q + prev) // 2
        return (q + (-1) ** (self.odd + j)) // 2


STATES = tuple(State(b, e) for b, e in product((False, True), repeat=2))
Histograms = dict[State, Counter[int]]


def levels(height: int) -> Iterator[tuple[int, Histograms]]:
    """Return the law of the signed sum through each level, without normalization."""
    q, prev = 7, 1
    hist = {s: Counter({int(s.odd): s.weight(1, q, prev)}) for s in STATES}
    yield 1, hist
    for j in range(1, height):
        a = 4 * j + 6
        q, prev = a * q + prev, q
        following: Histograms = {}
        for s in STATES:
            move = (-1) ** j * s.odd
            freq: Counter[int] = Counter()
            for t in STATES:
                mult = (
                    int(t.odd == (s.odd ^ s.long))
                    if t.long
                    else a // 2 - int(not s.long and t.odd == s.odd)
                )
                for z, n in hist[t].items():
                    freq[z + move] += mult * n
            assert freq.total() == s.weight(j + 1, q, prev)
            following[s] = +freq
        hist = following
        yield j + 1, hist


def tails() -> list[tuple[int, int]]:
    """Rational tails, more than sufficient for the small exact checks."""
    p, q = 0, 1
    values = []
    for j in reversed(range(24)):
        p, q = q, (4 * j + 6 if j else 7) * q + p
        values.append((p, q))
    return values[::-1]


def direct(j: int, law: Histograms) -> int:
    """Enumerate a prefix by the interval test and compare every positive fiber."""
    cf = tails()
    p0, q0 = cf[0]
    r = 4 * (4 * j + 6)
    cut = r
    for p, q in reversed(cf[:j]):
        cut = (q * cut + p - 1) // p
    assert cut < q0
    groups: dict[int, Counter[int]] = {}
    regular = 0
    for even in range(2, cut, 2):
        h = even * p0 // q0
        regular += h - (even - 1) * p0 // q0
        # Recover the same integer from the phase only (Section 6 in tilt.md).
        phase = even * p0 % q0
        z = bit = 0
        for step, (p, _) in enumerate(cf):
            digit = -(-phase // p)
            phase = digit * p - phase
            bit ^= digit % 2
            z += (-1) ** step * bit
            if phase == 0 and bit == 0:
                break
        assert z == 2 * regular - h
        pos = h
        for p, q in cf[1:j]:
            pos = pos * p // q
        if pos:
            groups.setdefault(pos, Counter())[2 * regular - h] += 1
    assert set(groups) == set(range(1, r))
    seen = set()
    for pos, freq in groups.items():
        p, q = cf[j]
        h = pos * p // q
        s = State(bool((pos + h) % 2), (pos + 1) * p // q > h)
        seen.add(s)
        upper = 0
        for k, (p, q) in enumerate(cf[j + 1 :], j + 1):
            nxt = h * p // q
            upper += (-1) ** (k + 1) * ((h + nxt) % 2)
            h = nxt
        assert freq == Counter({z + upper: count for z, count in law[s].items()})
    assert seen == set(STATES)
    return len(groups)


def main() -> None:
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checked = 0
    # The scalar recurrence ignores state and has a two-level step.
    # Comparing with both short states catches the sign of that step.
    old = Counter({0: 1})
    current = Counter({0: 3, 1: 4})
    for j, tables in levels(256):
        actual = tables[State(False, False)] + tables[State(True, False)]
        assert current == actual
        nxt = old.copy()
        for z, n in current.items():
            nxt[z] += (2 * j + 3) * n
            nxt[z + (-1) ** j] += (2 * j + 3) * n
        old, current = current, nxt
        if j <= 3:
            checked += direct(j, tables)
        if j in (16, 64, 256):
            error = max(
                abs(freq[z] / freq.total() - sqrt(2 / (pi * j)) * exp(-2 * z * z / j))
                for freq in tables.values()
                for z in range(-j, j + 1)
            )
            print(
                j,
                "largest local error",
                f"{error:.8g}",
                "scaled by j",
                f"{error * j:.8g}",
            )
    print("complete fibers tested directly", checked)


if __name__ == "__main__":
    main()
