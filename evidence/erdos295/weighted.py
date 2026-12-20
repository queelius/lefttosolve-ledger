"""Exact enclosures for the prime-divisor subtraction in weighted.md.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6).
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from margin import Interval, log_budget, primitive


@dataclass(frozen=True)
class Range:
    t: Q
    divisor: Q

    def lower_saving(self, pieces: int = 16) -> tuple[Interval, Interval]:
        t = self.t
        beta = 1 - t + Q(1, 10**6)
        original = log_budget(t, beta, self.divisor)
        B = 4 * t - 1
        lo, cut, hi = 2 * B / 3, 9 * t / 8, (7 * t - 1) / 4
        assert lo < cut < hi
        for u in [lo, hi]:
            a, b = 3 * (u - t), B - u
            assert b / 2 < a <= b <= u / 2
            assert u < 4 * a and u - 2 * a < b
        assert pieces > 0

        # Only monotone multipliers are bounded on each panel.
        # The logarithmic factors themselves are integrated exactly.
        def full(u: Q) -> Interval:
            return primitive(B - u).scale(-1) - primitive(3 * u - 3 * t).scale(Q(1, 3))

        def small(u: Q) -> Interval:
            return primitive(6 * t - 5 * u).scale(Q(-1, 5)) - primitive(
                3 * u - 3 * t
            ).scale(Q(1, 3))

        def correction(u: Q) -> Interval:
            return primitive(3 * t - 2 * u).scale(Q(-1, 2)) - primitive(
                6 * u - 6 * t
            ).scale(Q(1, 6))

        main = Interval.exact(Q(0))
        penalty = correction(lo) - correction(cut)
        for i in range(pieces):
            u = lo + (hi - lo) * i / pieces
            v = lo + (hi - lo) * (i + 1) / pieces
            main += (full(v) - full(u)).scale(2 * u / (B - u))
            u = lo + (cut - lo) * i / pieces
            v = lo + (cut - lo) * (i + 1) / pieces
            penalty += (small(v) - small(u)).scale(2 * v / (B - v) - 1)
        saving = (main + original.semiprimes).scale(Q(1, 2)) - penalty.scale(Q(1, 6))
        return original.raw, saving


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for case in [Range(Q(107, 250), Q(131, 416)), Range(Q(2139, 5000), Q(293, 940))]:
        raw, saving = case.lower_saving()
        assert (raw - saving).hi < Q(99995, 100000)
        print("theta", case.t, "divisor exponent", case.divisor)
        print("before", raw.digits())
        print("saving bound", saving.digits())
        print("budget bound", (raw - saving).digits())
