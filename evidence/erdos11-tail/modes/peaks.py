"""Certify alternating test integrals for the representation fraction."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
import csv
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, lcm, prod
from pathlib import Path

UNIT = 10**9
RATIO = 10**12
SHIFT = 28
SCALE = 1 << 35
WINDOW = 10**8
OUTPUT = 10**6
HEIGHT = 10**3


class Invalid(ArithmeticError):
    """A bound or a required identity failed."""


def need(test: bool) -> None:
    if not test:
        raise Invalid


def up(x: F) -> int:
    return -(-x.numerator // x.denominator)


def root(x: F) -> F:
    return F(isqrt(up(x * RATIO**2)) + 1, RATIO)


def primes(limit: int) -> tuple[int, ...]:
    return tuple(
        n
        for n in range(3, limit + 1, 2)
        if all(n % p for p in range(3, isqrt(n) + 1, 2))
    )


@cache
def order(p: int) -> int:
    t = 1
    for d in range(1, p * p):
        t = t * 2 % (p * p)
        if t == 1:
            return d
    raise Invalid


def survival(family: Iterable[int], count: int = 1) -> F:
    return prod((1 - F(count, p * p) for p in family), start=F(1))


@cache
def second(family: tuple[int, ...], depth: int) -> F:
    """Truncate the positive divisor sum after depth distinct primes."""
    return survival(family, 2) * sum(
        F(1, lcm(*(order(p) for p in subset)) * prod(p * p - 2 for p in subset))
        for j in range(depth + 1)
        for subset in combinations(family, j)
    )


@dataclass(frozen=True)
class Inputs:
    mean: F
    pair: F
    second: F

    @classmethod
    def read(cls, path: Path) -> Inputs:
        with path.open(newline="") as stream:
            records = csv.reader(stream)
            next(records)
            fields = {
                key: (F(int(a), 10**18), F(int(b), 10**18)) for key, a, b in records
            }
        mean, top = fields["mean"]
        need(mean > 0 and top - mean == F(1, 10**18))
        return cls(mean, fields["C"][0], fields["EZ2"][1])


class Region(str, Enum):
    ALL = "all"
    HIGH = "high"


@dataclass(frozen=True)
class Case:
    region: Region
    limit: int
    core: tuple[int, ...]
    grid: int
    group: int
    sigma: int
    delta: F
    windows: tuple[tuple[int, int], ...]

    @property
    def fixed(self) -> tuple[int, ...]:
        return (3, 5, 7) if self.region is Region.HIGH else ()

    @property
    def weight(self) -> F:
        return prod((1 - F(order(p), p * p) for p in self.fixed), start=F(1))

    @property
    def period(self) -> int:
        return lcm(*(order(p) for p in self.core))

    @property
    def size(self) -> int:
        return prod(p * p for p in self.core)

    @property
    def mesh(self) -> int:
        need(self.grid % self.group == 0 and self.group % 2 == 1)
        return self.grid // self.group

    @property
    def extras(self) -> tuple[int, ...]:
        return tuple(p for p in primes(self.limit) if p not in self.core + self.fixed)

    def constants(self, data: Inputs) -> tuple[int, int]:
        all_primes = primes(self.limit)
        extra = self.extras
        selected = self.core + self.fixed
        need(sorted(selected + extra) == list(all_primes))
        need(survival(selected) > F(1, 2))
        need(sum(F(1, order(p)) for p in extra) < F(1, 10))
        alpha = data.mean / survival(selected)
        beta = alpha * (1 + sum(F(1, p * p - 1) for p in extra))
        need(0 < alpha < beta < 1)
        # Sizes for fixed-width integer arithmetic in grid.cpp.
        need(self.size < 2**64 and self.size * SCALE < 2**128)
        need(SCALE * (1 << SHIFT) < 2**64)
        need(self.period * 2 ** len(self.core) < 2**63)
        need(
            UNIT
            * self.limit**2
            * self.period
            * max(map(order, extra))
            * (1 << (SHIFT // 2))
            < 2**128
        )
        need(UNIT * self.limit**2 * self.grid * self.period < 2**128)
        need(self.limit**2 * (1 << SHIFT) < 2**64)
        need(max(2 * self.grid, 2 * self.limit**2) < 2**31)
        # Omitted interactions, independent rounding, and final coordinate errors.
        cross = sum(
            F(1, p * p * q * q * lcm(order(p), order(q)))
            for p, q in combinations(extra, 2)
        )
        cross *= prod(1 + F(1, p * p) for p in extra)
        rounding = F(len(extra), 4 * self.grid**2)
        bias = F(self.group, 2 * self.grid) + F(2, UNIT)
        need((root(cross + rounding) + bias) * self.mesh < self.delta)
        # Tail variance. In the high case use the same unconditional arithmetic
        # bound on the tail and apply it to a different surviving set.
        a = data.mean / survival(all_primes)
        c = data.pair / survival(all_primes, 2)
        v = data.second / second(all_primes, 3) - c
        g = a * a - c
        need(v > 0 and g > 0)
        maximum = v - g if v >= 2 * g else v * v / (4 * g)
        need(maximum * self.mesh**2 < self.sigma**2)
        return int(alpha * UNIT), int(beta * UNIT)

    def header(self, data: Inputs) -> str:
        alpha, beta = self.constants(data)
        start = 11 if self.fixed else 3
        labels = ",".join(map(str, self.core))
        return f"""constexpr int cap = {self.limit};
constexpr int grid = {self.grid};
constexpr int bin = {self.group};
constexpr int n = {len(self.core)};
constexpr int count_extra = {len(self.extras)};
constexpr int start = {start};
constexpr std::array<int,n> special{{{labels}}};
constexpr I period = {self.period}LL;
constexpr U total = {self.size}ULL;
constexpr U unit = {UNIT};
constexpr U alpha = {alpha};
constexpr U beta = {beta};
constexpr int shift = {SHIFT};
constexpr U scale = {SCALE}ULL;
"""

    def audit_core(self, path: Path) -> None:
        with path.open(newline="") as stream:
            records = csv.reader(stream)
            need(tuple(map(int, next(records))) == (self.period, self.size))
            values = [tuple(map(int, item)) for item in records]
        need(all(0 < x <= self.period and w > 0 for x, w in values))
        need(len(values) == len({x for x, _ in values}))
        need(sum(w for _, w in values) == self.size)
        need(
            sum(x * w for x, w in values)
            == self.period * self.size * survival(self.core)
        )
        need(
            sum(x * x * w for x, w in values)
            == second(self.core, len(self.core)) * self.size * self.period**2
        )


CASES = (
    Case(
        Region.ALL,
        151,
        (3, 5, 7, 11, 13, 17, 19, 23, 31),
        500000,
        5,
        18,
        F(3, 2),
        (
            (71600, 340),
            (72300, 330),
            (73300, 440),
            (74400, 520),
            (75900, 460),
            (76850, 340),
            (77550, 340),
            (79400, 650),
            (80800, 650),
            (84200, 1500),
            (87700, 650),
            (90100, 1050),
            (92200, 700),
            (94400, 1050),
        ),
    ),
    Case(
        Region.HIGH,
        419,
        (11, 13, 17, 19, 23, 29, 31),
        3000000,
        3,
        70,
        F(5),
        (
            (964150, 800),
            (965940, 800),
            (968100, 800),
            (973220, 760),
            (974860, 810),
        ),
    ),
)


@dataclass(frozen=True)
class Grid:
    case: Case
    weights: tuple[tuple[int, int], ...]
    missing: int

    @classmethod
    def read(cls, case: Case, path: Path) -> Grid:
        with path.open(newline="") as stream:
            table = csv.reader(stream)
            next(table)
            weights = tuple((int(x), int(w)) for x, w in table)
        need(all(0 < x <= case.mesh and w > 0 for x, w in weights))
        need(len(weights) == len({x for x, _ in weights}))
        missing = case.size * SCALE - sum(w for _, w in weights)
        need(0 <= missing and missing * 40000 < case.size * SCALE)
        return cls(case, weights, missing)

    def audit_moments(self, data: Inputs) -> None:
        # Compute E[Y^2] by orthogonality of the single-prime corrections,
        # using only lcms, with no enumeration of phase patterns.
        s = self.case
        mass = s.size * SCALE

        def conditional_second(family: tuple[int, ...]) -> F:
            return (
                second(family, len(family))
                * (data.mean / survival(s.fixed + family)) ** 2
            )

        core = conditional_second(s.core)
        y2 = core + sum(conditional_second((*s.core, p)) - core for p in s.extras)
        for j, exact in ((1, data.mean / survival(s.fixed)), (2, y2)):
            obs = F(sum(x**j * w for x, w in self.weights), mass * s.mesh**j)
            allowance = j * (F(s.group, 2 * s.grid) + F(2, UNIT)) + F(1, 10**14)
            if j == 2:
                allowance += F(len(s.extras), 4 * s.grid**2)
            need(obs - allowance <= exact <= obs + F(self.missing, mass) + allowance)

    def average(self, center: int, radius: int) -> tuple[int, int]:
        """Return outward endpoints, in thousandths of one density unit."""
        s = self.case
        sigma = s.sigma
        delta = s.delta
        mass = s.size * SCALE
        low = 0
        high = self.missing * RATIO
        lower_cost = self.missing * radius**2
        upper_cost = self.missing * RATIO**2
        for x, w in self.weights:
            distance2 = (x - center) ** 2
            a = radius**2 - distance2 - sigma**2
            if a > 0:
                low += a * w
                lower_cost += distance2 * w
            radicand = a * a + 4 * radius**2 * sigma**2
            u = min(
                RATIO,
                (a * RATIO + isqrt(radicand * RATIO**2) + 2 * radius**2)
                // (2 * radius**2),
            )
            need(0 <= u <= RATIO)
            high += u * w
            # Bound (radius times half the absolute slope of the majorant)^2.
            squared = (radius**2 * distance2 * u**2 + radicand - 1) // radicand
            upper_cost += min(RATIO**2, squared) * w
        norm = F(3 * s.mesh * HEIGHT, 4 * radius) * s.weight
        lower = F(low, mass * radius**2)
        lower -= (
            2 * delta * root(F(lower_cost, mass)) / radius**2 + delta**2 / radius**2
        )
        upper = F(high, mass * RATIO)
        upper += 2 * delta * root(
            F(upper_cost, mass * RATIO**2)
        ) / radius + delta**2 / (2 * radius * sigma)
        return max(0, int(lower * norm)), up(upper * norm)


@dataclass(frozen=True)
class Interval:
    left: int
    right: int
    lower: int
    upper: int


def evaluate(work: Path, data: Inputs) -> tuple[Interval, ...]:
    rows = []
    previous = 0
    for case in CASES:
        folder = work / case.region.value
        need((folder / "parameters.hpp").read_text() == case.header(data))
        case.audit_core(folder / "core.csv")
        grid = Grid.read(case, folder / "lower.csv")
        grid.audit_moments(data)
        need(OUTPUT % case.mesh == 0)
        for center, radius in case.windows:
            left = (center - radius) * (OUTPUT // case.mesh)
            right = (center + radius) * (OUTPUT // case.mesh)
            need(previous < left < right < OUTPUT)
            if case.fixed:
                need(F(left, OUTPUT) > F(20, 21) + F(1, WINDOW))
            previous = right
            low, high = grid.average(center, radius)
            need(0 <= low <= high <= 15 * HEIGHT)
            # Bound the additional quadratic term for finite windows.
            h = F(radius, case.mesh)
            sigma = F(case.sigma, case.mesh)
            variance = F(2, WINDOW * isqrt(WINDOW))
            need(3 * variance / (4 * h**3) < F(4, 1000))
            need(3 * variance / (8 * h**2 * sigma) < F(19, 1000))
            need(3 / (2 * h * WINDOW) < F(2, 100000))
            rows.append(Interval(left, right, low, high))
    need(len(rows) == 19 and (43**7) * WINDOW**2 > 5**7 * 2**5 * 1000**7)
    for i, row in enumerate(rows):
        if i % 2 == 0:
            for neighbor in (i - 1, i + 1):
                upper = rows[neighbor].upper if 0 <= neighbor < len(rows) else 0
                need(row.lower > upper + 25)
    return tuple(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument(
        "--moments",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "variance/moments.csv",
    )
    parser.add_argument("--prepare", action="store_true")
    args = parser.parse_args()
    data = Inputs.read(args.moments)
    if args.prepare:
        for case in CASES:
            target = args.work / case.region.value
            target.mkdir(parents=True, exist_ok=True)
            (target / "parameters.hpp").write_text(case.header(data))
        return
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("left_x1e6", "right_x1e6", "lower_x1000", "upper_x1000"))
    for row in evaluate(args.work, data):
        out.writerow((row.left, row.right, row.lower, row.upper))


if __name__ == "__main__":
    main()
