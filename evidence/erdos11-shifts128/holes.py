"""Assign fourteen distinct small primes and test the remaining exponents separately."""

from __future__ import annotations

import argparse
import json
import subprocess
import time
from dataclasses import asdict, dataclass
from itertools import combinations, islice, pairwise, product
from math import prod
from pathlib import Path
from typing import TextIO

from targets import PRIMES, supports

MASK = 2**64 - 1
MAX_N = 2**128 - 1
FROZEN = (2, 3, 5, 7)
PERIODS = (6, 20, 21)
Triple = tuple[int, int, int]


@dataclass(frozen=True)
class Trial:
    index: int
    starts: Triple
    tail: tuple[int, ...]


@dataclass(frozen=True)
class Hit:
    index: int
    counts: tuple[int, ...]
    least: str | None
    n: str | None
    divisors: tuple[int, ...]


def pair(x: int) -> tuple[int, int]:
    return (x >> 64) & MASK, x & MASK


def weights(ps: tuple[int, ...], limit: int, stream: TextIO):
    if len(ps) != 14 or len(set(ps)) != 14 or tuple(sorted(ps)) != ps:
        raise ValueError(ps)
    extras = tuple(p for p in PRIMES if ps[-1] < p < limit)
    primes = FROZEN + ps
    period = prod(primes) ** 2 // 2
    bound = (MAX_N << 64) // period + len(primes)
    if bound >= 1 << 49 or period <= MAX_N:
        raise ValueError(period)
    print(*pair(period), bound, len(extras), file=stream)
    for p in primes:
        q = 2 if p == 2 else p * p
        m = period // q
        inv = pow(m, -1, q)
        print(p, file=stream)
        for i in range(31):
            r = inv * (1 << i) % q
            print(*pair(m * r), (r << 64) // q, file=stream)
    print(*extras, file=stream, flush=True)


def trials(last: int) -> list[Trial]:
    choices = []
    for starts in product(*(range(1, x + 1) for x in PERIODS)):
        cover = [
            j
            for k, t in zip(starts, PERIODS, strict=True)
            for j in range(k, last + 1, t)
        ]
        if len(cover) == len(set(cover)) == 9:
            free = sorted(set(range(1, last + 1)).difference(cover))
            choices.append((starts, free))
    rows = []
    for starts, free in choices:
        for other in combinations(free, len(free) - 14):
            rows.append(Trial(len(rows), starts, other))
    return rows


def run(
    worker: subprocess.Popen[str], ps: tuple[int, ...], last: int, row: Trial
) -> Hit:
    if worker.stdin is None or worker.stdout is None:
        raise RuntimeError
    print(
        row.index,
        last,
        *row.starts,
        len(row.tail),
        *row.tail,
        file=worker.stdin,
        flush=True,
    )
    line = list(map(int, worker.stdout.readline().split()))
    split = len(row.tail) + 2
    if len(line) < split + 4 or line[0] != row.index:
        raise ArithmeticError(line)
    counts = tuple(line[1:split])
    a, b, c, d, *ds = line[split:]
    low = (a << 64) | b
    n = (c << 64) | d
    if any(i < j for i, j in pairwise(counts)) or bool(counts[-1]) != bool(ds):
        raise ArithmeticError(counts)
    if (not counts[0]) != (low == MAX_N) or (not ds) != (n == MAX_N):
        raise ArithmeticError((n, low))
    if ds:
        if n % 2 != 1 or not 2**last < n <= MAX_N or len(ds) != last or n < low:
            raise ArithmeticError(n)
        if sorted(
            d for k, d in enumerate(ds, 1) if d > 7 and k not in row.tail
        ) != list(ps):
            raise ArithmeticError(ds)
        if any(ds[k - 1] <= ps[-1] for k in row.tail):
            raise ArithmeticError(ds)
        for k, d in enumerate(ds, 1):
            if d < 2 or (n - 2**k) % (d * d):
                raise ValueError((n, k, d))
        for k, prime in zip(row.starts, FROZEN[1:], strict=True):
            if ds[k - 1] != prime:
                raise ValueError((row, ds))
    return Hit(
        row.index,
        counts,
        str(low) if counts[0] else None,
        str(n) if ds else None,
        tuple(ds),
    )


def main(
    last: int,
    rank: int,
    limit: int,
    start: int,
    stop: int,
    outfile: Path,
    fixture: Path | None,
) -> None:
    ps = next(islice(supports(14), rank, None))
    plan = trials(last)
    if fixture is not None:
        obj = json.loads(fixture.read_bytes())
        sol = tuple(map(int, obj["divisors"]))
        ps = tuple(sorted(p for p in sol if p > 7)[:14])
        ends = tuple(k for k, d in enumerate(sol, 1) if d > ps[-1])
        starts = tuple(sol.index(p) + 1 for p in FROZEN[1:])
        last = len(sol)
        plan = [Trial(0, starts, ends)]
        start = 0
        stop = 1
    print("plan", last, ps, len(plan), start, stop, flush=True)
    if not 0 <= start < stop <= len(plan):
        raise ValueError((start, stop))
    t0 = time.monotonic()
    with (
        subprocess.Popen(
            ["./three"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        ) as worker,
        outfile.open("x") as stream,
    ):
        if worker.stdin is None:
            raise RuntimeError()
        weights(ps, limit, worker.stdin)
        for j, row in enumerate(plan[start:stop]):
            hit = run(worker, ps, last, row)
            print(
                json.dumps(asdict(hit), separators=(",", ":")), file=stream, flush=True
            )
            if hit.n or not j % 250 or row.index == stop - 1:
                print(
                    row.index,
                    hit.counts,
                    hit.n,
                    round(time.monotonic() - t0, 3),
                    flush=True,
                )
                if hit.n:
                    print(row, hit, flush=True)
            if fixture is not None and (hit.n != obj["n"] or hit.divisors != sol):
                raise ArithmeticError((obj, hit))
        worker.stdin.close()
        if worker.wait():
            raise RuntimeError(worker.returncode)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("last", type=int, choices=range(24, 29))
    p.add_argument("rank", type=int)
    p.add_argument("start", type=int)
    p.add_argument("stop", type=int)
    p.add_argument("output", type=Path)
    p.add_argument("--limit", type=int, default=10000)
    p.add_argument("--fixture", type=Path)
    a = p.parse_args()
    main(a.last, a.rank, a.limit, a.start, a.stop, a.output, a.fixture)
