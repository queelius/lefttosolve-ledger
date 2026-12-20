"""Try a partial assignment, complete its unused slots, and screen for prime examples."""

from __future__ import annotations

import argparse
import json
import subprocess
from dataclasses import asdict, dataclass
from itertools import combinations, islice, pairwise
from math import prod
from pathlib import Path
from time import monotonic
from typing import TextIO

from residue import schedules, screen
from targets import PRIMES, supports

MAX_N = 2**128 - 1
MASK = 2**64 - 1
FROZEN = (2, 3, 5, 7)
Triple = tuple[int, int, int]


@dataclass(frozen=True)
class Trial:
    index: int
    starts: Triple
    tail: tuple[int, ...]


@dataclass(frozen=True)
class Witness:
    n: str
    divisors: tuple[int, ...]


@dataclass(frozen=True)
class Run:
    rank: int
    row: Trial
    counts: tuple[int, ...]
    results: tuple[Witness, ...]


def pair(x: int) -> tuple[int, int]:
    return (x >> 64) & MASK, x & MASK


def weights(ps: tuple[int, ...], limit: int, stream: TextIO) -> None:
    if len(ps) != 14 or len(set(ps)) != 14 or tuple(sorted(ps)) != ps:
        raise ValueError(ps)
    extras = tuple(p for p in PRIMES if ps[-1] < p < limit)
    primes = FROZEN + ps
    period = prod(primes) ** 2
    bound = (MAX_N << 64) // period + len(primes)
    if bound >= 1 << 49 or period <= MAX_N:
        raise ValueError(period)
    print(*pair(period), bound, len(extras), file=stream)
    for p in primes:
        q = p * p
        m = period // q
        inv = pow(m, -1, q)
        print(p, file=stream)
        for i in range(31):
            r = inv * (3 if p == 2 else 1 << i) % q
            print(*pair(m * r), (r << 64) // q, file=stream)
    print(*extras, file=stream, flush=True)


def trials(last: int) -> list[Trial]:
    h, choices = schedules(last)
    rows = []
    for starts in choices:
        cover = {
            j
            for k, t in zip(starts, (6, 20, 21), strict=True)
            for j in range(k, last + 1, t)
        }
        free = sorted(set(range(last + 1)).difference(cover))
        if len(free) != h:
            raise ValueError(starts)
        for other in combinations(free, h - 14):
            rows.append(Trial(len(rows), starts, other))
    return rows


def validate(
    row: Trial, last: int, ps: tuple[int, ...], limit: int, w: Witness
) -> None:
    n = int(w.n)
    ds = w.divisors
    if n % 36 != 7 or not 2**last < n <= MAX_N or len(ds) != last + 1:
        raise ArithmeticError(n)
    if sorted(d for k, d in enumerate(ds) if d > 7 and k not in row.tail) != list(ps):
        raise ArithmeticError(ds)
    if any(not ps[-1] < ds[k] < limit for k in row.tail):
        raise ArithmeticError(ds)
    for k, d in enumerate(ds):
        if d < 2 or (n - 2**k) % (d * d):
            raise ValueError((n, k, d))
    for k, prime in zip(row.starts, FROZEN[1:], strict=True):
        if ds[k] != prime:
            raise ValueError((row, ds))


def run(
    worker: subprocess.Popen[str],
    ps: tuple[int, ...],
    last: int,
    limit: int,
    rank: int,
    row: Trial,
) -> Run:
    if worker.stdin is None or worker.stdout is None:
        raise RuntimeError()
    print(
        row.index,
        last,
        *row.starts,
        len(row.tail),
        *row.tail,
        file=worker.stdin,
        flush=True,
    )
    hits = []
    while True:
        label, *words = map(int, worker.stdout.readline().split())
        if label != -1:
            break
        a, b, *ds = words
        w = Witness(str((a << 64) | b), tuple(ds))
        validate(row, last, ps, limit, w)
        hits.append(w)
    if label != row.index or len(words) != len(row.tail) + 3:
        raise ArithmeticError(words)
    counts = tuple(words[:-2])
    if any(i < j for i, j in pairwise(counts)) or counts[-1] != len(hits):
        raise ArithmeticError(counts)
    return Run(rank, row, counts, tuple(hits))


def search(
    last: int, start: int, stop: int, limit: int, output: Path, example: Path | None
) -> None:
    begin = monotonic()
    plan = trials(last)
    if example is not None:
        obj = json.loads(example.read_bytes())
        sol = (int(obj["zero_divisor"]), *map(int, obj["divisors"]))
        core = tuple(sorted(p for p in sol if p > 7)[:14])
        ends = tuple(k for k, d in enumerate(sol) if d > core[-1])
        starts = tuple(sol.index(p) for p in FROZEN[1:])
        plan = [next(t for t in plan if (t.starts, t.tail) == (starts, ends))]
        start = next(i for i, ps in enumerate(supports(14)) if ps == core)
        stop = start + 1
    print("range", last, len(plan), start, stop, limit, flush=True)
    with output.open("x") as file:
        for rank, ps in enumerate(islice(supports(14), start, stop), start):
            nfound = 0
            found = None
            with subprocess.Popen(
                ["./extend"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
            ) as worker:
                if worker.stdin is None:
                    raise RuntimeError()
                weights(ps, limit, worker.stdin)
                for trial in plan:
                    row = run(worker, ps, last, limit, rank, trial)
                    print(json.dumps(asdict(row), separators=(",", ":")), file=file)
                    nfound += len(row.results)
                    if (
                        example is not None
                        and Witness(obj["n"], sol) not in row.results
                    ):
                        raise ValueError(row)
                    found = next((w for w in row.results if screen(int(w.n))), None)
                    if found:
                        print("screen", row, flush=True)
                        break
                worker.stdin.close()
                if worker.wait():
                    raise RuntimeError(worker.returncode)
            print("rank", rank, nfound, round(monotonic() - begin, 2), flush=True)
            file.flush()
            if found:
                break


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("last", type=int, choices=(20, 22, 23, 24, 25))
    p.add_argument("start", type=int)
    p.add_argument("stop", type=int)
    p.add_argument("output", type=Path)
    p.add_argument("--limit", type=int, default=10000)
    p.add_argument("--fixture", type=Path)
    a = p.parse_args()
    search(a.last, a.start, a.stop, a.limit, a.output, a.fixture)
