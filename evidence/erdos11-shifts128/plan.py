"""Create schedules with disjoint repeat classes for powers of two mod 9, 25 and 49."""

from __future__ import annotations

import argparse
import json
import subprocess
import time
from dataclasses import asdict, dataclass
from itertools import islice, product
from pathlib import Path

from decode import reconstruct
from targets import supports

Triple = tuple[int, int, int]
PERIODS = (6, 20, 21)


@dataclass(frozen=True)
class Schedule:
    row: int
    prime_rank: int
    length: int
    starts: Triple
    support: tuple[int, ...]

    def input(self) -> str:
        return (
            " ".join(
                str(n) for n in (self.row, self.length, *self.starts, *self.support)
            )
            + "\n"
        )


@dataclass(frozen=True)
class Trial:
    row: int
    prime_rank: int
    starts: Triple
    score: int
    n: str
    divisors: tuple[int, ...]


def schedules(length: int, start: int, stop: int) -> list[Schedule]:
    groups: dict[int, list[Triple]] = {}
    for a, b, c in product(*(range(1, period + 1) for period in PERIODS)):
        starts = (a, b, c)
        fixed = [
            k
            for offset, period in zip(starts, PERIODS, strict=True)
            for k in range(offset, length + 1, period)
        ]
        if len(fixed) == len(set(fixed)):
            groups.setdefault(length - len(fixed), []).append(starts)
    count = min(groups)
    choices = groups[count]
    rows = []
    for i, primes in enumerate(islice(supports(count), start, stop), start):
        for j, starts in enumerate(choices):
            rows.append(Schedule(i * len(choices) + j, i, length, starts, primes))
    return rows


def search(length: int, start: int, stop: int, output: Path) -> None:
    rows = schedules(length, start, stop)
    stamp = time.monotonic()
    best = 1 << 300
    print(len(rows), "schedules of length", length, flush=True)
    with (
        output.open("x") as log,
        subprocess.Popen(
            ["./permute"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        ) as solver,
    ):
        if solver.stdin is None or solver.stdout is None:
            raise RuntimeError("missing worker stream")
        for i, schedule in enumerate(rows):
            solver.stdin.write(schedule.input())
            solver.stdin.flush()
            r, score, *factors = map(int, solver.stdout.readline().split(","))
            if r != schedule.row or len(factors) != length:
                raise ValueError(schedule)
            if not any(factors) and score == 2**64 - 1:
                continue
            check = reconstruct(r, score, tuple(factors))
            if sorted(q for q in check.primes if q > 7) != list(schedule.support):
                raise ValueError(check)
            data = Trial(
                row=r,
                prime_rank=schedule.prime_rank,
                starts=schedule.starts,
                score=score,
                n=str(check.value),
                divisors=check.primes,
            )
            print(json.dumps(asdict(data), separators=(",", ":")), file=log, flush=True)
            if check.value < best or i % 16 == 0:
                best = min(best, check.value)
                print(
                    "row",
                    r,
                    "best",
                    best,
                    best.bit_length(),
                    "bits",
                    round(time.monotonic() - stamp, 2),
                    "s",
                    flush=True,
                )
        solver.stdin.close()
        if solver.wait():
            raise RuntimeError(solver.returncode)
    print(
        "complete", length, "best", best, round(time.monotonic() - stamp, 2), flush=True
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("until", type=int, choices=(21, 23, 25, 26))
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    search(args.until, args.start, args.stop, args.output)
