"""Search for initial failures of p - 2^k with p congruent to 7 mod 36.

The command never certifies primality. A positive screening result must be
proved independently before citing it as a prime example.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from dataclasses import asdict, dataclass
from itertools import islice, product
from math import isqrt
from pathlib import Path
from time import monotonic

from targets import supports


@dataclass(frozen=True)
class Trial:
    index: int
    support: int
    starts: tuple[int, int, int]
    score: int
    n: str
    divisors: tuple[int, ...]


def screen(n: int) -> bool:
    return n < 2**128 and all(
        pow(a, n - 1, n) == 1 for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    )


def decode(score: int, ds: tuple[int, ...]) -> int:
    x, m = 3, 4
    for k, d in enumerate(ds):
        if d < 3 or any(d % i == 0 for i in range(2, isqrt(d) + 1)):
            raise ValueError(d)
        dd = d * d
        if m % dd:
            x += m * ((((1 << k) - x) * pow(m, -1, dd)) % dd)
            m *= dd
    if (
        x % 36 != 7
        or x <= 2 ** (len(ds) - 1)
        or not 0 <= score - (x << 64) // m <= len(ds)
    ):
        raise ArithmeticError((x, score, m))
    if any((x - 2**k) % (d * d) for k, d in enumerate(ds)):
        raise ArithmeticError((x, ds))
    return x


def schedules(last: int) -> tuple[int, list[tuple[int, int, int]]]:
    mapping: dict[int, list[tuple[int, int, int]]] = {}
    for b, c in product(range(20), range(21)):
        seq = (4, b, c)
        fixed = [
            k
            for x, t in zip(seq, (6, 20, 21), strict=True)
            for k in range(x, last + 1, t)
        ]
        if len(fixed) == len(set(fixed)):
            mapping.setdefault(last + 1 - len(fixed), []).append(seq)
    h = min(mapping)
    return h, mapping[h]


def search(last: int, start: int, stop: int, output: Path) -> None:
    now = monotonic()
    h, seqs = schedules(last)
    print(last, h, len(seqs), start, stop, flush=True)
    good = 0
    first: Trial | None = None
    with (
        output.open("x") as file,
        subprocess.Popen(
            ["./zero"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        ) as proc,
    ):
        if proc.stdin is None or proc.stdout is None:
            raise RuntimeError("missing worker stream")
        for i, ps in enumerate(islice(supports(h), start, stop), start):
            for j, seq in enumerate(seqs):
                index = i * len(seqs) + j
                arg = (index, last, *seq, *ps)
                print(*arg, file=proc.stdin, flush=True)
                row, score, *ds = map(int, proc.stdout.readline().split(","))
                if row != index or len(ds) != last + 1:
                    raise ArithmeticError(row)
                if not any(ds) and score == 2**64 - 1:
                    continue
                n = decode(score, tuple(ds))
                if sorted(d for d in ds if d > 7) != list(ps):
                    raise ValueError(ds)
                trial = Trial(row, i, seq, score, str(n), tuple(ds))
                print(
                    json.dumps(asdict(trial), separators=(",", ":")),
                    file=file,
                    flush=True,
                )
                if n < 2**128:
                    good += 1
                if screen(n):
                    first = trial
                    break
            if i % 4 == start % 4 or first is not None:
                print(
                    "rank",
                    i,
                    "fit",
                    good,
                    "seconds",
                    round(monotonic() - now, 2),
                    flush=True,
                )
            if first is not None:
                break
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError(proc.returncode)
    print("screen result", first, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, choices=(20, 22, 23, 24))
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    search(args.last, args.start, args.stop, args.output)
