"""Check the two original runs and the selected witnesses with integers only."""

from __future__ import annotations

import json
from collections.abc import Sequence
from math import prod
from pathlib import Path
from typing import NamedTuple

from decode import reconstruct
from holes import Hit, trials
from plan import Schedule, Trial, schedules

BASE = Path(__file__).resolve().parent


class Batch(NamedTuple):
    k: int
    folder: str
    start: int
    stop: int


BATCHES = tuple(
    Batch(k, folder, a, b)
    for k, middle, end in ((21, 4, 32), (23, 4, 192), (25, 32, 112))
    for folder, a, b in (("run1", 0, middle), ("run2", middle, end))
)


def read(row: str) -> Trial:
    item = json.loads(row)
    return Trial(
        item["row"],
        item["prime_rank"],
        tuple(item["starts"]),
        item["score"],
        item["n"],
        tuple(item["divisors"]),
    )


def verify(trial: Trial, expected: Schedule) -> int:
    n = int(trial.n)
    if (trial.row, trial.prime_rank, trial.starts) != (
        expected.row,
        expected.prime_rank,
        expected.starts,
    ):
        raise ValueError(trial)
    if len(trial.divisors) != expected.length:
        raise ValueError(trial.row)
    if tuple(sorted(d for d in trial.divisors if d > 7)) != expected.support:
        raise ValueError(trial.divisors)
    for k, p in zip(trial.starts, (3, 5, 7), strict=True):
        if trial.divisors[k - 1] != p:
            raise ValueError((k, p))
    if n != reconstruct(trial.row, trial.score, trial.divisors).value:
        raise ValueError(trial.n)
    return n


def runs(batch: Batch, path: Path) -> list[Trial]:
    items = [read(line) for line in path.read_text(encoding="utf-8").splitlines()]
    expected = schedules(batch.k, batch.start, batch.stop)
    for item, job in zip(items, expected, strict=True):
        verify(item, job)
    return items


def certificate(
    file: str, k: int, *, include_zero: bool = True
) -> tuple[int, tuple[int, ...]]:
    record = json.loads((BASE / (file + ".json")).read_bytes())
    n = int(record["n"])
    zero = int(record.get("zero_divisor", "2"))
    ds = tuple(map(int, record["divisors"]))
    if len(ds) != k or not (1 << (k + 1)) < n < (1 << 128) or n % 2 == 0:
        raise ValueError(n)
    pairs = enumerate((zero, *ds)) if include_zero else enumerate(ds, 1)
    for i, d in pairs:
        if d < 2 or (n - 2**i) % (d * d):
            raise ValueError((i, d))
    print(
        file,
        "verified divisibilities at exponents",
        0 if include_zero else 1,
        "through",
        k,
    )
    return n, ds


class LucasStep(NamedTuple):
    p: int
    base: int

    def verify(self, known: list[int]) -> None:
        # Starting with 2, certify the exact order p-1 using its full factorization.
        p, a = self
        if not known[-1] < p < 2**127 or not 1 < a < p or pow(a, p - 1, p) != 1:
            raise ValueError(self)
        remaining = p - 1
        for q in known:
            if remaining % q == 0:
                if pow(a, (p - 1) // q, p) == 1:
                    raise ValueError((p, q))
                while remaining % q == 0:
                    remaining //= q
        if remaining != 1:
            raise ValueError((self, remaining))


def check_boundary(n: int, last: int, path: Path) -> None:
    data = json.loads(path.read_bytes())
    if int(data["n"]) != n or n.bit_length() != 127:
        raise ValueError(n)
    known = [2]
    for p, a in data["certificate"]:
        step = LucasStep(int(p), int(a))
        step.verify(known)
        known.append(step.p)
    for key, target in (("factors", n), ("next_factors", n - 2 ** (last + 1))):
        factors = tuple(map(int, data[key]))
        if (
            prod(factors) != target
            or len(factors) != len(set(factors))
            or not set(factors).issubset(known)
        ):
            raise ValueError((target, factors))
    print("verified squarefree input and squarefree difference at", last + 1)


def main(batches: Sequence[Batch]) -> None:
    for batch in batches:
        items = runs(batch, BASE / batch.folder / f"r{batch.k}.jsonl")
        best = min(items, key=lambda t: int(t.n))
        print(batch.folder, batch.k, len(items), "rows, least observed", best.n)
        if batch.k == 25:
            ref = "w25" if batch.folder == "run1" else "p25"
            n, ds = certificate(ref, 25)
            if (n, ds) != (int(best.n), best.divisors):
                raise ValueError("witness mismatch")
    selected = trials(26)
    for index, includes_zero in (
        (4853, False),
        (5014, True),
        (5464, True),
        (7798, True),
    ):
        row = selected[index]
        n, ds = certificate(f"w26-{index}", 26, include_zero=includes_zero)
        path = BASE / "checks" / f"trial-{index}.jsonl"
        item = json.loads(path.read_text())
        hit = Hit(
            item["index"],
            tuple(item["counts"]),
            item["least"],
            item["n"],
            tuple(item["divisors"]),
        )
        if (hit.index, hit.n, hit.divisors) != (row.index, str(n), ds):
            raise ValueError(index)
        if len(hit.counts) != 4 or not hit.counts[-1]:
            raise ValueError(hit)
        if tuple(ds[i - 1] for i in row.starts) != (3, 5, 7):
            raise ValueError(row)
        if index == 7798:
            check_boundary(n, 26, BASE / "boundary-7798.json")
    for k in (20, 23):
        n, _ = certificate(f"mod7_{k}", k)
        if n % 36 != 7:
            raise ValueError(n)


if __name__ == "__main__":
    main(BATCHES)
