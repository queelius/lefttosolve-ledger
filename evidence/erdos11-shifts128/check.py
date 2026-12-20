"""Check the 25-shift witness and all rows of the first search with integers only."""

from __future__ import annotations

import json
from collections.abc import Sequence
from pathlib import Path
from typing import NamedTuple

from decode import reconstruct
from plan import Schedule, Trial, schedules

BASE = Path(__file__).resolve().parent


class Batch(NamedTuple):
    k: int
    supports: int


BATCHES = (Batch(21, 4), Batch(23, 4), Batch(25, 32))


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
    expected = schedules(batch.k, 0, batch.supports)
    for item, job in zip(items, expected, strict=True):
        verify(item, job)
    return items


def main(batches: Sequence[Batch]) -> None:
    for batch in batches:
        items = runs(batch, BASE / "run1" / f"r{batch.k}.jsonl")
        best = min(items, key=lambda t: int(t.n))
        print(batch.k, len(items), "rows, least observed", best.n)
        if batch.k == 25:
            record = json.loads((BASE / "w25.json").read_bytes())
            n = int(record["n"])
            ds = tuple(map(int, record["divisors"]))
            if (n, ds) != (int(best.n), best.divisors):
                raise ValueError("witness mismatch")
            if n.bit_length() != 127 or n % 4 != 1:
                raise ValueError(n)
            for k, d in enumerate((2, *ds)):
                remainder = n - 2**k
                if remainder <= 0 or d < 2 or remainder % (d * d):
                    raise ValueError((k, d))
            print("Checked exponents 0 through 25.")


if __name__ == "__main__":
    main(BATCHES)
