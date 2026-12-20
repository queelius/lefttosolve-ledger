"""Check that the two direct search replays rediscover the prime examples."""

from __future__ import annotations

import json
from pathlib import Path


def check(root: Path, last: int, basename: str) -> None:
    rows = (root / "build" / basename).read_bytes().splitlines()
    data = json.loads((root / f"mod7_{last}.json").read_bytes())
    goal = int(data["n"])
    ds = [int(data["zero_divisor"]), *map(int, data["divisors"])]
    hits = [
        (int(item["n"]), item["divisors"])
        for row in rows
        for item in json.loads(row)["results"]
    ]
    if hits.count((goal, ds)) != 1 or goal % 36 != 7 or len(ds) != last + 1:
        raise ValueError(last)
    for n, divs in hits:
        if n % 36 != 7 or not 2**last < n < 2**128 or len(divs) != last + 1:
            raise ValueError(n)
        for i, d in enumerate(divs):
            if d < 2 or (n - 2**i) % (d * d):
                raise ValueError((n, i))
    print(
        "0 through",
        last,
        len(rows),
        "schedules,",
        len(hits),
        "candidates, witness reproduced",
    )


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    check(base, 20, "prime20.jsonl")
    check(base, 23, "prime23.jsonl")
