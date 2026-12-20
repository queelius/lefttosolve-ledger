"""Exact compressed examples. All hashes use decimal digits without whitespace."""

from __future__ import annotations

import argparse
import sys
from hashlib import sha256

from bobo import count, select


def digest(n: int) -> str:
    digits = str(n)
    key = sha256(digits.encode("ascii")).hexdigest()
    return f"{len(digits)} digits, last {digits[-32:]}, sha256 {key}"


def run(depth: int) -> None:
    n = 10**depth
    tally = count(n)
    if tally.four + tally.seven + tally.eleven != tally.total:
        raise ArithmeticError(depth)
    print("10^", depth, "exceptions", tally.exceptional)
    print("rank", digest(tally.total))
    term = select(n)
    if count(term - 1).total != n - 1 or count(term).total != n:
        raise ArithmeticError(depth)
    print("term", digest(term))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("powers", type=int, nargs="*", default=[10, 100, 1000])
    args = parser.parse_args()
    for depth in args.powers:
        if depth < 0 or depth > 1_000_000:
            raise ValueError(depth)
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(max(4300, depth + 2))
        run(depth)
