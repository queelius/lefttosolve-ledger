"""Recheck all three archived intervals and optionally rescan with new wheel starts."""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from time import monotonic

from audit import audit_masks, audit_record, brackets
from crystals import Comparison, Family, candidates
from exact import Bracket


@dataclass(frozen=True)
class Scan:
    path: Path
    lower: int
    upper: int
    exact: tuple[Bracket, ...] = ()

    def rerun(self) -> int:
        # audit_record checked the interval endpoints, row coverage and
        # sorted tail. Rerun every bit traversal, keeping actual parameters.
        count = 0
        for data in self.path.read_text().splitlines()[1:-1]:
            row = Comparison(**json.loads(data))
            source, target = Family(row.source), Family(row.target)
            expected = sorted(e.source_parameter for e in self.exact
                              if row.source == 3 and row.target == 2)
            start, end = row.first, row.last
            # Change both CRT origins and wheel sizes on long intervals.
            if end-start >= 10**10:
                cut = start+(end-start)//3
                intervals = ((start, cut), (cut+1, end))
            else:
                intervals = ((start, end),)
            found: list[int] = []
            for left, right in intervals:
                hits = candidates(source, target, left, right)
                if any(k < left or k > right for k in hits):
                    raise ArithmeticError((row, hits))
                found.extend(hits)
                if right-left >= 10**10:
                    print("rows", row.source, row.target, left, right, hits, flush=True)
            if found != expected or row.exact_tests != len(found):
                raise ValueError((row, found, expected))
            count += 1
        return count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun all sieves on a compute node")
    full = parser.parse_args().full
    base = Path(__file__).resolve().parent
    scans = (
        Scan(base/"scan60.jsonl", 0, 10**60),
        Scan(base/"scan70.jsonl", 10**60, 10**70),
        Scan(base/"scan80.jsonl", 10**70, 10**80, brackets(base/"survivors80.json")),
    )
    last = max(audit_record(s.path, s.lower, s.upper, s.exact) for s in scans)
    audit_masks(last)
    if full:
        for s in scans:
            start = monotonic()
            count = s.rerun()
            print(s.path.name, count, "comparisons reproduced in",
                  round(monotonic()-start, 3), "seconds", flush=True)


if __name__ == "__main__":
    main()
