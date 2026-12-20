"""Require a Lean report for each stated result and exclude any extra axioms."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def audit(path: Path, prime: bool, at_zero: bool = False) -> None:
    results = (
        "size",
        "positive",
        "N_prime" if prime else "N_squarefree",
        "upper",
        "first_success",
    )
    wanted = {f"{path.stem}.{theorem}" for theorem in results}
    if at_zero:
        wanted.add(f"{path.stem}.at_zero")
    found: set[str] = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        if row["severity"] == "error":
            raise ValueError(row["data"])
        label, has_report, axioms = row["data"].partition(" depends on axioms: ")
        if not has_report:
            continue
        name = label.strip("'")
        names = {token.strip() for token in axioms.strip("[] \n").split(",")}
        if name in found or not names <= AXIOMS:
            raise ValueError((name, names))
        found.add(name)
        print(row["data"])
    if found != wanted:
        raise ValueError(wanted ^ found)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("report", type=Path)
    p.add_argument("--prime", action="store_true")
    p.add_argument("--at-zero", action="store_true")
    args = p.parse_args()
    audit(args.report, args.prime, args.at_zero)
