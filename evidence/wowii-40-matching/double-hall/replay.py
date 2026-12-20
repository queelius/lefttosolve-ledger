"""Regenerate and refute the finite directed double Hall instances."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from dataclasses import dataclass
from enum import StrEnum
from multiprocessing import Pool
from pathlib import Path
from tempfile import TemporaryDirectory

from factor import Encoding, Rows, Type, partitions
from gaps import gaps
from separate import strengthen


class IncompleteCoverage(ValueError):
    """A cycle partition is missing or repeated."""


class DigestMismatch(ValueError):
    """The regenerated instance differs from the verified CNF."""


class Profile(StrEnum):
    BASIC = "basic"
    PORTS = "ports"
    EXTENDED = "extended"
    GAPS = "gaps"


@dataclass(frozen=True)
class Instance:
    sizes: Type
    profile: Profile
    models: tuple[Rows, ...]
    formula: str
    proof: str
    proof_bytes: int

    @classmethod
    def read(cls, line: str) -> Instance:
        obj = json.loads(line)
        sizes = tuple(obj["sizes"])
        models = tuple(tuple(r) for r in obj["models"])
        if any(type(k) is not int or k < 2 for k in sizes) or not 6 <= sum(sizes) <= 14:
            raise ValueError(sizes)
        n = sum(sizes)
        if any(
            len(row) != n
            or any(type(x) is not int or not 0 <= x < (1 << n) for x in row)
            for row in models
        ):
            raise ValueError(sizes)
        return cls(
            sizes,
            Profile(obj["profile"]),
            models,
            obj["formula"],
            obj["proof"],
            obj["proof_bytes"],
        )


def initial(sizes: Type, profile: Profile) -> Encoding:
    if profile == Profile.GAPS and (
        sizes[:2] != (2, 2) or len(sizes) != 3 or sizes[2] < 3
    ):
        raise ValueError(sizes)
    g = Encoding(sizes, profile != Profile.BASIC)
    g.pairs()
    g.min_degree()
    g.triples()
    extended = profile in (Profile.EXTENDED, Profile.GAPS)
    g.ring_cuts(5 if extended else 4)
    if profile == Profile.GAPS:
        gaps(g)
    else:
        g.leaders()
    if profile == Profile.BASIC:
        g.path_cuts()
    else:
        g.port_paths()
        g.middle_paths()
        if extended:
            g.path_cuts(extra=2 if len(sizes) == 3 else 1, limit=200_000)
        elif len(sizes) > 3:
            g.path_cuts(extra=0, limit=25_000)
        if len(sizes) <= 6:
            g.one_pass()
    return g


def digest(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def generate(item: Instance, cnf: Path) -> None:
    g = initial(item.sizes, item.profile)
    for row in item.models:
        if not strengthen(g, row):
            raise ValueError("Unproductive cut", item.sizes)
    g.dimacs(cnf)
    actual = digest(cnf)
    if actual != item.formula:
        raise DigestMismatch(item.sizes, actual, item.formula)


def generate_only(item: Instance) -> Type:
    with TemporaryDirectory(dir=".") as root:
        generate(item, Path(root) / "graph.cnf")
    return item.sizes


def verify(item: Instance) -> tuple[Type, bool]:
    with TemporaryDirectory(dir=".") as root:
        cnf = Path(root) / "graph.cnf"
        lrat = Path(root) / "proof.lrat"
        generate(item, cnf)
        solver = subprocess.run(
            ["cadical", "-q", "--lrat", str(cnf), str(lrat)],
            check=False,
            stdout=subprocess.DEVNULL,
        )
        if solver.returncode != 20:
            raise RuntimeError("Formula not refuted", item.sizes, solver.returncode)
        check = subprocess.run(
            ["lrat-trim", "-q", "-S", str(cnf), str(lrat)], check=False
        )
        if check.returncode != 20:
            raise RuntimeError(
                "Invalid proof or no contradiction", item.sizes, check.returncode
            )
        return item.sizes, (
            lrat.stat().st_size == item.proof_bytes and digest(lrat) == item.proof
        )


def load_cases(file: Path, maximum: int) -> list[Instance]:
    rows = [Instance.read(s) for s in file.read_text().splitlines()]
    required = {s for n in range(6, maximum + 1) for s in partitions(n) if len(s) >= 3}
    selected = [x for x in rows if sum(x.sizes) <= maximum]
    actual = {x.sizes for x in selected}
    if len(actual) != len(selected) or actual != required or not selected:
        raise IncompleteCoverage(required - actual, actual - required)
    return selected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--through", type=int, choices=range(6, 15), required=True)
    p.add_argument(
        "--start", type=int, default=6, help="first order to verify (default 6)"
    )
    p.add_argument("--only", type=lambda arg: tuple(int(k) for k in arg.split("-")))
    p.add_argument("--cases", type=Path, default=Path("cases.jsonl"))
    p.add_argument(
        "--hashes-only",
        action="store_true",
        help="regenerate CNFs and check their hashes without calling a SAT solver",
    )
    a = p.parse_args()
    cases = load_cases(a.cases, a.through)
    if not 6 <= a.start <= a.through or a.jobs < 1:
        p.error("Check the range and worker count")
    cases = [x for x in cases if sum(x.sizes) >= a.start]
    if a.only:
        cases = [x for x in cases if x.sizes == a.only]
        if not cases:
            raise ValueError(a.only)
    with Pool(a.jobs) as pool:
        if a.hashes_only:
            hashes = list(pool.imap_unordered(generate_only, cases))
            print(len(hashes), "matching CNF hashes. SAT checks skipped.", flush=True)
            raise SystemExit(0)
        for sizes, same in pool.imap_unordered(verify, cases):
            print(
                sizes, "verified", "same LRAT" if same else "different LRAT", flush=True
            )
    print(len(cases), "formulas verified")
