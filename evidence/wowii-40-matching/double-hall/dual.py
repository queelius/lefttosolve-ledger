"""Replay the published CNFs with CaDiCaL, lrat-trim and Lammich's lrat_isa.

Run from this directory after building the tools and adding them to PATH.
The two disjoint subsets --part largest and --part rest allow concurrent runs.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from dataclasses import asdict, dataclass
from enum import StrEnum
from pathlib import Path
from subprocess import DEVNULL, run
from tempfile import TemporaryDirectory
from time import monotonic

from replay import Instance, Type, digest, generate, load_cases


class Part(StrEnum):
    ALL = "all"
    REST = "rest"
    LARGEST = "largest"
    PILOT = "pilot"


class ToolResultError(RuntimeError):
    """The solver or a checker gave an unexpected result."""


@dataclass(frozen=True)
class Record:
    sizes: Type
    formula: str
    variables: int
    clauses: int
    proof_bytes: int
    proof: str
    same_proof: bool
    solver: int
    lrat_trim: int
    lrat_isa: int
    elapsed_seconds: float


def expect(command: list[str | Path], expected: int) -> int:
    result = run(command, stdout=DEVNULL, check=False)
    if result.returncode != expected:
        raise ToolResultError(command[0], result.returncode, expected)
    return result.returncode


def control() -> None:
    """The same encoded proof of the empty clause must fail on the changed input."""
    with TemporaryDirectory(dir=".") as tmp:
        good = Path(tmp) / "contradiction.cnf"
        bad = Path(tmp) / "satisfiable.cnf"
        proof = Path(tmp) / "one-step.lrat"
        good.write_bytes(b"p cnf 2 2\n1 0\n-1 0\n")
        bad.write_bytes(b"p cnf 2 2\n1 0\n2 0\n")
        proof.write_bytes(b"a\x06\x00\x02\x04\x00")
        expect(["lrat_isa", good, proof], 0)
        expect(["lrat_isa", bad, proof], 1)
        expect(["lrat-trim", "-q", "-S", good, proof], 20)
        expect(["lrat-trim", "-q", "-S", bad, proof], 1)


def replay(item: Instance) -> Record:
    start = monotonic()
    with TemporaryDirectory(dir=".") as temp:
        cnf, proof = (Path(temp) / name for name in ("input.cnf", "proof.lrat"))
        generate(item, cnf)
        with cnf.open("rb") as f:
            p, kind, variables, clauses = f.readline().split()
            if p != b"p" or kind != b"cnf":
                raise ValueError(item.sizes)
        sat = expect(["cadical", "-q", "--lrat", cnf, proof], 20)
        trim = expect(["lrat-trim", "-q", "-S", cnf, proof], 20)
        isa = expect(["lrat_isa", cnf, proof], 0)
        actual = digest(proof)
        size = proof.stat().st_size
        return Record(
            item.sizes,
            item.formula,
            int(variables),
            int(clauses),
            size,
            actual,
            size == item.proof_bytes and actual == item.proof,
            sat,
            trim,
            isa,
            round(monotonic() - start, 3),
        )


def selected(item: Instance, part: Part, largest: Instance) -> bool:
    match part:
        case Part.ALL:
            return True
        case Part.REST:
            return item != largest
        case Part.LARGEST:
            return item == largest
        case Part.PILOT:
            return sum(item.sizes) <= 8


def verify(part: Part, output: Path) -> None:
    control()
    cases = load_cases(Path("cases.jsonl"), 14)
    largest = max(cases, key=lambda item: item.proof_bytes)
    chosen = [item for item in cases if selected(item, part, largest)]
    completed: Counter[Type] = Counter()
    with output.open("x", encoding="utf-8") as file:
        for item in chosen:
            result = replay(item)
            print(
                json.dumps(asdict(result), separators=(",", ":")), file=file, flush=True
            )
            completed[item.sizes] += 1
            print(
                item.sizes,
                result.proof_bytes,
                result.same_proof,
                result.elapsed_seconds,
                flush=True,
            )
    if completed != Counter(item.sizes for item in chosen) or not completed:
        raise ValueError(part)
    print(len(completed), "cases checked twice")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path, help="new JSON Lines output file")
    p.add_argument("--part", type=Part, choices=tuple(Part), default=Part.ALL)
    args = p.parse_args()
    verify(args.part, args.output)
