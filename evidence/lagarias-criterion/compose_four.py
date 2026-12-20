"""Verify frozen sources and build a Mathlib-only proof of Lagarias' criterion."""

from __future__ import annotations
import argparse
from dataclasses import dataclass
from hashlib import sha1, sha256
import json
from pathlib import Path

root = "RiemannHypothesis.lagarias_criterion"
revision = "fead047e96891e55d9b0ff0a04ace35e1d6a42b3"
target = "R1.H1.R2.H4.R1.H2"
last = target + ".R1"
branches = {
    "R1": 2,
    "R1.H1.R2": 4,
    "R1.H1.R2.H4.R1": 2,
    last: 4,
    "R1.H2.R1": 2,
    "R1.H2.R1.H1.R1": 2,
    "R1.H2.R1.H1.R1.H1.R1": 2,
    "R1.H2.R1.H1.R1.H1.R1.H1.R1": 2,
}
statement = "RiemannHypothesis ↔ ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n)"


@dataclass(frozen=True)
class Origin:
    path: str
    blob: str
    sha256: str

    @classmethod
    def measure(cls, relative: str, data: bytes) -> Origin:
        return cls(
            relative,
            sha1(b"blob %d\0" % len(data) + data).hexdigest(),
            sha256(data).hexdigest(),
        )


def load_lock(path: Path) -> dict[str, Origin]:
    obj = json.loads(path.read_bytes())
    sources = [Origin(**row) for row in obj["sources"]]
    indexed = {s.path: s for s in sources}
    if len(indexed) != len(sources) or obj["upstream"] != revision:
        raise ValueError(path)
    return indexed


def namespace(tag: str) -> str:
    return "OMA.R_" + root.replace(".", "_") + "_" + tag.replace(".", "_")


class Project:
    def __init__(self, original: Path, overlay: Path, output: Path, lock: Path):
        self.inputs = load_lock(lock)
        self.original = original
        self.overlay = overlay
        self.out = output
        self.pending: dict[str, str] = {}

    def read(self, tag: str) -> str:
        directory = "reductions" if tag in branches else "proofs"
        path = f"{directory}/{root}.{tag}.lean"
        data = (
            (self.overlay if tag.startswith(last) else self.original) / path
        ).read_bytes()
        if self.inputs.pop(path) != Origin.measure(path, data):
            raise ValueError(f"Wrong source for {path}")
        return "\n".join(
            l for l in data.decode().splitlines() if not l.startswith("import ")
        )

    def save(self, name: str, contents: str) -> None:
        (self.out / (name + ".lean")).write_text(contents.rstrip() + "\n")

    def term(self, tag: str) -> str:
        choices = [b for b in branches if b.rsplit(".", 1)[0] == tag] if tag else ["R1"]
        if not choices:
            key = "Step" + tag.replace(".", "")
            if key in self.pending:
                if self.pending[key] != tag:
                    raise ValueError(key)
                return "Proofs." + key
            s = self.read(tag)
            if s.count("theorem OMA.solution :") != 1:
                raise ValueError(tag)
            s = s.replace(
                "theorem OMA.solution :", "public theorem Proofs." + key + " :"
            )
            self.save(key, "module\npublic import Steps\n" + s)
            self.pending[key] = tag
            return "Proofs." + key
        (branch,) = choices
        args = " ".join(
            self.term(f"{branch}.H{i}") for i in range(1, branches[branch] + 1)
        )
        return f"({namespace(branch)}.main {args})"

    def generate(self) -> None:
        self.out.mkdir(parents=True, exist_ok=False)
        blocks = [
            "module",
            "public import Mathlib",
            "@[expose] public section",
            "/- Independent check. The top reduction spells out the target using only Mathlib. -/",
        ]
        for tag in branches:
            s = self.read(tag)
            if tag == "R1":
                needle = "type_of% @" + root
                if s.count(needle) != 1:
                    raise ValueError("statement")
                s = s.replace(needle, "(" + statement + ")")
            blocks += ["section", s, "end"]
        self.save("Steps", "\n".join(blocks))
        term = self.term("")
        own = self.term(target)
        partial = self.term("R1.H1.R2.H4")
        if self.inputs:
            raise ValueError(self.inputs.keys())
        header = "module\n" + "".join("public import " + x + "\n" for x in self.pending)
        self.save(
            "Joined",
            header
            + f"""
open Real
open scoped ArithmeticFunction.sigma

public theorem Proofs.product : {namespace("R1.H1.R2.H4.R1")}.H2 :=
  {own}

public theorem Proofs.extremal : {namespace("R1.H1.R2")}.H4 :=
  {partial}

public theorem Proofs.lagarias : {statement} :=
  {term}

#print axioms Proofs.product
#print axioms Proofs.extremal
#print axioms Proofs.lagarias
""",
        )
        self.save(
            "Exact",
            f"""import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Joined

theorem Proofs.exact : type_of% @{root} := Proofs.lagarias

#print axioms Proofs.exact
""",
        )
        (self.out / "manifest.json").write_text(
            json.dumps({"upstream": revision, "modules": self.pending}, indent=2) + "\n"
        )
        print(len(branches), "reductions", len(self.pending), "proofs")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("overlay", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument(
        "--lock", type=Path, default=Path(__file__).with_name("sources.json")
    )
    a = p.parse_args()
    Project(a.original, a.overlay, a.out, a.lock).generate()
