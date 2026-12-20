"""Rebuild the paths from the exported Lean declarations without loading external compiled patches."""

from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, asdict
from pathlib import Path
from hashlib import sha256
from time import monotonic
import sys, json, subprocess


@dataclass(frozen=True)
class Result:
    module: str
    source: str
    seconds: float
    code: int
    errors: int
    info: list[str]


def compile_one(key: str) -> Result:
    start = monotonic()
    file = Path(key + ".lean")
    code = subprocess.run(
        ["lean", "-j", "1", "--json", "-o", key + ".olean", str(file)],
        text=True,
        capture_output=True,
    )
    records = [
        json.loads(l) for l in code.stdout.splitlines() if l.strip().startswith("{")
    ]
    errors = [m for m in records if m["severity"] == "error"]
    output = [m["data"] for m in records if "depends on axioms:" in m["data"]]
    res = Result(
        key,
        sha256(file.read_bytes()).hexdigest(),
        round(monotonic() - start, 2),
        code.returncode,
        len(errors),
        output,
    )
    (Path("checks") / (key + ".json")).write_text(
        json.dumps({"result": asdict(res), "errors": errors, "stderr": code.stderr})
        + "\n"
    )
    print(key, code.returncode, len(errors), res.seconds, output, flush=True)
    for e in errors[:4]:
        print(e["pos"]["line"], e["data"][:260], flush=True)
    if code.returncode and code.stderr:
        print(code.stderr[:440], flush=True)
    return res


def clean(res: Result) -> bool:
    return not (res.code or res.errors or any("sorryAx" in msg for msg in res.info))


def check(parallel: int, include: list[str]) -> None:
    Path("checks").mkdir(exist_ok=True)
    if not clean(compile_one("Steps")):
        raise SystemExit(1)
    modules = json.loads(Path("manifest.json").read_text())["modules"]
    targets = include or list(modules)
    if set(targets) - set(modules):
        raise ValueError(targets)
    with ThreadPoolExecutor(max_workers=parallel) as pool:
        results = list(
            pool.map(
                compile_one,
                sorted(targets, key=lambda key: -Path(key + ".lean").stat().st_size),
            )
        )
    if not all(map(clean, results)):
        raise SystemExit(2)
    if not include:
        for module, expected in [("Joined", 3), ("Exact", 1)]:
            verdict = compile_one(module)
            if not clean(verdict) or len(verdict.info) != expected:
                raise SystemExit(3)
            for report in verdict.info:
                names = (
                    report.split("depends on axioms:", 1)[1]
                    .strip()
                    .strip("[]")
                    .split(",")
                )
                if set(n.strip() for n in names) - {
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                }:
                    raise ValueError(report)


if __name__ == "__main__":
    check(int(sys.argv[1]), sys.argv[2:])
