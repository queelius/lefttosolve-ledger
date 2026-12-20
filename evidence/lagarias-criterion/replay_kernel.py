"""Recheck the compiled modules with Lean's own kernel through leanchecker."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, asdict
from enum import StrEnum
import json, os, subprocess, sys
from pathlib import Path
from time import monotonic


class Mode(StrEnum):
    MODULE = "module"
    FRESH = "fresh"


@dataclass(frozen=True)
class Replay:
    module: str
    mode: Mode
    seconds: float
    code: int


def run(target: str, mode: Mode = Mode.MODULE) -> Replay:
    if not Path(target + ".olean").is_file():
        raise FileNotFoundError(target)
    cmd = ["leanchecker", "-v"]
    if mode == Mode.FRESH:
        cmd.append("--fresh")
    cmd.append(target)
    start = monotonic()
    result = subprocess.run(
        cmd, capture_output=True, text=True, env=dict(os.environ, LEAN_NUM_THREADS="1")
    )
    record = Replay(target, mode, round(monotonic() - start, 2), result.returncode)
    dest = Path("checks") / f"replay-{mode}-{target}.json"
    dest.write_text(
        json.dumps(
            {"result": asdict(record), "out": result.stdout, "err": result.stderr}
        )
        + "\n"
    )
    print(mode, target, record.seconds, result.returncode, flush=True)
    if result.returncode:
        print((result.stderr + result.stdout)[:800], flush=True)
    return record


def replay(jobs: int, options: list[str]) -> None:
    leaf = json.loads(Path("manifest.json").read_bytes())["modules"]
    keys = ["Steps", *leaf, "Joined", "Exact"]
    order = sorted(keys, key=lambda key: -Path(key + ".lean").stat().st_size)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(run, order))
    if any(r.code for r in results):
        raise SystemExit(4)
    if "--fresh" in options:
        if run("Joined", Mode.FRESH).code:
            raise SystemExit(5)


if __name__ == "__main__":
    replay(int(sys.argv[1]), sys.argv[2:])
