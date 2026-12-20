"""Combine the exact R3 reduction with the proof for repeated neighbors."""

from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

EXPECTED = "fa0b42a2f8826ea8db11940644c1a25ad5a59faf23acfe5a01b4a7ba57dcec02"


def compose(reduction: Path, here: Path) -> str:
    raw = reduction.read_bytes()
    if sha256(raw).hexdigest() != EXPECTED:
        raise ValueError("Unexpected version of the original reduction")
    return "\n".join((raw.decode(), "", (here / "Forest.part").read_text()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reduction", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    text = compose(args.reduction, Path(__file__).resolve().parent)
    with args.destination.open("x", encoding="utf-8") as output:
        output.write("import Repeated\n" + text)
