"""Rebuild the packed literals and compare their exact bytes with the Lean input."""

# Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
from __future__ import annotations

import argparse
from pathlib import Path

from check import Example, load, require


def constants(base: Example) -> bytes:
    result = bytearray()
    for name, width, values in (
        ("fullTable", 100, base.graph),
        ("pairedTable", 7, base.mate),
    ):
        require(all(0 <= v < 1 << width for v in values), "entry exceeds width")
        table = sum(v << (width * i) for i, v in enumerate(values))
        result.extend(f"private def {name} : ℕ :=\n  {hex(table)}\n\n".encode())
    return bytes(result)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="write both definitions")
    directory = Path(__file__).parent
    data = constants(load(directory / "certificate.json"))
    if parser.parse_args().emit:
        print(data.decode(), end="")
    else:
        require(
            (directory / "Majority.lean").read_bytes().count(data) == 1,
            "packed literals differ from certificate",
        )
        print("The Lean rows and mates match the checked certificate.")


if __name__ == "__main__":
    main()
