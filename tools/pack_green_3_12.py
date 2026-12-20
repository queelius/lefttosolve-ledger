"""Repack the two public search traces in PanPapag's Green14.W_3_12 proof.

Run with Python 3.10 or later, passing the old proof and a new output path.
The input is proofs/Green14.W_3_12.lean at commit
a673e1c4a00b6e1abe911399624e6268e5e17563 of lefttosolve2/open-math-agents.
The output is the first version of PR #325195. For the faster revision,
pass that output to verify_green_3_12.py. Keep the source file intact.

Alexander Richard Towell with Shannon (Codex, GPT-6).
No inference relies on the encoder. Lean verifies each branch, every forced
move and the equality of every reused subtree's state as before.
"""
from __future__ import annotations
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

SOURCE = "48f1ebcaa16f0a84a6f362fc0c60288664e46504cb73d3f75f18e00665aa37fc"
WIDTHS = (6, 7, 8, 10)
BUCKETS = (40, 14, 6, 4)

@dataclass(frozen=True)
class Code:
    bits: int
    width: int

@dataclass(frozen=True)
class Chunk:
    line: int
    ops: bytes
    tail: str

    @staticmethod
    def parse(line: int, text: str) -> Chunk:
        prefix, bracket, rest = text.partition("#[")
        data, end, suffix = rest.partition("]")
        if prefix.strip() != "certify" or not bracket or not end or not suffix.startswith(" #["):
            raise ValueError(f"Invalid certificate row {line+1}")
        words = tuple(int(t, 0) for t in data.split(","))
        # The original decoder reads zero past the end of a tape. Keep all
        # bytes in the final word (including zeroes), then use zero extension.
        return Chunk(line, b"".join(x.to_bytes(64, "little") for x in words), suffix)

@dataclass(frozen=True)
class Codec:
    alphabet: bytes
    codes: tuple[Code, ...]

    @classmethod
    def build(cls, chunks: list[Chunk]) -> Codec:
        counts: Counter[int] = Counter()
        for c in chunks:
            counts.update(c.ops.rstrip(b"\x00"))
        # Map the all-zero code to the old end-of-tape default even if an
        # instruction at zero was stripped from the last word during packing.
        values = [0] + sorted(set(counts) - {0}, key=lambda x: (-counts[x], x))
        table: list[Code] = []
        start = 0
        for width, n in zip(WIDTHS, BUCKETS, strict=True):
            table.extend(Code(lo | (hi << 6), width)
                         for lo in range(start, start+n) for hi in range(1 << (width-6)))
            start += n
        if start != 64 or len(table) < len(values):
            raise ValueError("Invalid prefix table")
        return cls(bytes(values), tuple(table[:len(values)]))

    def encode(self, source: bytes) -> int:
        value = 0
        for op in reversed(source.rstrip(b"\x00")):
            code = self.codes[self.alphabet.index(op)]
            value = (value << code.width) | code.bits
        return value

    def decode(self, value: int, count: int) -> bytes:
        result = bytearray()
        for _ in range(count):
            low = value % 64
            if low < 40:
                rank, width = low, 6
            elif low < 54:
                rank, width = 40+2*(low-40)+(value >> 6) % 2, 7
            elif low < 60:
                rank, width = 68+4*(low-54)+(value >> 6) % 4, 8
            else:
                rank, width = 92+16*(low-60)+(value >> 6) % 16, 10
            result.append(self.alphabet[rank])
            value >>= width
        if value:
            raise ValueError("Unused high bits")
        return bytes(result)

    def lean(self) -> str:
        alphabet = hex(int.from_bytes(self.alphabet, "little"))
        return f"""-- A prefix code read least significant bit first. The first six bits
-- select either a common instruction or a group with 1, 2 or 4 extra bits.
-- The cursor always counts bits. An instruction is a search hint only.
private def advance (tape i : Nat) : Nat :=
  let k := (tape >>> i) % 64
  i + (if k < 40 then 6 else if k < 54 then 7 else if k < 60 then 8 else 10)

private def word (tape i : Nat) : Nat :=
  let x := tape >>> i
  let k := x % 64
  let j := if k < 40 then k
    else if k < 54 then 40 + 2*(k-40) + (x >>> 6) % 2
    else if k < 60 then 68 + 4*(k-54) + (x >>> 6) % 4
    else 92 + 16*(k-60) + (x >>> 6) % 16
  ({alphabet} >>> (8*j)) % 256"""

def repack(source: Path, destination: Path) -> None:
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != SOURCE:
        raise ValueError("Proof input does not match the reviewed upstream version")
    lines = raw.decode().splitlines()
    chunks = [Chunk.parse(idx, line) for idx, line in enumerate(lines)
              if line.strip().startswith("certify #[")]
    codec = Codec.build(chunks)
    for c in chunks:
        tape = codec.encode(c.ops)
        if codec.decode(tape, len(c.ops)) != c.ops:
            raise ValueError(f"Trace mismatch at line {c.line+1}")
        lines[c.line] = f"  certify {hex(tape)}{c.tail}"
    text = "\n".join(lines)+"\n"
    old = next(l for l in lines if l.startswith("private def word "))
    for a, b in [(old,codec.lean()), ("tape : Array Nat", "tape : Nat"),
                 ("then i+2 else","then advance tape i + 1 else"),
                 ("fuel (i+1) (leftStep s op)","fuel (advance tape i) (leftStep s op)"),
                 ("consumes a byte.", "consumes a codeword.")]:
        if not text.count(a):
            raise ValueError(f"No match for {a[:36]}")
        text = text.replace(a,b)
    text = text.replace("# A certificate for W(3,12) = 135",
        """# A certificate for W(3,12) = 135

Alexander Richard Towell (@queelius) with Shannon (Codex, GPT-6).
This revision encodes the split and subtree choices in PanPapag’s proof
(blob d2f6a61bcdc7000b69bbf618dd924eb4106bb258) with a prefix code.
Each chunk is one natural number. The verifier still checks both sides
of every split. Its soundness requires no trust in the encoder or decoder.
The search plans and underlying proof are due to the original contributors.""")
    text = text.replace("The exact value is due to Ahmed, Kullmann and Snevily.",
        "The value was obtained by Landman, Robertson and Culver and is\nrecorded by Ahmed, Kullmann and Snevily.")
    expected = "2e471c75353d2be79384f2bd861d533320f169990becd16aa21c02e740067b02"
    if sha256(text.encode()).hexdigest() != expected:
        raise ValueError("Output differs from the kernel-checked proof")
    if destination.resolve() == source.resolve():
        raise ValueError("Choose a separate output path to preserve the input proof")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as out:
        out.write(text.encode())
    print(f"{len(chunks)} chunks round-tripped, {len(codec.alphabet)} symbols, {len(text.encode())} bytes")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("destination",type=Path)
    args = parser.parse_args()
    repack(args.source,args.destination)
