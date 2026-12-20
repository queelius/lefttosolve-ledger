"""Make the seven-bit-field certificate from the reviewed prefix proof.

Alexander Richard Towell with Shannon (Codex, GPT-6).
Original certificate and contributor credits are in the Lean file.
First run pack_green_3_12.py on the upstream version from a673e1c4a00b.
Run this script on that intermediate file to reproduce the final proof.
Both encoders act only on known versions. The Lean proof checks every hint.
"""

from __future__ import annotations
import argparse
from functools import cache
from hashlib import sha256
from pathlib import Path
from dataclasses import dataclass
import re

SOURCE = "2e471c75353d2be79384f2bd861d533320f169990becd16aa21c02e740067b02"


def pattern(t: str) -> str:
    # Both original windows share the convolution.
    values = re.findall(r"^private def convolution .+$", t, re.M)
    if len(values) != 2 or values[0] != values[1]:
        raise ValueError("Expected a shared convolution")
    conv = values[0]
    t = t.replace(conv + "\n", "")
    t = re.sub(
        r"^private def bases : Array Nat := #\[.*\]$",
        conv
        + """
private def base (d : Nat) : Nat :=
  (convolution >>> (1215 * (d-1))) % (1 <<< 1215)
""",
        t,
        flags=re.M,
    )
    t = (
        t.replace("bases[d-1]!", "(base d)")
        .replace("bases[0]!", "(base 1)")
        .replace("bases[d.val-1]!", "(base d.val)")
    )
    return t


@cache
def modulus(width: int, n: int) -> int:
    # Distinct powers give a perfect hash for a field position.
    for m in range(n, 4 * n + 90):
        if m % 2 and len({pow(2, i * width, m) for i in range(n)}) == n:
            return m
    raise ValueError((width, n))


def lookup(
    digits: int, high: int, size: int, width: int, values: dict[int, int]
) -> str:
    # x xor (x-1) isolates a prefix of ones through the lowest set bit.
    m = modulus(digits, size)
    table = 0
    for i, v in values.items():
        j = (pow(2, i * digits + high + 1, m) - 1) % m
        table |= v << (j * width)
    for i, v in values.items():
        x = 1 << (digits * i + high)
        if (table >> (width * ((x ^ (x - 1)) % m))) % (1 << width) != v:
            raise ValueError((i, v))
    return f"  (({hex(table)} : Nat) >>> ({width}*((x ^^^ (x-1))%{m}))) % {1 << width}"


@dataclass(frozen=True)
class Window:
    n: int
    red: int
    allowed: int

    @classmethod
    def parse(cls, block: str) -> Window:
        (pair,) = re.findall(r"initial = fromBits (0x[0-9a-f]+) (0x[0-9a-f]+)", block)
        red, allowed = (int(word, 16) for word in pair)
        if red.bit_count() != 1 or not (allowed & red):
            raise ValueError(pair)
        return cls(allowed.bit_length(), red.bit_length() - 1, allowed)

    def mask(self, width: int) -> int:
        return sum(1 << (width * i) for i in range(self.n) if self.allowed >> i & 1)


def adapt(t: str, digits: int) -> str:
    window = Window.parse(t)
    n = window.n
    red = window.red

    def change(old: str, new: str) -> None:
        nonlocal t
        if old not in t:
            raise ValueError(old)
        t = t.replace(old, new)

    def subst(regex: str, replacement: str) -> None:
        nonlocal t
        t, c = re.subn(regex, replacement, t, flags=re.M)
        if c != 1:
            raise ValueError(regex)

    dmax = (n - 1) // 11
    shift = digits * 135
    mask = window.mask(digits)
    prior = hex(window.mask(9))
    if t.count(prior) != 2:
        raise ValueError("Unexpected count of initial masks")
    change(prior, hex(mask))
    slots = {
        135 * (d - 1) + end: ((end - 11 * d) * dmax + d - 1)
        for d in range(1, dmax + 1)
        for end in range(11 * d, n)
    }
    for slot, value in slots.items():
        d = value % dmax + 1
        start = (value // dmax) % (n - 11 * d)
        if 135 * (d - 1) + start + 11 * d != slot:
            raise ValueError((slot, value))
    convolution = sum(
        1 << (digits * (135 * (d - 1) + j * d))
        for d in range(1, dmax + 1)
        for j in range(12)
    )
    flags = sum(1 << (digits * i) for i in slots)
    subst(
        r"^private def convolution : Nat := 0x\w+$",
        "private def convolution : Nat := " + hex(convolution),
    )
    subst(
        r"^private def slots : Nat := 0x\w+$",
        "private def slots : Nat := " + hex(flags),
    )
    subst(
        r"^private def initial : State := .*$",
        f"private def initial : State := ((mark {red}, {hex(mask)}), 1 <<< {digits * red})",
    )
    change("slots <<< 8", f"slots <<< {digits - 1}")
    change("slots * 511", f"slots * {(1 << digits) - 1}")
    change("a ||| bonus", "a + bonus")
    change("12 <<< (9*p)", "1 <<< (9*p)")
    change("12 * boardMask", "boardMask")
    change("9*", f"{digits}*")
    change("18*", f"{digits * 2}*")
    change(">>> 1206", f">>> {digits * 134}")
    change("(1215 * (d-1))) % (1 <<< 1215)", f"({shift} * (d-1))) % (1 <<< {shift})")
    subst(
        r"^private def pointIndex .*\n  .+$",
        "private def pointIndex (x : Nat) : Nat :=\n"
        + lookup(digits, 0, 135, 8, {i: i for i in range(135)}),
    )
    subst(
        r"^private def slotIndex .*\n  .+$",
        "private def slotIndex (x : Nat) : Nat :=\n"
        + lookup(digits, digits - 1, max(slots) + 1, 11, slots),
    )
    subst(
        r"^private def pattern .*\n  .+\n  .+\n  .+$",
        f"""private def pattern (i : Nat) : Nat :=
  let d := i%{dmax}+1
  (base d) <<< ({digits}*((i/{dmax})%({n}-11*d)))""",
    )
    subst(
        r"^  dsimp only \[pattern\]\n  split\n  · apply hit_at.*\n  · simpa using hit_at.*$",
        f"""  dsimp only [pattern]
  have hd := Nat.mod_lt i (show 0 < {dmax} by omega)
  have ha := Nat.mod_lt (i/{dmax}) (show 0 < {n}-11*(i%{dmax}+1) by omega)
  apply hit_at hn <;> omega""",
    )
    change("∀ d : Fin 13,", f"∀ d : Fin {dmax + 1},")
    change("base-512 digits", f"base-{1 << digits} digits")
    change("a bonus of twelve", "one extra vote")
    return t


def full(t: str, digits: int) -> str:
    a, b = pattern(t).split("end OMA.Window131")
    return adapt(a, digits) + "end OMA.Window131" + adapt(b, digits)


# Each window uses exactly the same recursive verification and proof by induction.
# The reader need not trust any instruction on the tape, including the forced index.
VISITOR = """private def visit (leaves : Array {s // Closed s}) (tape : Nat) :
    Nat → Nat → State → Nat
  | 0, _, _ => 0
  | fuel+1, i, s =>
    let slot := forced s.1.2 s.2
    if slot < 1620 then
      let rest := pattern slot &&& s.1.2
      if rest = 0 then i+1 else
        let p := pointIndex rest
        if rest = (1 <<< (7*p)) then visit leaves tape fuel i (leftStep s p) else 0
    else
      let op := word tape i
      if op < 135 then
        let next := visit leaves tape fuel (advance tape i) (leftStep s op)
        if next = 0 then 0 else visit leaves tape fuel (next-1) (rightStep s op)
      else if matchGate leaves (op-135) s then advance tape i + 1 else 0

private lemma visit_sound {tape : Nat} (leaves : Array {s // Closed s})
    (fuel i : Nat) (s : State) (hw : visit leaves tape fuel i s ≠ 0) : Closed s := by
  induction fuel generalizing i s with
  | zero => simp [visit] at hw
  | succ fuel ih =>
    simp only [visit] at hw
    split at hw
    · intro R bound hn hit hs ha
      let slot := forced s.1.2 s.2
      obtain ⟨t,hbit,ht⟩ := hit slot
      have hr : (pattern slot &&& s.1.2).testBit (7*t) = true := by simp [hbit, ha t ht]
      split at hw
      · rename_i hz
        change pattern slot &&& s.1.2 = 0 at hz
        simp [hz] at hr
      · split at hw
        · rename_i hsingle
          let p := pointIndex (pattern slot &&& s.1.2)
          change pattern slot &&& s.1.2 = 1 <<< (7*p) at hsingle
          rw [hsingle, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hr
          have hp : R p := (show t = p by have := of_decide_eq_true hr; omega) ▸ ht
          exact ih _ _ hw R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
        · contradiction
    · split at hw
      · intro R bound hn hit hs ha
        split at hw
        · contradiction
        · rename_i hleft
          by_cases hp : R (word tape i)
          · exact ih _ _ hleft R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
          · exact ih _ _ hw R bound hn hit hs (erase_safe ha hp)
      · split at hw
        · rename_i he
          exact gate_sound leaves _ s he
        · contradiction

"""


def late(t: str) -> str:
    changed, count = re.subn(
        r"private def visit \(.*?(?=private lemma certify)",
        lambda _: VISITOR,
        t,
        flags=re.S,
    )
    if count != 2:
        raise ValueError("Expected a visit function in each window")
    return changed


def nat(t: str) -> str:
    return (
        t.replace(
            "let sums := ((a + bonus) * convolution) &&& fieldMask",
            "let sums := Nat.land (Nat.mul (Nat.add a bonus) convolution) fieldMask",
        )
        .replace(
            "let z := (high - sums) &&& high",
            "let z := Nat.land (Nat.sub high sums) high",
        )
        .replace(
            "let o := ((high + slots) - sums) &&& high",
            "let o := Nat.land (Nat.sub (Nat.add high slots) sums) high",
        )
        .replace("if z != 0 then", "bif !(Nat.beq z 0) then")
        .replace("if o != 0 then", "bif !(Nat.beq o 0) then")
        .replace("let x := tape >>> i", "let x := Nat.shiftRight tape i")
        .replace("let k := x % 64", "let k := Nat.mod x 64")
        .replace("if k < 40 then", "bif Nat.ble k 39 then")
        .replace("if k < 54 then", "bif Nat.ble k 53 then")
        .replace("if k < 60 then", "bif Nat.ble k 59 then")
        .replace(
            "let k := (tape >>> i) % 64", "let k := Nat.mod (Nat.shiftRight tape i) 64"
        )
    )


def assemble(source: Path, out: Path) -> None:
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != SOURCE:
        raise ValueError("Input must be the reviewed six-bit-prefix version")
    t = raw.decode()
    new = nat(late(full(t, 7)))
    new = new.replace(
        "The search plans and underlying proof are due to the original contributors.",
        """The search plans and underlying proof are due to the original contributors.

In this revision we try the forced move before decoding any hint, and
read progression masks directly from the convolution. In base 128 each
allowed point contributes one vote and a selected point one extra vote.
A 12-term progression receives at most 24 votes. The forced-move oracle
is untrusted. Its proposed progression is checked for an empty or singleton
intersection, and hit_all holds for every decoded index.""",
    )
    new = new.replace(
        "Both finite search plans were generated\nafresh.",
        "Both finite search plans are those of the original proof.",
    )
    if new.count("  certify 0x") != 396:
        raise ValueError("Missing certificate chunks")
    if (
        sha256(new.encode()).hexdigest()
        != "76a61fccb62262402829e2fbc52ee29c57268561b9953441fbbca2c674071f9f"
    ):
        raise ValueError("Output differs from the checked revision")
    if source.resolve() == out.resolve() or (out.exists() and out.samefile(source)):
        raise ValueError("Use a distinct output path")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(new)
    print(out.stat().st_size, sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    assemble(args.source, args.destination)
