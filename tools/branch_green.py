"""Separate the two W(3,12) searches into small kernel computations.

Alexander Richard Towell with Shannon (Codex, GPT-6).
The inputs are the earlier W(3,12) proof at fe74fb8 and a finite list of
early splits per window. Both sides of every listed split are checked.
The remaining search is computed directly by the Lean kernel.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from greedy_green import Case
from greedy_green import render as single_case


def rewrite(template: Path) -> str:
    doc = template.read_text()
    intro = (
        doc[: doc.index("This revision encodes")]
        + """This revision computes both finite searches by recursion. It adapts the
mask lemmas and window arguments in PanPapag's proof (#3245), as revised
by eltociear and in our earlier submission (#325195), Apache-2.0.

The heuristic looks for short lists of options with a packed convolution
using one vote for each allowed position and five more for each red point.
It suggests a progression and a split. Every forced move requires the
actual singleton test. A contradiction requires an empty intersection.
All remaining decisions check both colors. No table of branches is needed.

"""
        + doc[doc.index("An avoiding coloring") : doc.index("namespace OMA.Window131")]
    )
    intro = intro.replace(
        "Both finite search plans are those of the original proof. Each leaf is checked by reduction in the Lean kernel.",
        "Each search is checked by reduction in the Lean kernel.",
    )
    s = intro
    for n, ns, until in (
        (131, "OMA.Window131", "namespace OMA.W312"),
        (134, "OMA.W312", None),
    ):
        module = doc[
            doc.index("namespace " + ns) : doc.index(until) if until else len(doc)
        ]
        s += module[: module.index("private def NoTriple")]
        kernel = single_case(template, Case(12, n, 0, "", 5))
        engine = kernel[
            kernel.index("private def NoTriple") : kernel.index(
                "private def emptyMarks"
            )
        ]
        s += engine
        s += module[
            module.index("private def initial") : module.index(
                "private theorem complete"
            )
        ]
        s += """
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
private theorem complete : Closed initial :=
  visit_sound 56 initial (by decide +kernel)

"""
        s += module[module.index("private def Mono (") :]
    s = s.replace("/-!", "/-").replace(
        "convert he using 2 <;> omega", "convert he using 2\n  omega"
    )
    if "certify" in s or "fromBits" in s:
        raise ValueError()
    return s


@dataclass(frozen=True)
class Leaf:
    size: int


@dataclass(frozen=True)
class Fork:
    size: int
    point: int
    red: Tree
    blue: Tree


Tree = Leaf | Fork


def decode(obj: object, n: int) -> Tree:
    match obj:
        case [int(t)] if 0 < t <= 20000:
            return Leaf(t)
        case [int(t), int(p), r, b] if 0 <= p < n:
            red, blue = decode(r, n), decode(b, n)
            if not red.size + blue.size <= t <= red.size + blue.size + 1:
                raise ValueError((n, p, t))
            return Fork(t, p, red, blue)
    raise ValueError(n)


FORK = """private theorem fork {s : State} (p : Nat)
    (a : Closed (leftStep s p)) (b : Closed (rightStep s p)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases hp : R p
  · exact a R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
  · exact b R bound hn hit hs (erase_safe ha hp)

-- Each terminal lemma runs the search on one part of the tree. This
-- bounds the memory used by an individual call to the kernel.
"""


def term(t: Tree, depth: int = 1) -> str:
    if isinstance(t, Leaf):
        return "visit_sound 56 _ (by decide +kernel)"
    indent = "\n" + "  " * (depth + 1)
    left = term(t.red, depth + 1)
    right = term(t.blue, depth + 1)
    return f"fork {t.point}" + indent + f"({left})" + indent + f"({right})"


def proof(t: Tree) -> str:
    return f"""set_option maxHeartbeats 48000000 in
set_option maxRecDepth 4096 in
private theorem complete : Closed initial :=
  {term(t)}

"""


def central(n: int, slots: int) -> str:
    def band(a: int, b: int) -> str:
        return hex(sum(1 << (7 * i) for i in range(a, b)))

    return f"""-- When several choices survive, prefer successively wider central bands.
private def choose (s : State) (slot rest : Nat) : Nat :=
  let a := bif Nat.ble slot {slots - 1} then rest else Nat.xor s.1.2 s.2
  let x := Nat.land a {band(3 * n // 8, 5 * n // 8)}
  let y := Nat.land a {band(n // 3, 2 * n // 3)}
  let z := Nat.land a {band(n // 4, 3 * n // 4)}
  pointIndex (bif !(Nat.beq x 0) then x else
    bif !(Nat.beq y 0) then y else
    bif !(Nat.beq z 0) then z else a)

"""


def turn(s: str, n: int, tree: Tree) -> str:
    lo = s.index("-- Prefer an unset")
    hi = s.index("private def visit :", lo)
    s = s[:lo] + central(n, n * ((n - 1) // 11)) + s[hi:]
    lo = s.index("set_option maxHeartbeats 32000000 in")
    hi = s.index("private def Mono (", lo)
    s = s[:lo] + FORK + "\n" + proof(tree) + s[hi:]
    s = s.replace("(a + 5 * red)", "(Nat.add a (Nat.mul 5 red))")
    s = s.replace("(high + 1 * slots)", "(Nat.add high slots)")
    for i in range(2, 6):
        s = s.replace(f"(high + {i} * slots)", f"(Nat.add high (Nat.mul {i} slots))")
    return s


def render(template: Path, directory: Path) -> str:
    text = rewrite(template)
    text = text.replace(
        "No table of branches is needed.",
        "Only the outer splits are written out to limit peak memory.",
    ).replace(
        "This revision computes both finite searches by recursion.",
        "This revision computes both finite searches in small parts.",
    )
    start = text.index("namespace OMA.Window131")
    break_at = text.index("namespace OMA.W312")
    parts = [text[:start]]
    for n, part in ((131, text[start:break_at]), (134, text[break_at:])):
        tree = decode(json.loads((directory / f"{n}.json").read_bytes()), n)
        parts.append(turn(part, n, tree))
    return "".join(parts)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("template", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument("destination", type=Path)
    args = ap.parse_args()
    s = render(args.template, args.directory)
    args.destination.parent.mkdir(parents=True, exist_ok=True)
    with args.destination.open("x", encoding="utf-8") as f:
        f.write(s)
    print(len(s.encode()), sha256(s.encode()).hexdigest())
