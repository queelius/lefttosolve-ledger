#!/usr/bin/env python3
import collections
import os
import re

SYNC = "/tmp/mo436279_sync"
PARTS = [
    "part1_omega_eq4.lean",
    "part2_eq5.lean",
    "part3a_watson.lean",
    "part3b_ex9.lean",
    "part3c_helpers.lean",
    "part3d_lim_ex9.lean",
    "part4a_watson_fourier.lean",
    "part4b_digamma_eq6.lean",
]

UNUSED_DECLS = {
    "poch_mono",
    "poch_two_mul_one",
    "Omega_perm_be",
    "sub_nat_not_neg_nat_of_Ioo",
    "hasDerivAt_Gamma_comp_affine",
}

SKIP_OPEN_NAMES = {
    "zero", "one", "add", "mul", "sub", "div", "pow", "abs", "min", "max",
    "le", "lt", "eq", "ne", "mem", "map", "sum", "prod", "succ", "pred",
    "cast", "univ", "empty", "inter", "union", "diff", "compl", "image",
    "preimage", "range_succ", "cast_add", "cast_one", "cast_zero", "cast_mul",
    "cast_sub", "cast_pos", "cast_lt", "cast_le", "cast_ne_zero", "ceil",
    "floor", "le_ceil", "le_of_ceil_le", "sqrt", "indicator", "pi",
    "norm_eq_abs", "abs_of_nonneg", "abs_of_pos", "abs_of_neg",
}


def strip_comments(src: str) -> str:
    assert '"' not in src, "Unexpected double quote in source!"
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                i += 2
            elif src[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        else:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    assert depth == 0, "Unclosed block comment!"
    return "".join(out)


def extract_body(part_name: str, text: str) -> tuple[str, str]:
    lines = text.splitlines()
    ns_idx = None
    end_idx = None
    for idx, line in enumerate(lines):
        if line.strip() == "namespace MO436279" and ns_idx is None:
            ns_idx = idx
        if line.strip() == "end MO436279":
            end_idx = idx
    assert ns_idx is not None and end_idx is not None, f"Missing namespace in {part_name}"
    body_lines = []
    for line in lines[ns_idx + 1 : end_idx]:
        st = line.strip()
        if st in (
            "open OMA.S_mo_436279",
            "open scoped BigOperators",
            "open Filter Topology",
            "open Filter Topology MeasureTheory",
            "open MeasureTheory",
        ):
            continue
        body_lines.append(line)
    epilogue = "\n".join(lines[end_idx + 1 :]).strip()
    return "\n".join(body_lines), epilogue


def drop_unused_decls(lines: list[str]) -> list[str]:
    chunks = []
    cur = []
    for l in lines:
        if not l.startswith(" ") and l.strip() and cur:
            chunks.append(cur)
            cur = [l]
        else:
            cur.append(l)
    if cur:
        chunks.append(cur)

    kept = []
    dropped = []
    for ch in chunks:
        decl_name = None
        for line in ch[:3]:
            m = re.match(r"^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\x27]+)", line)
            if m:
                decl_name = m.group(1)
                break
        if decl_name in UNUSED_DECLS:
            dropped.append(decl_name)
        else:
            kept.extend(ch)
    print(f"Dropped unused decls ({len(dropped)}): {dropped}")
    return kept


def choose_safe_opens(raw: str) -> dict[str, list[str]]:
    safe_opens: dict[str, list[str]] = {}
    for mod in ["Real", "Finset", "Nat", "Set", "ENNReal"]:
        ms = re.findall(rf"(?<!\.)\b{mod}\.([A-Za-z0-9_\x27]+)(?![A-Za-z0-9_\x27\.])", raw)
        c = collections.Counter(ms)
        chosen = []
        for name, cnt in c.most_common():
            if name in SKIP_OPEN_NAMES:
                continue
            if re.search(rf"(?<!\.)\b{re.escape(name)}\b", raw):
                continue
            if any(name in v for v in safe_opens.values()):
                continue
            # Only skip if another OPENED namespace qualifies the same leaf name
            other_qual = re.findall(rf"\b([A-Za-z0-9_]+)\.{re.escape(name)}\b", raw)
            if any(om != mod and om in safe_opens for om in other_qual):
                continue
            save = cnt * (len(mod) + 1) - (len(name) + 1)
            if save > 15:
                chosen.append(name)
        safe_opens[mod] = chosen
    return safe_opens


def compact_line(line: str, safe_opens: dict[str, list[str]]) -> str:
    ind = len(line) - len(line.lstrip(" "))
    # Rigid shift: preserves ALL relative column differences among indented lines!
    new_ind = ind - 1 if ind >= 2 else ind
    body = line[ind:].rstrip()
    if not body:
        return ""
    body = re.sub(r"  +", " ", body)
    for mod, names in safe_opens.items():
        if names:
            pat = r"(?<!\.)\b" + mod + r"\.(" + "|".join(re.escape(n) for n in names) + r")(?![A-Za-z0-9_\x27\.])"
            body = re.sub(pat, r"\1", body)
    # Replace ℝ -> X ONLY (keep ℕ verbatim for omega!)
    body = body.replace("ℝ", "X")
    # ULTRA-SAFE spacing tightening:
    # - Keep spaces around '→' (avoids →g, →l, etc.), '≤'/'≥' before letters (avoids ≤s), '<', '>', '-'
    # - Keep ALL spaces adjacent to `|` (avoids |*, |+, etc.), `/ -` (avoids /-), `_ =`
    body = body.replace(" := ", ":=").replace(" => ", "=>")
    body = body.replace(" ≠ ", "≠").replace(" ↔ ", "↔").replace(" ∧ ", "∧").replace(" ∨ ", "∨")
    body = body.replace(" ∈ ", "∈").replace(" ∉ ", "∉")
    body = re.sub(r"(?<!\|) ≤ (?![a-zA-Z|])", "≤", body)
    body = re.sub(r"(?<!\|) ≥ (?![a-zA-Z|])", "≥", body)
    body = body.replace(", ", ",").replace("; ", ";")
    body = re.sub(r"(?<![:=|]) : (?![:=|])", ":", body)
    body = re.sub(r"(?<![|_]) = (?!\|)", "=", body)
    body = re.sub(r"(?<!\|) \+ (?!\|)", "+", body)
    body = re.sub(r"(?<!\|) \* (?!\|)", "*", body)
    body = re.sub(r"(?<!\|) \^ (?!\|)", "^", body)
    body = re.sub(r"(?<!\|) / (?![-|])", "/", body)
    return " " * new_ind + body


def main():
    comp_bodies = []
    epilogues = []
    for pname in PARTS:
        src = open(os.path.join(SYNC, pname), encoding="utf-8").read()
        assert '"' not in src, f"Double quote in {pname}!"
        no_comm = strip_comments(src)
        body, epi = extract_body(pname, no_comm)
        comp_bodies.append(body)
        if epi:
            epilogues.append(epi)

    raw_body_lines = []
    for b in comp_bodies:
        for line in b.splitlines():
            if line.strip():
                raw_body_lines.append(line.rstrip())

    filtered_lines = drop_unused_decls(raw_body_lines)
    joined_check = "\n".join(filtered_lines)
    assert not re.findall(r"(?<!\.)\bX\b", joined_check), "Unexpected X"
    assert not re.findall(r"[A-Za-z0-9_\x27]ℝ|ℝ[A-Za-z0-9_\x27]", joined_check), "Adjacent ident to ℝ"

    safe_opens = choose_safe_opens(joined_check)
    for mod, names in safe_opens.items():
        print(f"open {mod} ({len(names)}): {' '.join(names[:10])}{' ...' if len(names) > 10 else ''}")

    comp_lines = [compact_line(l, safe_opens) for l in filtered_lines]

    comp_header = [
        "import OMAStatements.S_mo_436279",
        "open scoped BigOperators",
        "open Filter Topology MeasureTheory",
    ]
    for mod, names in safe_opens.items():
        if names:
            comp_header.append(f"open {mod} ({' '.join(names)})")
    comp_header += [
        "namespace MO436279",
        "open OMA.S_mo_436279",
        "abbrev X:=ℝ",
    ]
    epi_lines = [l.rstrip() for epi in epilogues for l in epi.splitlines() if l.strip()]

    comp_full = "\n".join(comp_header + comp_lines + ["end MO436279"] + epi_lines) + "\n"
    out_path = os.path.join(SYNC, "mo-436279.lean")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(comp_full)

    bsize = len(comp_full.encode("utf-8"))
    print(f"compacted: {bsize:,} bytes ({bsize/1024:.2f} KiB, margin below 512 KiB: {524288 - bsize:,} bytes, {len(comp_full.splitlines()):,} lines)")
    assert '"' not in comp_full, "Double quote in compacted output!"
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", comp_full), "Forbidden token!"
    assert bsize <= 524288, f"Still over 512 KiB by {bsize - 524288} bytes!"


if __name__ == "__main__":
    main()
