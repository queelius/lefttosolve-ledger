#!/bin/bash
# Pass a pre-built Formal Conjectures checkout. Only its pinned Mathlib is imported.
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd)
fc=9097e2f90e66d2f6244209cb1c07f7120d17ec53
lib=0df444a360eaa60ab8c11dca51a86af692955474
if [[ $# == 1 ]]; then
    cd -- "$1"
    [[ $(git rev-parse HEAD) == "$fc" ]]
    python3 - "$lib" <<'PY'
import json
import sys
from pathlib import Path
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
mathlib, = [p for p in packages if p["name"]=="mathlib"]
if mathlib["rev"]!=sys.argv[1]:
    raise ValueError(mathlib["rev"])
print("Mathlib",mathlib["rev"])
PY
    echo "Formal Conjectures $fc"
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    unset LEAN_PATH
    lake env bash "$base/replay-lean.sh" --within "$work"
    exit
fi
[[ $# == 2 && $1 == --within ]]
work=$2
lean --version
ulimit -s 524288
modules=(EMoment EColumns ELattice EMidpoint EApprox ESmall EWindow EIndex BBands BScale ERootGaps GapAudit EDenominators DenomAudit)
export LEAN_PATH="$work:$LEAN_PATH"
test -z "$(git status --porcelain -- lean-toolchain lake-manifest.json)"
for mod in "${modules[@]}"; do
    echo "checking $mod"
    if [[ $mod == ERootGaps || $mod == GapAudit || $mod == EDenominators || $mod == DenomAudit ]]; then
        cp "$base/$mod.lean" "$work/$mod.lean"
    elif [[ $mod == E* ]]; then
        cp "$base/../erdos314/$mod.lean" "$work/$mod.lean"
    else
        cp "$base/../bobo/$mod.lean" "$work/$mod.lean"
    fi
    lean -j1 -s524288 --root="$work" -o "$work/$mod.olean" "$work/$mod.lean"
done
