#!/bin/bash
# Run from a pinned Formal Conjectures environment with its Mathlib and FormalConjecturesUtil built.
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
    lake env bash "$base/replay-lean.sh" --within "$work"
    exit
fi
[[ $# == 2 && $1 == --within ]]
work=$2
fcbase=$PWD
lean --version
modules=(Amplitude Phase Five Rectangle Control Grid Inverse Localize Count Block Integral Upstream Audit)
export LEAN_PATH="$work:$LEAN_PATH"
src=FormalConjectures/Arxiv/2607.05739/TanArctanSum
test -z "$(git status --porcelain -- "$src.lean" lean-toolchain lake-manifest.json)"
# Only the bridge imports the upstream problem file. Compile the pinned source
# freshly. Admitted theorems there cannot pass the final dependency audit.
for mod in "${modules[@]}"; do
    if [[ $mod == Upstream ]]; then
        mkdir -p "$work/$(dirname "$src")"
        echo "checking $src"
        lean -j1 -s49152 --root="$fcbase" -o "$work/$src.olean" "$fcbase/$src.lean"
    fi
    echo "checking $mod"
    cp "$base/$mod.lean" "$work/$mod.lean"
    lean -j1 -s49152 --root="$work" -o "$work/$mod.olean" "$work/$mod.lean"
done
