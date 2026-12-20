#!/bin/bash
# Use the pinned checkout as a Lean environment only. The proof imports Mathlib.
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
lean --version
check() {
    src=$base/$1
    shift
    cp "$src" "$work/Check.lean"
    python3 - "$work/Check.lean" "$@" <<'PY'
from pathlib import Path
import sys
targets=sys.argv[2:]
if not targets or len(set(targets))!=len(targets):
    raise ValueError(targets)
with Path(sys.argv[1]).open('a') as f:
    for name in targets:
        f.write("""
open Lean in
run_cmd do
  let name := ``ThinJoins."""+name+"""
  let deps ← Lean.collectAxioms name
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  unless deps.all (permitted.contains ·) && permitted.all (deps.contains ·) do
    throwError "unexpected dependencies of {name}: {deps}"
  logInfo m!"checked {name} with {deps}"
""")
PY
    lean -j1 -s32768 --root="$work" "$work/Check.lean"
}
python3 -B "$base/lean_data.py"
check Majority.lean same_label obstruction codegree_obstruction \
    Template.rigid Example.witness Example.triangle_free
echo 'All six declarations checked'
