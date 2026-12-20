#!/usr/bin/env bash
# Run in a clean copy with Lean 4.33.1 and the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
: "${OMA_FC:?Set OMA_FC to the absolute path of the Formal Conjectures checkout}"
export ROOT="$PWD"
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir build
python3 check.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror permute.cpp -o build/permute
(
  cd build
  python3 ../plan.py 25 10 11 reproduced.jsonl
  sed -n '21,22p' ../run1/r25.jsonl > expected.jsonl
  diff -u expected.jsonl reproduced.jsonl
  cp ../Shifts25.lean .
)
cd "$OMA_FC"
lake env bash -c '
  set -eu
  cd "$ROOT/build"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  sha256sum Shifts25.lean
  lean -j1 --json -o Shifts25.olean Shifts25.lean > Shifts25.jsonl
  python3 ../audit.py Shifts25.jsonl
  leanchecker -v Shifts25
'
