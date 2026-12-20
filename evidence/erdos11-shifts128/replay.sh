#!/usr/bin/env bash
# Use a clean copy with Lean 4.33.1 and the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
: "${OMA_FC:?Set OMA_FC to the absolute path of the Formal Conjectures checkout}"
export ROOT="$PWD" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir build
python3 check.py
for program in permute extend three; do
  g++ -std=c++20 -O3 -Wall -Wextra -Werror "$program.cpp" -o "build/$program"
done
(
  cd build
  python3 ../plan.py 25 10 11 reproduced.jsonl
  sed -n '21,22p' ../run1/r25.jsonl > expected.jsonl
  diff -u expected.jsonl reproduced.jsonl
  python3 ../plan.py 25 80 81 reproduced80.jsonl
  sed -n '97,98p' ../run2/r25.jsonl > expected80.jsonl
  diff -u expected80.jsonl reproduced80.jsonl
  python3 ../extend.py 20 0 1 prime20.jsonl --fixture ../mod7_20.json
  python3 ../extend.py 23 0 1 prime23.jsonl
  python3 ../confirm.py
  for index in 4853 5014 5464; do
    rank=2
    if [ "$index" = 5464 ]; then rank=3; fi
    python3 ../holes.py 26 "$rank" "$index" "$((index+1))" "trial-$index.jsonl"
    cmp "trial-$index.jsonl" "../checks/trial-$index.jsonl"
  done
  cp ../{Shifts25,Prime25,Mod7Prime20,Mod7Prime23,Positive26,Both26,Third26}.lean .
)
cd "$OMA_FC"
lake env bash -c '
  set -euo pipefail
  cd "$ROOT/build"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  for mod in Shifts25 Prime25 Mod7Prime20 Mod7Prime23 Positive26 Both26 Third26; do
    sha256sum "$mod.lean"
    lean -j1 --json -o "$mod.olean" "$mod.lean" > "$mod.jsonl"
    if [ "$mod" = Positive26 ]; then
      python3 ../audit.py "$mod.jsonl" --at-zero
    elif [ "$mod" = Shifts25 ] || [ "$mod" = Both26 ] || [ "$mod" = Third26 ]; then
      python3 ../audit.py "$mod.jsonl"
    else
      python3 ../audit.py "$mod.jsonl" --prime
    fi
    leanchecker -v "$mod"
  done
'
