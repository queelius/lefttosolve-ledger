#!/bin/bash
# Rebuild the conditional laws, integrate the test functions and check the gaps.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
moments=${1:-../variance/moments.csv}
python3 -B peaks.py "$work" --moments "$moments" --prepare
for section in all high; do
    folder=$work/$section
    g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -fopenmp -I"$folder" grid.cpp -o "$folder/grid"
    (cd "$folder"; ./grid)
done
(cd "$work"; sha256sum -c -) < hashes.txt
python3 -B peaks.py "$work" --moments "$moments" >"$work/levels.csv"
cmp levels.csv "$work/levels.csv"
echo "Verified nineteen ordered integrals, including the finite-window margins."
