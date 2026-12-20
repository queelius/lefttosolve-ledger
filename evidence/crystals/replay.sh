#!/bin/bash
# Run from the directory containing the three JSONL logs.
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
work=$(mktemp -d "${TMPDIR:-/tmp}/crystals.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp audit.py crystals.py exact.py replay.py test_crystals.py check_wheel.py \
    scan60.jsonl scan70.jsonl scan80.jsonl survivors80.json \
    row_sieve.cpp wheel_sieve.cpp "$work"
cd "$work"
g++ --version | head -1
python3 --version
for unit in row_sieve wheel_sieve
do
    g++ -std=c++20 -O3 -march=native -fopenmp -Wall -Wextra -Wpedantic "$unit.cpp" -o row_sieve
    python3 -B -m unittest -v test_crystals
done
python3 -B -m unittest -v check_wheel
python3 -Bu replay.py "$@"
