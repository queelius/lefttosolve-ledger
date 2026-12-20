#!/bin/bash
# Run from this directory with bash replay.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror clebsch.cpp -o "$work/check"
"$work/check" "$work/occupancies.csv" > "$work/independent.csv"
cmp independent.csv "$work/independent.csv"
python3 exact.py < "$work/occupancies.csv" > "$work/trees.csv"
cmp trees.csv "$work/trees.csv"
python3 audit.py > "$work/graph.csv"
cmp graph.csv "$work/graph.csv"
cat "$work/independent.csv" "$work/graph.csv" "$work/trees.csv"
