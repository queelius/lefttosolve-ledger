#!/bin/bash
# Run from this directory with bash replay.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror clebsch.cpp -o "$work/check"
"$work/check" > "$work/independent.csv"
cmp independent.csv "$work/independent.csv"
python3 audit.py > "$work/graph.csv"
cmp graph.csv "$work/graph.csv"
cat "$work/independent.csv" "$work/graph.csv"
