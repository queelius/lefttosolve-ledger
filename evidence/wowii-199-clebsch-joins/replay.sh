#!/bin/bash
# Quick run covers representatives of all direction patterns. Full covers all 705 matchings.
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror trees.cpp -o "$work/trees"
python3 -B audit.py "$work/trees" "$@" >"$work/audit.csv"
cmp audit.csv "$work/audit.csv"
echo 'Exact tree orders and multiplicities verified.'
