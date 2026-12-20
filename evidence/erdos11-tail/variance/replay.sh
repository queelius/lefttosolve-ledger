#!/bin/bash
# Rebuild in a temporary directory and compare all arithmetic outputs.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
density="${1:-$src/../../erdos11-a377587/density}"
work=$(mktemp -d "${TMPDIR:-/tmp}/power-variance.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$src/order_sum.cpp" -o "$work/sum"
"$work/sum" --short >"$work/short.csv"
"$work/sum" >"$work/sum.csv"
PYTHONPATH="$density" python3 -B "$src/check_variance.py" "$work"
for name in short sum moments fluctuations; do
    cmp "$work/$name.csv" "$src/$name.csv"
done
cat "$work/moments.csv"
