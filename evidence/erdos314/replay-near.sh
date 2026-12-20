#!/bin/bash
# One command to run both finite harmonic checks in an isolated directory.
set -euo pipefail
unset PYTHONOPTIMIZE
depth=${1:-1000}
work=$(mktemp -d "${TMPDIR:-/tmp}/harmonic-windows.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cd -- "$(dirname -- "$0")"
cp near.py cell_check.py fraction_chain.py square_filter.cpp "$work"
cd "$work"
sha256sum near.py cell_check.py fraction_chain.py square_filter.cpp
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror square_filter.cpp -o square_filter
uv run --no-project --with python-flint==0.9.0 python -Bu near.py --depth "$depth"
uv run --no-project --with python-flint==0.9.0 python -Bu cell_check.py --depth "$depth"
