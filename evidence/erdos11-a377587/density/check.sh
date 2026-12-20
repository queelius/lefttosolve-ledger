#!/bin/bash
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 orders.py
python3 density.py "$work"
cmp intervals.csv "$work/intervals.csv"
cmp densities.csv "$work/densities.csv"
python3 crosscheck.py "$work/intervals.csv"
python3 statistics_check.py "$work"
