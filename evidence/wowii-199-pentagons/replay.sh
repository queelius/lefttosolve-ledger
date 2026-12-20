#!/bin/bash
set -euo pipefail
: "${OMP_NUM_THREADS:=4}"
export OMP_NUM_THREADS
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -fopenmp prove.cpp -o prove
time python3 seeds.py | ./prove > results.csv
wc -l results.csv
