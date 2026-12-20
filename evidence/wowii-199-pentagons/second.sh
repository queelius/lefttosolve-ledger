#!/bin/bash
set -euo pipefail
: "${OMP_NUM_THREADS:=4}"
export OMP_NUM_THREADS
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -fopenmp cycles.cpp -o cycles
time ./cycles > cycles.csv
wc -l cycles.csv
