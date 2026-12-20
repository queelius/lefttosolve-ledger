#!/bin/bash
# Use a scratch copy. The selected shards are saved under stats/.
set -euo pipefail
export LC_ALL=C
mode=${1:-quick}
threads=${2:-1}
case "$mode" in
  quick)
    mkdir quick
    patch -s progression.cpp -o quick/original.cpp <original.patch
    for input in progression.cpp quick/original.cpp;do
      g++ -I. -std=c++20 -O3 -Wall -Wextra -Werror -fopenmp "$input" -o quick/program
      python3 -B regression.py ./quick/program
    done
    python3 -B audit.py --initial
    ;;
  A|B|C4|C5|D)
    case "$mode" in
      A) total=64 ;;
      C4) total=8 ;;
      *) total=16 ;;
    esac
    start=${3:-0}
    end=${4:-$total}
    [[ "$start" =~ ^[0-9]+$ && "$end" =~ ^[0-9]+$ ]]
    ((0<=start && start<end && end<=total))
    tmp="run-$mode-$start-$end"
    mkdir "$tmp"
    cp batch common.hpp regression.py "$tmp/"
    if [[ "$mode" = A ]]; then
      cp progression.cpp "$tmp/"
    else
      patch -s progression.cpp -o "$tmp/progression.cpp" <original.patch
    fi
    (cd "$tmp"; bash batch "$mode" "$threads" "$total" "$start" "$end")
    mkdir -p stats
    for ((i=start; i<end; i++));do
      file="$mode-$i.csv"
      if [[ -f "stats/$file" ]];then cmp "$tmp/stats/$file" "stats/$file";fi
      cp "$tmp/stats/$file" "stats/$file"
    done
    ;;
  moments)
    bash moments "$threads" A B C4 C5 D
    (cd results && sha256sum -c ../checks/moments.sha256)
    ;;
  sample)
    bash sample "$threads"
    sed 's/ *$//' sample.csv | cmp checks/sample.csv -
    ;;
  audit)
    (cd stats && sha256sum -c ../checks/stats.sha256)
    (cd results && sha256sum -c ../checks/moments.sha256)
    python3 -B audit.py stats --moments results --sample checks/sample.csv --summary summary
    for file in shards.csv totals.csv sample-totals.csv; do cmp "summary/$file" "checks/$file"; done
    ;;
  lean-input)
    python3 -B generate.py stats results generated
    for file in candidates.csv Candidates.lean;do cmp "generated/$file" "$file";done
    ;;
  *)
    printf '%s\n' 'Choose quick, A, B, C4, C5, D, moments, sample, audit or lean-input.' >&2
    exit 2 ;;
esac
