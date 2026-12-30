#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
for src in slices peak replay; do
    g++ -std=c++17 -fopenmp -O3 "$src.cpp" -o "$tmp/$src"
done
"$tmp/slices" | sort -n -k1,1 -k4,4 | cmp - data
"$tmp/peak" | sort -n -k1,1 -k4,4 | cmp - peaks
"$tmp/replay"
python3 verify.py
