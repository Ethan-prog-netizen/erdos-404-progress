#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in cost bridge suffix low; do
  g++ -O3 -std=c++17 -fopenmp "$file.cpp" -o "$tmp/$file"
done
"$tmp/cost" | cmp - table
"$tmp/bridge" | cmp - bridges
"$tmp/suffix" | sort -n | cmp - suffixes
"$tmp/low" | cmp - lowtable
python3 verify.py
