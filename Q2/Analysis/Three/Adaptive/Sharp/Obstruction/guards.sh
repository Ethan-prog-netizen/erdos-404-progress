#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/Compact/Finite/Pair/Signed/Long"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-3}
g++ -std=c++17 -O3 -fopenmp guard2.cpp -o "$tmp/g2"
"$tmp/g2" | sort -n | diff - guard2.txt
cd Overlap
g++ -std=c++17 -O3 -fopenmp guard.cpp -o "$tmp/g1"
"$tmp/g1" | sort -n | diff - guards
echo 'Both tables match'
