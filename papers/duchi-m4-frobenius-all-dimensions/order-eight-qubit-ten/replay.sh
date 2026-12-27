#!/bin/sh
set -eu
c++ -O3 -std=c++17 -fopenmp mixed_tri_bound.cpp -o mixed_tri_bound
for a in 0 1 2 3 4 5 6 7 8; do
 for b in $(seq 0 $((8-a))); do
  ./mixed_tri_bound "$a" "$b" > "tri$a-$b.log"
 done
done
python3 ten_expect.py --replay

