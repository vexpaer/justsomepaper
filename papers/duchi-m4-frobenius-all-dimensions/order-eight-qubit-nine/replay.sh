#!/bin/sh
set -eu
c++ -O3 -std=c++17 -fopenmp mixed_bound.cpp -o mixed_bound
for pair in '0 0' '0 1' '0 2' '0 3' '0 4' '0 8' '1 1' '1 2' '1 3' '1 4' '1 7' '2 1' '2 2' '2 3' '2 4'; do
  set -- $pair
  ./mixed_bound "$1" "$2" > "mix$1-$2.log"
  tail -1 "mix$1-$2.log"
done
python3 mix_expect.py --replay
