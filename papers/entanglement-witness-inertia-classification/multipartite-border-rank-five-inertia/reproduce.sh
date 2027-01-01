#!/bin/sh
set -eu
mkdir -p replay
python3 fieldcheck.py >replay/fieldcheck.log
cmp fieldcheck.log replay/fieldcheck.log
for v in core32 fast32; do
  c++ -std=c++17 -O3 "$v.cpp" -o "replay/$v"
  "replay/$v" >"replay/$v.def" 2>"replay/$v.counts"
  cmp def32.txt "replay/$v.def"
  cmp counts32.txt "replay/$v.counts"
done
printf '%s\n' 'PASS: two finite fields reproduce identical exhaustive rank census'
