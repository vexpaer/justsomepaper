#!/bin/sh
set -eu
mkdir -p replay
for f in core4 core26 boxes ext ext26; do c++ -std=c++17 -O3 "$f.cpp" -o "replay/$f"; done
replay/core4 >replay/def.txt 2>replay/counts.txt
replay/core26 >replay/def26.txt 2>replay/counts26.txt
replay/boxes >replay/boxes.log
replay/ext <replay/def.txt >replay/ext.log
replay/ext26 <replay/def26.txt >replay/ext26.log
for f in def.txt counts.txt def26.txt counts26.txt boxes.log ext.log ext26.log; do cmp "$f" "replay/$f"; done
(cd replay; python3 ../independent_counts.py >independent_counts.log; python3 ../independent26.py >independent26.log)
for f in independent_counts.log independent26.log; do cmp "$f" "replay/$f"; done
python3 explicit.py >replay/explicit.log
cmp explicit.log replay/explicit.log
printf '%s\n' 'PASS: all independently regenerated census and analytic-witness logs byte-identical'
