#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
c++ -O3 -std=c++17 "$here/graphs.cpp" -o graphs
./graphs 2>&1
for size in 35 36; do
  c++ -O3 -std=c++17 -DSIZE="$size" "$here/core.cpp" -o "a$size"
  c++ -O3 -std=c++17 -DSIZE="$size" -DFIELD=251 -DSEED=20270102 -DDEGREE_ORDER "$here/core.cpp" -o "b$size"
  pids=""
  for v in 6 7 8 9; do
    "./a$size" "$v" > "a$v.log" & pids="$pids $!"
    "./b$size" "$v" > "b$v.log" & pids="$pids $!"
  done
  for pid in $pids; do wait "$pid"; done
  cat a6.log a7.log a8.log a9.log b6.log b7.log b8.log b9.log
done
python "$here/box.py"
