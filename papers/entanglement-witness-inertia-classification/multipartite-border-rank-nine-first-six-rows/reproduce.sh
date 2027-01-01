#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# An alternative seed/order may change how many monotone branches are certified,
# but all eligible terminal families must still be covered.
for which in 1 2; do
 if [ "$which" = 1 ]; then p=1000033; seed=20270101; order=-DDEGREE_ORDER; suffix=""; else p=1000003; seed=20270102; order=""; suffix=a; fi
 g++ -O3 -std=c++20 -DSIZE=73 -DPRIME=$p -DSEED=$seed $order core73-r9.cpp -o "$tmp/core"
 "$tmp/core" > "$tmp/core73$suffix.log"
 tail -1 "$tmp/core73$suffix.log" | grep 'fail=0'
 g++ -O3 -std=c++20 -DPRIME=$p -DSEED=$seed $order conflict72-r9.cpp -o "$tmp/conflict"
 "$tmp/conflict" > "$tmp/conflict72$suffix.log"
 tail -1 "$tmp/conflict72$suffix.log" | grep 'fail=0'
done
for which in 1 2; do
 if [ "$which" = 1 ]; then p=1000003; seed=20270101; suffix=""; else p=1000033; seed=20270102; suffix=a; fi
 for size in 54 55; do
  g++ -O3 -std=c++20 -DPRIME=$p -DSEED=$seed core$size-compat.cpp -o "$tmp/compatible"
  "$tmp/compatible" > "$tmp/core$size$suffix.log"
  test "$(grep -c 'fail=0' "$tmp/core$size$suffix.log")" = 2
 done
 g++ -O3 -std=c++20 -DSIZE=48 -DPRIME=$p -DSEED=$seed exception48.cpp -o "$tmp/ex48"
 "$tmp/ex48" > "$tmp/ex48$suffix.log"
 tail -1 "$tmp/ex48$suffix.log" | grep 'fail=0'
 for type in 0 1; do
  g++ -O3 -std=c++20 -DSIZE=47 -DTYPE=$type -DPRIME=$p -DSEED=$seed exception47-compat.cpp -o "$tmp/ex47"
  "$tmp/ex47" > "$tmp/ex47$suffix-$type.log" || test "$?" = 1
 done
done
cp verify_rows.py "$tmp"
(cd "$tmp"; python3 verify_rows.py)
