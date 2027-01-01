#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for p in 1000003 1000033; do
  seed=20270101; orderflag=
  if [ "$p" = 1000033 ]; then seed=20270102; orderflag=-DDEGREE_ORDER; fi
  c++ -std=c++20 -O3 -DSIZE=71 -DPRIME="$p" -DSEED="$seed" $orderflag core71.cpp -o "$tmp/core"
  "$tmp/core" > "$tmp/core.log"
  echo "core71 prime=$p"
  head -n1 "$tmp/core.log"; tail -n1 "$tmp/core.log"
  grep -q 'link orbits 6088 from 3062577 labeled links' "$tmp/core.log"
  if [ "$p" = 1000003 ]; then
    grep -q 'nodes=1041194 leaves=0 certified_branches=168932 rankcalls=686136 fail=0$' "$tmp/core.log"
  else
    grep -q 'nodes=301222 leaves=0 certified_branches=53738 rankcalls=316150 fail=0$' "$tmp/core.log"
  fi
  for m in 47 48; do
    c++ -std=c++20 -O3 -DSIZE="$m" -DPRIME="$p" -DSEED="$seed" exception.cpp -o "$tmp/ex"
    "$tmp/ex" > "$tmp/ex.log"
    echo "exception size=$m prime=$p"; tail -n1 "$tmp/ex.log"
    if [ "$m" = 47 ]; then grep -q 'canonical_core=2636 rank_ge_43=2636 fail=0$' "$tmp/ex.log"
    else grep -q 'canonical_core=114240 rank_ge_43=114240 fail=0$' "$tmp/ex.log"; fi
  done
  c++ -std=c++20 -O3 -DPRIME="$p" -DSEED="$seed" conflict.cpp -o "$tmp/co"
  "$tmp/co" > "$tmp/co.log"
  echo "conflict prime=$p"; tail -n6 "$tmp/co.log"
  grep -q 'canonical_core=4126 rank_ge_target=4126 fail=0$' "$tmp/co.log"
done
python3 verify.py
