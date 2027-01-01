#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for m in 64 65 66 67 68 69 70; do
  for p in 1000003 1000033; do
    seed=20270101; [ "$p" = 1000003 ] || seed=20270102
    c++ -std=c++20 -O3 -DSIZE="$m" -DPRIME="$p" -DSEED="$seed" certificate.cpp -o "$tmp/c"
    "$tmp/c" > "$tmp/log"
    printf "size=%s prime=%s " "$m" "$p"
    tail -n1 "$tmp/log"
    if [ "$m" = 64 ]; then
      grep -q 'canonical_core=372 rank_ge_43=372 fail=0$' "$tmp/log"
    else
      grep -q 'canonical_core=0 rank_ge_43=0 fail=0$' "$tmp/log"
    fi
  done
done
python3 verify.py
