#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unzip -q certificates.zip -d "$tmp"
(cd "$tmp";sha256sum -c SHA256SUMS.txt)
for spec in '42 core42-r5-rank38.cpp' '44 core44-r5-rank39.cpp' '50 core50-r6-rank47.cpp' '56 core56-r7-rank55.cpp' '58 core58-r7-rank56.cpp' '62 core62-r8.cpp';do
 set -- $spec;sz=$1; src=$2
 for which in 1 2; do
  if [ "$which" = 1 ]; then p=1000003; seed=20270101; order=-DDEGREE_ORDER
  else p=1000033; seed=20270102; order=""
  # Retain tested point/order combinations on the two largest searches:
  if [ "$sz" = 56 ] || [ "$sz" = 62 ];then seed=20270101;order=-DDEGREE_ORDER;fi
  fi
  g++ -O3 -std=c++20 -DSIZE=$sz -DPRIME=$p -DSEED=$seed $order "$tmp/$src" -o "$tmp/run"
  "$tmp/run" > "$tmp/replay-$sz-$p.log"
  tail -1 "$tmp/replay-$sz-$p.log" | grep 'fail=0'
 done
done
for spec in '7 58 56' '8 62 62';do
 set -- $spec;k=$1;m=$2;goal=$3
 for p in 1000003 1000033;do
  seed=20270101;[ "$p" = 1000033 ] && seed=20270102
  g++ -O3 -std=c++20 -DKVAL=$k -DSIZE=$m -DGOALVAL=$goal -DPRIME=$p -DSEED=$seed "$tmp/rank-compat7-param.cpp" -o "$tmp/run"
  "$tmp/run" > "$tmp/replay-compat-$k-$m-$p.log"
  test "$(grep -c 'fail=0' "$tmp/replay-compat-$k-$m-$p.log")" = 2
 done
done
python3 verify.py
