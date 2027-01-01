#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 check-initial.py > "$tmp/initial.log"
diff -u initial.log "$tmp/initial.log"
for p in 1000003 1000033; do
 for k in 3 4 5; do
  g++ -O3 -std=c++20 -Wall -Wextra -Werror -Wno-unused-parameter -DPRIME="$p" -DKJET="$k" link-rank-independent.cpp -o "$tmp/check-$p-$k"
 done
 for t in $(seq 51 58); do "$tmp/check-$p-3" 7 "$t" 24 "$((t-(141-t)/2))"; done > "$tmp/ind3-$p.log"
 for t in $(seq 37 47); do "$tmp/check-$p-4" 6 "$t" 28 1; done > "$tmp/ind4-$p.log"
 for t in $(seq 43 47); do "$tmp/check-$p-5" 6 "$t" 35 1; done > "$tmp/ind5-$p.log"
done
cat "$tmp"/ind?-*.log > "$tmp/verification.log"
diff -u verification.log "$tmp/verification.log"
python3 - "$tmp/verification.log" <<'PY'
from math import isqrt
from pathlib import Path
import re,sys
for p in (1000003,1000033):
 assert all(p%d for d in range(2,isqrt(p)+1))
s=Path(sys.argv[1]).read_text()
assert len(s.splitlines())==48 and all('fails=0' in l for l in s.splitlines())
assert sum(map(int,re.findall(r'cert=(\d+)',s)))==63030
assert sum(map(int,re.findall(r'direct_checks=(\d+)',s)))==2058
print('48 finite rank runs, 63,030 certified branches, 2,058 independent direct ranks: PASS')
PY
