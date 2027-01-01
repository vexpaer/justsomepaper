#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 check14.py >"$tmp/initial.log"; diff -u initial.log "$tmp/initial.log"
for p in 1000003 1000033; do
 for k in 3 4 5; do g++ -O3 -std=c++20 -Wall -Wextra -Werror -Wno-unused-parameter -DPRIME="$p" -DKJET="$k" link-rank-independent.cpp -o "$tmp/check-$p-$k"; done
 (for t in $(seq 29 32); do "$tmp/check-$p-3" 5 "$t" 18 1; done; for t in 35 36; do "$tmp/check-$p-3" 6 "$t" 21 1; done; for t in $(seq 41 50); do "$tmp/check-$p-3" 7 "$t" 24 3; done)> "$tmp/rank3-$p.log"
 (for t in $(seq 51 55); do "$tmp/check-$p-4" 7 "$t" 32 "$((t-(142-t)/2))"; done; for t in $(seq 37 47); do "$tmp/check-$p-4" 6 "$t" 28 1; done)> "$tmp/rank4-$p.log"
 (for t in $(seq 43 47); do "$tmp/check-$p-5" 6 "$t" 35 1; done)> "$tmp/rank5-$p.log"
done
cat "$tmp"/rank?-*.log > "$tmp/verification.log"; diff -u verification.log "$tmp/verification.log"
python3 - "$tmp/verification.log" <<'PY'
from math import isqrt
from pathlib import Path
import sys,re
for p in (1000003,1000033):assert all(p%d for d in range(2,isqrt(p)+1))
s=Path(sys.argv[1]).read_text()
assert len(s.splitlines())==74 and all('fails=0' in l for l in s.splitlines())
assert sum(map(int,re.findall(r'cert=(\d+)',s)))==919666
assert sum(map(int,re.findall(r'direct_checks=(\d+)',s)))==29706
print('74 runs, 919,666 certified branches, 29,706 direct ranks: PASS')
PY
