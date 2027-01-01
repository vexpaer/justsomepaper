#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in 1000003 1000033; do
  case $p in 1000003) seed=20270101;; *) seed=20270102;; esac
  for d in 6 7; do
    g++ -std=c++20 -O3 -Wall -Wextra -Werror -DPRIME=$p -DSEED=$seed "certificate$d.cpp" -o "$tmp/check$d"
    "$tmp/check$d" > "$tmp/$d-$p.log"
    cat "$tmp/$d-$p.log"
    if grep -E 'FAIL|DEFICIENT AT CHOSEN POINT' "$tmp/$d-$p.log"; then exit 1; fi
  done
done
python3 - "$tmp" <<'PY'
import pathlib,sys,re
p=pathlib.Path(sys.argv[1])
for prime in (1000003,1000033):
    six=(p/f'6-{prime}.log').read_text()
    seven=(p/f'7-{prime}.log').read_text()
    assert re.search(r'leaves=144505 full=144505 rank_at_point_below42=0',six)
    assert re.search(r'link orbits 338 from 87767 labeled links',seven)
    m=re.search(r'canonical_core=(\d+) full=(\d+) fail=0',seven)
    assert m and m[1]==m[2] and int(m[1])==2715560
assert (p/'7-1000003.log').read_text()==(p/'7-1000033.log').read_text()
print('PASS: both exact-prime certificates')
PY
python3 recurrence.py
