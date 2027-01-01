#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 check15.py >"$tmp/initial.log"; diff -u initial.log "$tmp/initial.log"
for p in 1000003 1000033; do
 if [[ $p == 1000003 ]]; then tag=partial; suffix=; source=link-rank.cpp; else tag=partial2; suffix=b; source=link-rank-sparse-audit.cpp; fi
 g++ -O3 -std=c++20 -DPRIME="$p" partial-delete.cpp -o "$tmp/partial-$p"
 for b in 5 6; do for h in $(seq 1 $((b-2))); do
   rc=0; "$tmp/partial-$p" "$b" "$h" >"$tmp/$tag-b${b}h${h}.log" || rc=$?
   if [[ $b == 6 && $h == 4 ]]; then [[ $rc == 1 ]]; else [[ $rc == 0 ]]; fi
   diff -u "$tag-b${b}h${h}.log" "$tmp/$tag-b${b}h${h}.log"
 done; done
 for k in 3 4 5; do g++ -O3 -std=c++20 -DPRIME="$p" -DKJET="$k" "$source" -o "$tmp/check-$p-$k"; done
 (for t in $(seq 38 40); do "$tmp/check-$p-3" 7 "$t" 24 3; done) >"$tmp/k15-r3low$suffix.log"
 (for t in $(seq 45 51); do md=$((t-(143-t)/2)); ((md>=4)) || md=4; "$tmp/check-$p-4" 7 "$t" 32 "$md"; done) >"$tmp/k15-r4$suffix.log"
 (for t in $(seq 52 58); do "$tmp/check-$p-5" 7 "$t" 40 "$((t-(143-t)/2))"; done) >"$tmp/k15-r5$suffix.log"
 for f in k15-r3low k15-r4 k15-r5; do diff -u "$f$suffix.log" "$tmp/$f$suffix.log"; done
done
(cd "$tmp"; python3 "$OLDPWD/partial-exceptions.py" > rescues.log)
diff -u rescues.log "$tmp/rescues.log"
python3 - "$tmp" <<'PY'
from pathlib import Path
from math import isqrt
import sys,re
d=Path(sys.argv[1])
for p in (1000003,1000033): assert all(p%i for i in range(2,isqrt(p)+1))
a=''.join(f.read_text() for f in d.glob('partial*.log'))
b=''.join(f.read_text() for f in d.glob('k15-r*.log'))
assert len(list(d.glob('partial*.log')))==14 and len(b.splitlines())==34
assert sum(map(int,re.findall(r'cert=(\d+)',a)))==11087003
assert sum(map(int,re.findall(r'fails=(\d+)',a)))==9
assert sum(map(int,re.findall(r'cert=(\d+)',b)))==88965064
assert all('fails=0' in l for l in b.splitlines())
assert sum(map(int,re.findall(r'direct_checks=(\d+)',b)))==10875
assert 'rescued 10' in (d/'rescues.log').read_text()
print('48 runs, 100,052,067 branches, 10 rescues, 10,875 independent ranks: PASS')
PY
