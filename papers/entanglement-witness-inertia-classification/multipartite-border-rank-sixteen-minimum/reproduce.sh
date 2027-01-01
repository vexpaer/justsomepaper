#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
python3 ledger.py > "$tmp/ledger.log"
diff -u ledger.log "$tmp/ledger.log"
for p in 1000003 1000033; do
 g++ -O3 -std=c++20 -DPRIME="$p" mixed-delete.cpp -o "$tmp/mix-$p"
 rc=0; "$tmp/mix-$p" 5 102 > "$tmp/mix-$p-a102.log" || rc=$?
 if [[ "$p" == 1000003 ]]; then [[ "$rc" == 0 ]]; else [[ "$rc" == 1 ]]; fi
 diff -u "mix-$p-a102.log" "$tmp/mix-$p-a102.log"
 for k in 3 4 5; do g++ -O3 -std=c++20 -DPRIME="$p" -DKJET="$k" link.cpp -o "$tmp/rank-$p-$k"; done
 (
 for spec in '3 6 33 21 2' '3 6 34 21 2' '3 7 34 21 2' '3 7 35 22 2' '3 5 27 15 1' '3 5 28 15 1' '4 5 32 24 1' '4 7 42 30 3' '5 6 42 31 1' '5 7 49 38 6'; do
  set -- $spec
  "$tmp/rank-$p-$1" "$2" "$3" "$4" "$5"
 done
 ) > "$tmp/link-$p.log"
 diff -u "link-$p.log" "$tmp/link-$p.log"
done
python3 audit.py > "$tmp/audit.log"
diff -u audit.log "$tmp/audit.log"
