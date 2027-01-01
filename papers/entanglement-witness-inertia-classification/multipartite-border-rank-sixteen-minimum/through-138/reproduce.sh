#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python ledger.py > /tmp/rank16-ledger.log
cmp /tmp/rank16-ledger.log ledger.log
python factor_audit.py > /tmp/rank16-factor-audit.log
cmp /tmp/rank16-factor-audit.log factor_audit.log
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for p in 1000003 1000033; do
  for k in 2 3 4 5; do
    g++ -std=c++20 -O3 -Werror -DPRIME="$p" -DKJET="$k" link.cpp -o "$tmp/link-$k"
  done
  : > "$tmp/link-$p.log"
  while read -r k n m r d; do
    printf 'K=%s n=%s m=%s target=%s md=%s\n' "$k" "$n" "$m" "$r" "$d" >> "$tmp/link-$p.log"
    "$tmp/link-$k" "$n" "$m" "$r" "$d" >> "$tmp/link-$p.log"
  done < needed.txt
  cmp "$tmp/link-$p.log" "link-$p.log"
  g++ -std=c++20 -O3 -Werror -DPRIME="$p" mixed-two-point.cpp -o "$tmp/mixed"
  "$tmp/mixed" 5 103 > "$tmp/mixed-$p.log"
  cmp "$tmp/mixed-$p.log" "mixed-$p.log"
done
python audit.py
