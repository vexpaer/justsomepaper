#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for f in scan_profiles_p19 verify_k5_d14_all_len6 check_k5_d14_len7 verify_k5_d13_len7 independent; do
 g++ -O3 -std=c++17 "$f.cpp" -o "$tmp/$f"
 if [[ "$f" == scan_profiles_p19 ]]; then "$tmp/$f" 5; else "$tmp/$f"; fi
done
