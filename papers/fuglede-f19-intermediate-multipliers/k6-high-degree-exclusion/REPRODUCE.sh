#!/usr/bin/env bash
set -euo pipefail
for f in verify_k6_d14_all_len6 verify_k6_d13_len7 independent_profile; do
  g++ -O3 -std=c++17 "$f.cpp" -o "$f"
done
./independent_profile
python3 corrected_end_to_end.py
