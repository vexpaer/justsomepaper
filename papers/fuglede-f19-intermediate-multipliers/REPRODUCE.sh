#!/usr/bin/env bash
set -euo pipefail
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++17 scan_profiles_p19.cpp -o "$d/scan17"
g++ -O3 -fopenmp -std=c++17 scan_profiles_p19_j8.cpp -o "$d/scan18"
"$d/scan17" 7 > "$d/profiles17"
OMP_NUM_THREADS=4 "$d/scan18" > "$d/profiles18"
cmp profiles_p19_d1_7.txt "$d/profiles17"
cmp profiles_p19_j8.txt "$d/profiles18"
echo "PASS regenerated profile tables byte-identical"
for f in two_full_normals_p19 check_k8_d12_cols check_k10_d15_cols; do
 g++ -O3 -std=c++17 "$f.cpp" -o "$d/$f"
 "$d/$f"
done
python verify_k8_d15_cubic.py
python verify_k8_to_k12_f19.py
python verify_independent_lists.py
