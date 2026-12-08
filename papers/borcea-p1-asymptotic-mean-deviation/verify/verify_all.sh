#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Diagnostic only: discrete numerical smoke tests do not prove continuum bounds.
run_cert() {
  local output
  output=$("$@") || { printf '%s\n' "$output"; return 1; }
  printf '%s\n' "$output"
  if grep -q 'INCOMPLETE' <<< "$output" || ! grep -Eq 'COMPLETE.*remaining=0([,[:space:]]|$)' <<< "$output"; then
    echo 'Missing complete zero-remainder certificate' >&2
    return 1
  fi
}

echo "=== Compiling IEEE-754 FE_UPWARD C99 certifiers ==="
gcc -O2 -frounding-math certify_3de_c.c -o certify_3de_c -lm
gcc -O2 -frounding-math certify_3du_c.c -o certify_3du_c -lm
gcc -O2 -frounding-math certify_c2_gauss.c -o certify_c2_gauss -lm

echo "=== [1/15] Theorem 54 analytic audit (r1 in (0, 0.0005], n >= 10^3500) ==="
python3 audit_thm54.py

echo "=== [2/15] Theorem 54 Case 2 compact 4D Gaussian certificate ==="
run_cert ./certify_c2_gauss

echo "=== [3-9/15] Intermediate strips r1 in [0.0005, 4.0] (certify_3de_c) ==="
run_cert ./certify_3de_c 0.0005 0.001 0.0 1.0 1e13 50000
run_cert ./certify_3de_c 0.001  0.003 0.0 1.0 1e13 50000
run_cert ./certify_3de_c 0.003  0.01  0.0 1.0 1e13 50000
run_cert ./certify_3de_c 0.01   0.04  0.0 1.0 1e13 50000
run_cert ./certify_3de_c 0.04   1.05  0.0 1.0 1e11 100000
run_cert ./certify_3de_c 1.05   2.00  0.0 1.0 1e11 100000
run_cert ./certify_3de_c 2.00   4.00  0.0 1.0 5e7  200000

echo "=== [10-14/15] Intermediate strips r1 in [4.0, 40.0] (certify_3du_c) ==="
run_cert ./certify_3du_c 4.0  10.0 1e13 50000
run_cert ./certify_3du_c 10.0 22.0 1e13 50000
run_cert ./certify_3du_c 22.0 28.0 1e13 50000
run_cert ./certify_3du_c 28.0 34.0 1e13 50000
run_cert ./certify_3du_c 34.0 40.0 1e13 50000

echo "=== [15/15] Theorem 27 large-r1 analytic check (r1 >= 40) ==="
python3 test_t27_low_r1.py

echo "=== DIAGNOSTIC CHECKS PASSED (NOT AN END-TO-END PROOF) ==="
