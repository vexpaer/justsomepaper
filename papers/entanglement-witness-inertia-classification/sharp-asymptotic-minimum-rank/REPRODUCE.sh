#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_exact.py | tee /tmp/verify-sharp-exact-$$.log
cmp /tmp/verify-sharp-exact-$$.log verify_exact.log
g++ -O3 -std=c++17 verify.cpp -o /tmp/verify-sharp-$$
/tmp/verify-sharp-$$ | tee /tmp/verify-sharp-cpp-$$.log
cmp /tmp/verify-sharp-cpp-$$.log verify_cpp.log
rm -f /tmp/verify-sharp-$$ /tmp/verify-sharp-exact-$$.log /tmp/verify-sharp-cpp-$$.log
