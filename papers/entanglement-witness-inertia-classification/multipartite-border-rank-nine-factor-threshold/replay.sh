#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py
python3 t20-census.py
python3 t21-isolate.py
for prime in 1000003 1000033; do
 g++ -O3 -std=c++20 -DPRIME="$prime" t20-rank.cpp -o t20-run
 ./t20-run
 g++ -O3 -std=c++20 -DPRIME="$prime" t21-rank.cpp -o t21-run
 ./t21-run
 g++ -O3 -std=c++20 -DPRIME="$prime" -DSIZE=44 core44-r5-rank40.cpp -o rank5-run
 ./rank5-run
 g++ -O3 -std=c++20 -DPRIME="$prime" -DKVAL=6 -DSIZE=48 -DGOALVAL=46 rank-compat7-min5.cpp -o rank6-48-run
 ./rank6-48-run
 g++ -O3 -std=c++20 -DPRIME="$prime" -DKVAL=6 -DSIZE=45 -DGOALVAL=44 rank-compat7-min7.cpp -o rank6-45-run
 ./rank6-45-run
done
