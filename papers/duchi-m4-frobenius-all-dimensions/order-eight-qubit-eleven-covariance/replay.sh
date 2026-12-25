#!/bin/sh
set -eu
c++ -O3 -std=c++17 -fopenmp mixed5.cpp -o mixed5
python3 - <<'PY' > patterns.txt
import json
for k in json.load(open('exact5_certificate.json')):print(k.replace(',',' '))
PY
while read -r a b c d e; do
 ./mixed5 "$a" "$b" "$c" "$d" "$e" > "mixed5-$a-$b-$c-$d-$e.log"
done < patterns.txt
python3 upper5.py --replay
python3 env11smaller.py
c++ -O3 -std=c++17 -fopenmp cert11smaller.cpp -o cert11smaller
./cert11smaller
python3 global11.py
