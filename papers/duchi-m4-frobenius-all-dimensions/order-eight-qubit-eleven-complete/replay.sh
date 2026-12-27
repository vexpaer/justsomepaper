#!/bin/sh
set -eu
c++ -O3 -std=c++17 -fopenmp mixed5g2.cpp -o mixed5g2
python3 - <<'PY' > patterns.txt
import json
for k in json.load(open('g2_certificate.json')):print(k.replace(',',' '))
PY
while read -r a b c d e; do
 ./mixed5g2 "$a" "$b" "$c" "$d" "$e" > "g2-$a-$b-$c-$d-$e.log"
done < patterns.txt
python3 upper_g2.py --replay
python3 g2small283.py
c++ -O3 -std=c++17 -fopenmp g2cert.cpp -o g2cert
./g2cert
python3 global_g2.py
python3 audit_frame11.py
c++ -O3 -std=c++17 -fopenmp audit_g2.cpp -o audit_g2 && ./audit_g2
c++ -O3 -std=c++17 -fopenmp cert12.cpp -o cert12
./cert12
python3 audit_frame12.py
