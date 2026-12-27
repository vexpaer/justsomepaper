# Eighth-order sampling for ten-vector qubit unit-norm tight frames

Ximing Wang · [PDF](paper.pdf) · [source](paper.tex) · [priority](PRIORITY.md)

New triangle/reciprocity penalty exact table: 45 integer degree maxima (142,101,850 canonical prefixes, 61,523,498,372 partial paths). `python3 ten_expect.py` replays 813 exact Bernstein domains from the frozen table, and `sh replay.sh` regenerates all exact maxima (long enumeration). `c++ -O3 -std=c++17 -fopenmp audit_tri.cpp -o audit_tri && ./audit_tri` independently checks the last-two-row optimizer via 640,332 direct-DP completions. Strict bound 13940 < 14175. Scope: squared Frobenius, complex qubit unit-norm tight frames of length ten; no arbitrary PSD claim. Lean pending.
