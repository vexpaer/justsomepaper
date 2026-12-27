# Eighth-order qubit tight-frame length nine

Ximing Wang, South China University of Technology. December 25, 2026.

Mixed-degree directed path penalties and exact probability-mixture bounds prove the squared Frobenius order-eight comparison for all nine-vector complex qubit unit-norm tight frames: S8≤2754<2835. The proof expands the previous sharp length-eight directed penalty to integer degree patterns 2,3,4, then uses row-affinity and a symmetric two-type probability argument.

- [PDF](paper.pdf), [TeX](paper.tex).
- [Mixed integer enumeration](mixed_bound.cpp), [certificate maxima and counts](mixed_certificate.json), [expectation verifier](mix_expect.py).
- Full exact replay: `sh replay.sh` (C++17, OpenMP and Python 3). Recomputes every selected maximum and compares the outputs and counts against the certificate; then replays all 240 rational Bernstein cases. The full enumeration is substantial: 79,147,227 canonical six-row prefixes, 37,149,734,590 partially constrained paths.
- Fast exact expectation check given the enumerated table: `python3 mix_expect.py`. Largest Bernstein coefficient 295642/625 < 474.
- Independent audit: `g++ -O3 -std=c++17 -fopenmp audit_mixed.cpp -o audit && ./audit`. 540 prefix tests and 640,332 direct subset-DP comparisons.

Order-eight tight-frame range: d≥4; d3 lengths 8,9 and ≥13; d2 lengths 8,9 and ≥17. Remaining d2 n=10–16 and d3 n=10–12. E/87 retained. No general PSD/unsquared claim, Lean formalization, or external acceptance claim.
