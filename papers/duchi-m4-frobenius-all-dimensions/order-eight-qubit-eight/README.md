# Eighth-order qubit tight-frame length eight

Ximing Wang, South China University of Technology. December 25, 2026.

Sharp directed weighted-path penalty: for any loop-free 8×8 matrix with entries in [0,1] and row sums three, S+12R≤368, where S counts oriented Hamiltonian paths and R is the sum of reciprocal edge products. For symmetric matrices S≤2144/7<315; for eight-vector qubit unit-norm tight frames S≤288<315. This proves the length-eight case of the eighth-order squared Frobenius comparison.

- [PDF](paper.pdf), [TeX](paper.tex)
- Exact proof: `g++ -O3 -std=c++17 -fopenmp directed_bound.cpp -o verify && ./verify`. The canonical enumeration covers 1,944,735 six-row prefixes and computes 974,306,944 partially constrained ordered paths. Maximum 368 (S=320, R=4). OpenMP is used for the parallel replay.
- Independent audit: `g++ -O3 -std=c++17 -fopenmp audit_directed.cpp -o audit && ./audit`. Tests 367,500 direct subset-DP completions; independent extremizer check passes. Full undefined-behaviour and signed-overflow sanitizer replay passes.

All eighth-order unit-norm tight-frame cases with d≥4, d=3 lengths 8,9,≥13, and d=2 lengths 8,≥17 now proved. Remaining d2 n=9–16 and d3 n=10–12. E/87 retained; no unrestricted PSD higher-order, unsquared, Lean or external acceptance claim.
