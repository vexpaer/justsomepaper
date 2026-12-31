# Independent audit — December 31, 2026

G1-02 reported the new f≤1 for d≥9 in the 18:05 handoff, without the new verifier in the supplied prior R3 bundle. Dot reconstructed the proof independently and implemented a new exact exhaustive checker. The weighted affine interpolation kernel follows from rectangular Vandermonde independence and univariate Lagrange identities, not additional profile assumptions. All 27,132 six-subsets canonicalized via 30 ordered-pair affinizations; 86 classes. For each class all linear row numerators are checked, then 86²×19³ choices, every one rejected by a row constraint. The program exits nonzero on a counterexample, uses no floating point, Lean or external checker. Counts: 67 classes have a valid individual row; maximum five rows; zero simultaneous matrices. The broader k6 pencil-pair claims remain separate and unadmitted.

Reproduce with `g++ -O3 -std=c++17 independent.cpp -o /tmp/f19-d9 && /tmp/f19-d9`.
