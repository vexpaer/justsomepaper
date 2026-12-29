# Joint Bloch constraint and all two-classical-site exclusion

**Ximing Wang · South China University of Technology · 2026-12-30**

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

For rank-two two-qubit projector P and rank-one or rank-three Q, let b_P,b_Q be their weight-one sector lengths, x the inner product of weight-one traces, and y that of weight-two traces. The new analytic inequality is

    y² ≤ (4−b_P)(2−b_Q/2−x²/4).

Its affine consequences complete the signed-Pauli-witness certification for **all** nine classical block-rank orbits of any four-qubit rank-five projector classical on two sites. The missing (2,1,1,1) bound is 21531.12; the former worst (0,1,2,2) bound improves to 21402.72. Remaining seven bounds are ≤21430.873, compared with Bell-endpoint target >21692. Every hypothetical endpoint ensemble must assign >16/221 (>7.23%) weight to projectors not classical on any two sites, with two-site pinching coherence >160/20592 (aligned axes >160/18400).

83,919 exact assertions: analytic inequality, rational Schur pivots, all rank patterns, rational endpoint bracket and five-vertex centroid. No unrestricted rank-five cutoff, new Lean or external review. Parent O/91 provisional unchanged. Reproduce using Python 3 standard library: `python3 verify.py`.
