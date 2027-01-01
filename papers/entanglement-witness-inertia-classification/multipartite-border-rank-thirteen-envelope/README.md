# Complete unrestricted multipartite border-rank-thirteen inertia envelope

**Ximing Wang — South China University of Technology.** Extension of the parent O/92 project, not a separate new O entry. Not Lean-formalized.

For Hermitian witnesses nonnegative on all complex border-rank-at-most-13 tensors, no negatives below 104 positive eigenvalues. At r=13(d+1)+s for d≥7 and 0≤s≤12, the unrestricted maximum is 2^d−13(d+1). Every intermediate count occurs. Sharp ambient truncation with at least d active physical factors; full attainment iff at least d factors when the ambient dimension permits. Quantitative factor deficit for d≥8. The first-band proof uses a new four-sample tangent-relation separation even for kernel dimension 11, and a two-link isolated-vertex interpolation construction.

[Paper](paper.pdf) · [TeX](paper.tex) · [Proof audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md) · [Reproduction](reproduce.sh)

Run `bash reproduce.sh` in this directory (Python 3, C++20). Forty-eight exact rank runs in two prime fields, 63,030 rank-certified branches, 2,058 independent reverse-column direct rank checks. No level-fourteen or general arbitrary-level envelope is asserted.
