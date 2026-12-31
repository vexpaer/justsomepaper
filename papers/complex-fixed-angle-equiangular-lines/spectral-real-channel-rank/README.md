# Exact Spectral Rank Formula for the Real Common-Channel Problem

Unreleased continuation, 2026-12-31, Ximing Wang (South China University of Technology).
[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

For arbitrary positive semidefinite Hermitian diagonal blocks, the exact minimum complex rank with real cross block is max(m+max(l−k), n+max(k−l)), where m,n are real-support dimensions and k(t),l(t) count normalized positive skew magnitudes strictly above t, for 0≤t<1. In equal size r this is r+max|k−l|. Includes saturation and singular real supports. Generalizes the preceding rank-three/four dichotomy; all modes may differ while a single extra dimension suffices. Near matched simple spectra a minimizing cross can approach any matched rank-r cross, preserving strict real-leading tests. The rational rank-seven example has six-dimensional supports and disjoint nonzero skew spectra.

To reproduce: `python verify.py` (Python 3 and SymPy); exact rational replay, no floating eigenvalues; see [verification.log](verification.log). 173,782 supporting exact assertions. No Lean, release, or general equiangular realization claim.
