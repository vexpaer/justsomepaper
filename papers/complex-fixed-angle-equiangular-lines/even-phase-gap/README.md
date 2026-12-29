# Sharp large-even-cluster phase gap (v1.18.0)
For the local phase-maximum coefficient at even cluster size n near the upper transition, the excess Δ_n above the odd benchmark obeys
n³ Δ_n = 4 tanh(1) + O(n^(-1/2)).
This is the sharp large-even-size asymptotic coefficient, with a stronger explicit finite lower bound. The proof combines exact incidence-metric divergence correction with the prior Drury (2012) Brualdi–Li Perron extremal theorem, and uses the classical Kirkland limit/characteristic polynomial plus an independent Fourier recovery. It does not claim an exact finite-even-size maximum or global realization.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

Run `python verify.py` (SymPy), and optionally `OPENBLAS_NUM_THREADS=1 python numerical.py`. 31,311 exact arithmetic and symbolic assertions, including exact finite divergence optimization and BL matrix/characteristic polynomial/resolvent identities. Supplementary numerical convergence through n=1024. Same parent provisional O/90, no separate O admission, Lean or peer review.
