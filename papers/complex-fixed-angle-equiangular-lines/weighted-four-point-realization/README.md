# Weighted Walsh realization and sharp four-point phase energies

**Ximing Wang · South China University of Technology · v1.13.0 · 2026-12-30**

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [Numerical checks](numeric.py) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

A weighted Walsh criterion allows distinct real limiting cluster Grams with nonuniform positive kernels. The second-moment coupling to the kernel vanishes exactly after weighted diagonalization, and a small same-side skew phase correction repairs the fourth moment. Applied to the diamond, together with a separate explicit reflection certificate for the paw, it proves global realization of every real admissible four-point type. The tetrahedral endpoint is prior.

For four-point local Grams near t=6, write ε=6−t. The exact imaginary phase energy interval is

    [6(1−(a−1)^2), 8ε−2ε²],  a=(t−12/t)/2.

The minimum is uniquely the directed triangle and the maximum uniquely the directed four-cycle, up to labels and conjugation. This sharpens the earlier even-size asymptotic parity bound.

28,031 exact assertions; 25 constant-core finite numerical checks and two full Gram rank/modulus checks (diamond and paw), separate from the analytic proof. No unrestricted integer cardinality, general complex four-point realization or arbitrary mixed type distribution claimed. Parent O/90 provisional unchanged, no Lean or external peer review.

Reproduce with Python 3: `python3 verify.py` (SymPy), `python3 numeric.py` (NumPy/SciPy).
