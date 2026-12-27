# One-sided Schmidt optimum at every integer Rényi order

Ximing Wang (South China University of Technology), December 24, 2026.

[Manuscript PDF](paper.pdf) · [TeX source](paper.tex) · [Exact verification](verify.py).

For any Schmidt spectrum and rank on any two qubit registers, the sorted matched computational-basis representative minimizes stabilizer Rényi entropy at all integer orders m≥2 whenever at least one party has a common Clifford computational Schmidt basis, with arbitrary distinct labels and phases. The other orthonormal Schmidt basis is unrestricted. The dimension-free marginal bound works for arbitrary bipartite amplitudes; a two-factor convolution Cauchy–Schwarz inequality gives the higher-order extension. Nistal's prior paired-permutation sorting theorem is credited. Equality forces occupied opposite Schmidt vectors to be stabilizer states; distinct padded amplitudes require affine assignment. Necessary conditions only. No general E27 solution, noninteger claim, Lean formalization or external review.

Run `python3 verify.py` to reproduce exact finite controls: 252 Pauli/Walsh comparisons, 396 mixed convolution inequalities, 990 polarizations and 102 sorting steps, 840 equality controls (252 affine), 200 rational complex unitary/order fixtures (188 strict). No floating point. The manuscript supplies the dimension-independent analytic proof.
