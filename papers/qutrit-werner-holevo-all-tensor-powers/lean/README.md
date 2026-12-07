# Scoped Lean work in progress

This directory contains a candidate kernel-checked scalar/finite certificate (CI must succeed before marking it verified). It is not an end-to-end formalization of the all-copy channel theorem.

- Exact gate for variance at most 1/4.
- Superadditive telescoping and multiplicative log-increment upgrade, eliminating the Cesaro step.
- Rational endpoint inequalities, Levi-Civita contraction and norm.
- Integer Hermitian basis commutator identities, Gram weights, single Casimir, symmetric-square Casimir matrix, scaled spectral polynomial and trace.
- Still missing: complex trilinear injective norm and parity/attainment, SU(3) calibration, Haar moment projection and invariant tensor estimates, separability/compactness and de Finetti bridge, actual channel Choi equivalence and final theorem.

Run `lake build` and `lake env lean Audit.lean`. No claim of complete Lean verification is made. The mathematical v1.0.0 release remains unchanged.
