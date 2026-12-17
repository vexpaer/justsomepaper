# Lean scope audit

Toolchain: Lean 4.36.0, core Init, no Mathlib dependency.

The supplied source reports lake build 22/22, zero sorry, zero admit, and core axioms only. CI replays the build. This audit separates compilation from theorem coverage.

## Formalized core

- Custom exact rational and complex arithmetic.
- D2Q9 moment basis and weighted orthogonality calculations.
- Exact phase-point identities and ghost-mode scalar bounds.
- Exact rational Stein--Lyapunov inequalities for the hard-coded TRT/P-TRT witness matrices.
- Matrix-power norm growth/decay consequences for the supplied certificates.
- Scalar sign facts used by the shear-block Schur--Cohn argument.

## Missing end-to-end bridges

1. L_ptrt_8_q is defined, but no theorem identifies A_odd_t3 and A_even_t4 with the corresponding extracted submatrices of L_ptrt_8_q.
2. schur_cohn_kx_2pi3_unstable proves positivity/negativity of scalar expressions; it does not construct the odd-block characteristic polynomial or the Schur--Cohn matrix.
3. The unitary lemmas are for specified exact phase points, not the manuscript's all-wavenumber statement.
4. No theorem formalizes the finite-dimensional Gelfand/spectral-radius step from the matrix-power bounds.

The Python verifiers independently construct the D2Q9 operator and check the symbolic odd-block polynomial and Schur--Cohn matrix, as well as the exact rational LDL certificates. The Lean package should therefore be described as a partial certificate-level formalization, not as end-to-end Lean verification of every spectral-radius theorem.
