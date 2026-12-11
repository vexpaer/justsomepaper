# Lean formalization scope

Toolchain: Lean 4.36.0 (`leanprover/lean4:v4.36.0`), Init only, no Mathlib dependency.

The source package README reports 16/16 successful `lake build` jobs, zero `sorry`, and zero warnings. Repository CI rebuilds the package and checks the axiom output for the 15 declarations listed in `VLBMConjecture.lean`.

## Formalized components

- Exact scalar Strang multiplier identities and positivity bounds.
- A scalar 2x2 block-symmetry identity and a scalar Lagrange-orthogonality sum.
- D1Q2 discriminant identity/positivity, omega=2 decoupling, and one explicit SPD witness.
- D1Q3 cubic discriminant SOS positivity and one explicit SPD witness.
- Representative D2Q3/D2Q4 symmetrizer identities, D2Q3 positivity on the entropy triangle, and the D2Q4 Sylvester-minor criterion.

## Explicit exclusions

- The full matrix-valued theorem for arbitrary spatial dimension, conservative-system size, and velocity count.
- The linear-algebra bridge from a positive characteristic discriminant to a real eigenbasis and an SPD symmetrizer.
- The generic one-dimensionality/necessity classification for D2Q3 and D2Q4 symmetrizer spaces.

Thus the Lean files verify important algebraic components, not every theorem in the manuscript end-to-end. A green build is a compilation result and does not enlarge this semantic coverage.