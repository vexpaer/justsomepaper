# Howard continuum development (work in progress)

Separate Mathlib package; the parent pure-Lean finite-sum package is unchanged.

This module defines the actual classical Taylor–Goldstein boundary problem, unstable modes, and the precise quantifier-form Howard conjecture. It contains proof scripts for complex second-jet substitution and continuous integral growth and localization estimates. The latter assume the integrated identity; the connection to the classical mode equation is still open. No final conjecture proof is asserted.

Build using `lake update`, `lake exe cache get`, and `lake build` in this directory. The initial scripts require CI validation; do not label them verified until the build and axiom audit pass.

Next:
1. Derive square-root jet identities using real derivatives of the smooth complex square root.
2. Derive the imaginary-part energy identity by integration by parts and Dirichlet boundary conditions.
3. Establish continuity/integrability and apply the integral inequalities with physical mass and potential.
4. Prove critical-layer compactness and direct integral exclusion; connect all results to HowardStatement.
