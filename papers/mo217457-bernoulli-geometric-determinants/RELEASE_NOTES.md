# v1.0.0 — Exact Bernoulli Laws for Three-Seasonal Determinant Recurrences

This release is scoped to the exact geometric law for independent Bernoulli variables in the three-seasonal determinant recurrence.

Priority note: the unrestricted MathOverflow 217457 strict-increase claim was already refuted in Left to Solve PR #28432 (2026-11-28), which also proves general independent weak monotonicity of D_n. This release does not claim that refutation as new. A related Bernoulli determinant theorem for a different homogeneous income-rate-2 model is cited in the manuscript. Priority for the exact three-seasonal Bernoulli law and its companion determinant theorem remains provisional.

Verification performed by CI:
- Lean 4.36.0 lake build and eight theorem axiom audits.
- Five exact-rational Python verification suites.
- pdfLaTeX build of the corrected five-page manuscript.

Formalization scope:
- Complete: coupled and independent counterexamples; Bernoulli geometric formulas and strict monotonicity.
- Partial: low-order file proves D_0, D_1, and D-tilde_0 only.
- Not formalized: generating-function proposition and the two low-order difference identities.
