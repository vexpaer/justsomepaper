# Lamont–Smith Conjectures 7 & 8 v1.0.0

This release contains complete unconditional proofs of both open conjectures in §7 of T. Lamont-Smith, *Journal of Integer Sequences* 24 (2021), Article 21.6.7.

- **Conjecture 7:** the exact least integer with absolute bijective multiplicative persistence (a) is (a(a+1)), attained in bijective base (a).
- **Conjecture 8:** every level (a) is finite, with the explicit upper bound (n\leq(a+2)^2(a+2)!).

The source archive contains the Lean 4.36.0 formalization (no Mathlib), package configuration, and named-theorem axiom audit. The repository also contains the manuscript TeX and independent Python verifier. This release is published only after the repository CI clean build, axiom audit, Python verification, and PDF build succeed.

Priority status: proof firstness and Lean firstness are both provisional as of 2026-12-06.
