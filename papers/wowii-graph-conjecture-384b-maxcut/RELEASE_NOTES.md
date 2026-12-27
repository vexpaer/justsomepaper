Provisional v1.0.0 release for a scoped partial result on Written on the Wall II Graph Conjecture 384b.

This release proves a Max-Cut 2-domination bound on the vertices of degree at least three, the triangle-count cardinality bound, several unconditional parameter regimes, small cases, and leaf-deletion reductions. It does not resolve the full conjecture.

The official target is gamma_2(G) <= floor(n - |T|/2). The manuscript's remaining gap is u >= 3 with ceil(|T|/2) = ceil(u/2) + 1.

Verification: Lean 4.36.0 build and axiom audit, plus the four standalone Python verification suites. The n <= 17 C++ searches mentioned in the manuscript are not included in this release because their source was not supplied.


## v1.1.0 — 2026-12-15

Adds the December 14 partial extension to the existing WOWII 384b entry:

- Theorem 4: vertex-removal Max-Cut bound and its degree-two-neighbor closure cases.
- Theorem 5: unconditional proof for all connected simple graphs with \(|V_3|\le4\).
- Corrected prior-art discussion credits the December 12 Max-Cut package; Theorems 1–3 are not claimed as new.
- Corrected residual scope: \(|V_3|\ge5\), two low triangle-count values, and the parity-dependent bounds on \(\max |N_2(u)|\).
- Lean 4.36.0 source for all five statements; supplied report 14/14 Lake jobs, zero sorry/admit/native_decide, zero warnings.
- Independent Python verification: all four suites passed. The core-and-attachment enumeration is finite computational evidence, not a universal reduction.

The full Conjecture 384b remains open.
