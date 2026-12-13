Provisional v1.0.0 release for a scoped partial result on Written on the Wall II Graph Conjecture 384b.

This release proves a Max-Cut 2-domination bound on the vertices of degree at least three, the triangle-count cardinality bound, several unconditional parameter regimes, small cases, and leaf-deletion reductions. It does not resolve the full conjecture.

The official target is gamma_2(G) <= floor(n - |T|/2). The manuscript's remaining gap is u >= 3 with ceil(|T|/2) = ceil(u/2) + 1.

Verification: Lean 4.36.0 build and axiom audit, plus the four standalone Python verification suites. The n <= 17 C++ searches mentioned in the manuscript are not included in this release because their source was not supplied.
