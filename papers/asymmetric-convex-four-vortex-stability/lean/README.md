# Lean source archive

The original source bundle is preserved as round70_asymmetric_convex_lean.zip.

It contains:
- Lean 4.36.0 toolchain declaration;
- a Lake project with no external packages;
- 20 modules under AsymmetricConvexVortex/;
- the root AsymmetricConvexVortex.lean aggregator;
- AxiomAudit.lean, which runs the axiom printer on the main branch, characteristic-polynomial, classification, and instability declarations.

Reproduce the supplied build with:

    unzip -q round70_asymmetric_convex_lean.zip -d source
    cd source
    lake build
    lake env lean AsymmetricConvexVortex/AxiomAudit.lean

The archive is preserved unchanged. See the project README for the formalization-scope audit: the development is parameterized by custom abstract ordered-field/square-root typeclasses and does not provide a concrete real-number instance or a final complex-eigenvalue theorem for the matrix.
