# Round45 HSWEMED structural analysis — v1.0.0 (provisional)

This prerelease preserves the supplied Round45 PDF, Lean 4.36.0 source bundle and Python verifier.

The accepted mathematical scope is the odd-order, density-contrast-dependent defectivity criterion for the regularized HSWEMED matrix, together with the explicit positive diagonal symmetrizer for A₂. The exact Jordan block size is not determined.

Theorem 3's concentration-moment system derivation and Theorem 4's all-order PDE energy balance are not accepted as completed results. Read PRIORITY_AUDIT.md before relying on the original four-theorem report.

The CI workflow replays lake build, an axiom audit for the exported theorem statements, and the Python verifier.
