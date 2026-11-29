# A37 v2.0.0 — End-to-end Lean formalization

This release supersedes the partial Lean proof in v1.0.0 while preserving that release for historical reproducibility. It contains the revised mathematical manuscript (PDF and TeX) and the complete Lean project.

## Verified scope

- Actual tensor hierarchy and Sylvester/tree coefficient expansion.
- Complete finite matrix intertwining and both inverse identities.
- Exact ODE error integral and geometric operator-norm estimates.
- Original-coordinate quantitative error, supremum bound, uniform convergence, and logarithmic truncation order.

The fixed proof checkpoint [53c0fbf4](https://github.com/vexpaer/justsomepaper/commit/53c0fbf4dbca2c7f96aa0aa8d9287723247a5185) passed [CI #127](https://github.com/vexpaer/justsomepaper/actions/runs/46239305733) with 121 named theorem axiom checks. This release additionally requires a successful audit of the exact merged source. Lean 4.33.1; Mathlib pinned to 0df444a360ea. The permitted axioms are propext, Classical.choice, and Quot.sound.

The official Open Quantum Problems Lean Verified badge has been requested, and remains subject to independent maintainer review: [A37 issue #35](https://github.com/jpbruneton/open_quantum_problems/issues/35#issuecomment-7252703699). Mathematical priority is provisional.

Gemini assisted the original manuscript and partial formalization; ChatGPT developed the end-to-end formal extension and revised documentation.

## Reproduce

Unzip the Lean archive, enter its root directory, then run `lake update`, `lake exe cache get`, and `lake build A37Carleman`. The repository CI also checks the named theorem axiom dependencies.
