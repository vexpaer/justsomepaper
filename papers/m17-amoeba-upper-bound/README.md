# M17 — Amoeba upper bound and half-plane symbols (v2)

**Author:** Ximing Wang.

Imported 2026-11-30. The manuscript presents an upper bound, a logarithmic-potential reduction, and convergence for a restricted half-plane family. General M17 remains open. The mathematical priority of these statements has not been independently established.

- [Manuscript](M17_Amoeba_Upper_Bound_Manuscript_v2.md)
- [Lean source](M17AmoebaUpperBound_v2.lean) · [Python script](verify_m17_v2.py)

The Lean file addresses finite-dimensional algebraic and spectral lemmas, not the entire asymptotic paper. The source was imported from a native Google Doc and its proof scripts subsequently repaired against pinned Mathlib v4.36.0 without changing the four audited theorem statements.

Independent GitHub Actions replay on 2026-11-30 at commit [`849ff0aaac`](https://github.com/vexpaer/justsomepaper/commit/849ff0aaacd7e6743a8c4c52bb9b5942add11b32) **passed**: Lean 4.36.0, successful `lake build`, no `sorry` warnings, and [selected-declaration axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849549915) passed. Audited declarations: `OQP_M17.diagSim_toeplitz_entry`, `OQP_M17.det_diagSim_toeplitz`, `OQP_M17.normSq_det_le_det_conjTranspose_mul_add_eps`, `OQP_M17.toeplitz_halfPlane_blockTriangular`. Their dependencies are limited to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (or a subset). This verifies the four finite-dimensional statements, not full M17.

```sh
lake update
lake exe cache get
lake build
```
