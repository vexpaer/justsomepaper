# Barry–Kevrekidis collinear alternating-sign point vortices

Original research manuscript (2026-12-01). **Provisional priority** for Conjecture 4.5: existence, uniqueness in the ordered chamber and reflection symmetry for all N ≥ 2. Conjecture 4.6 is partial progress only (general spectral gap remains open).

Source: [Barry & Kevrekidis (2013), §4.2](https://arxiv.org/abs/1306.1545), [DOI](https://doi.org/10.1088/1751-8113/46/44/445001). [Adjacent Conjecture 4.4 formalization](https://github.com/the-omega-institute/trureturing/blob/ade158c23f4b7e84e7820c21f47b3a61b5e1e036/Problems/barry-kevrekidis-2013-alternating-vortex-polygon-spectrum.md) excludes collinear questions.

## Verification scope

Gemini reports zero sorry in the algebraic core; no end-to-end Lean proof of the actual equilibrium existence theorem yet. The continuous Cauchy determinant/Hessian identification, boundary compactness, and the spectral-inertia bridge remain paper proofs. CI checks the submitted source, not those missing analytic steps. The sign in the printed complex ODE must be reconciled with the Cartesian field and the equilibrium equation before publication. See [formalization roadmap](FORMALIZATION.md).

[Original Drive archive](https://drive.google.com/drive/folders/16ac_WXAIa0EaZTO4Dks7UrW1V2Ih5Tji).

## Real-model extension (submitted to CI)

The separate [Mathlib project](real-lean/) defines the actual finite-dimensional real equilibrium equations, the universal Conjecture 4.5 proposition, and candidate proof declarations for exact cancellation of pair interactions, zero coordinate sum, conditional uniqueness under force antimonotonicity, and the explicit two-vortex existence/uniqueness case. The latter is a previously known base case, not a novelty claim. Compilation and axiom audit of these new declarations are pending CI. No all-dimensional existence proof is claimed in Lean.

The original LaTeX and Python are preserved; PDF and original ZIP remain in the Drive archive. The workflow produces a versioned source release only after both projects pass.

## End-to-end proof work (December 1)

The baseline real-model CI passed ([run 46684990521](https://github.com/vexpaer/justsomepaper/actions/runs/46684990521)); v1.0.0 was published. An expanded 12-declaration real-model audit passed ([run 46687470212](https://github.com/vexpaer/justsomepaper/actions/runs/46687470212)). A finite directed-cut proof of force antimonotonicity and an explicit collision barrier are documented in [ALTERNATIVE-PROOF.md](ALTERNATIVE-PROOF.md). The full candidate theorem is in [Main.lean](real-lean/Main.lean), with all-dimensional existence and uniqueness as intermediate declarations. It is **not yet Lean verified** until the complete build and final axiom audit pass. The new v2.0.0 release is gated on that verification.

## December 2: odd-N spectral proof candidate

[ODD-N-SPECTRAL-GAP.md](ODD-N-SPECTRAL-GAP.md) supplies a supplementary paper proof for the exact instability count in Conjecture 4.6 for all odd N, using the positive bipartite Laplacian, a ground-state transform and a strictly positive Cauchy cross-block. It also reduces the even-N obstruction to the second eigenvalue of the reflection-even Hessian. Arbitrary even N remains unresolved. This extension is not Lean verified and has not yet received an independent priority or proof review.
