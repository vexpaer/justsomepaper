# Open Quantum Problem A37: Geometric Carleman Convergence in the Siegel Domain

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24648732.svg)](https://doi.org/10.5281/zenodo.24648732)

This package contains a complete mathematical proof, an end-to-end Lean 4 formalization in the original coordinates, and a reproducible numerical check for [Open Quantum Problem A37](https://openquantumproblems.com/p/A37): Carleman convergence for nonresonant spectra in the Siegel domain.

The official catalog, checked on 28–29 November 2026, still marks A37 as Open (Sharp), not Claimed solved, and has no Lean-verified badge. Jennings, Korzekwa, Lostaglio, Sornborger, Subasi, and Wang ([Quantum 10, 2233 (2026)](https://doi.org/10.22331/q-2026-10-08-2233), [arXiv:2509.07155](https://arxiv.org/abs/2509.07155)) proved geometric convergence in the Poincaré domain, and in the Siegel domain only under a decoupling assumption (Theorem 5.12) or for time-oscillating (F_2) (Theorem 5.13). Their general Siegel error bound contains a super-exponential factor (k!\,\Xi_\nu(k-1)) and does not imply convergence. Boreale and Collodi ([arXiv:2606.24473v1](https://arxiv.org/abs/2606.24473), 23 June 2026) gave degree-aware finite-horizon Carleman bounds; they do not treat the Siegel/Diophantine case. A literature, catalog, and GitHub check of [jpbruneton/open_quantum_problems](https://github.com/jpbruneton/open_quantum_problems) (including closed issues and `docs/reviews`) found no earlier complete public proof of the official general coupled Siegel target.

This manuscript proves a dimension-free smallness condition (R_{\mathrm{Siegel}}<1), depending only on the Diophantine exponent (\nu), the column sparsity (s), and (\|Q^{-1}F_2 Q^{\otimes 2}\|\sup_t\|Q^{-1}x(t)\|/\Delta), under which the first-block truncation error converges geometrically and (k=O(\log(T/\varepsilon))) suffices. The stated theorem does not assume Jennings' decoupling or oscillating-(F_2) restrictions, and it includes the purely imaginary coupled nondegenerate case highlighted in the official residual. The priority assessment remains provisional pending independent literature and mathematical review. It is not a claim that the official catalog has already marked the problem Solved. See the verification scope below for the exact machine-checked theorems.

Author: Ximing Wang, Ximing Wang@gmail.com. Date: 28 November 2026.

Paper title: *Geometric Convergence of Carleman Linearization for Nonresonant Quadratic Systems in the Siegel Domain*.

## Contents

- `A37_Carleman_Siegel_Convergence.pdf` / `.tex` — English manuscript, revised November 29, 2026.
- `A37Carleman.lean` and `A37Carleman/*.lean` — Lean 4 formalization of the actual ODE and all estimates:
  - `SiegelTree.lean`: Siegel–Pöschel tree-cancellation lemma (`siegel_tree_denom_bound`) and Catalan bound
  - `Majorant.lean`: scalar majorant inversion (`majorantBlock_le`) and propagator geometric-series bound (`carleman_propagator_sum_le`)
  - `Operators.lean`: 1-column-sparse decomposition, dominated-entry Hadamard bound, tree operator bounds, and inverse-block induction
  - `MainTheorem.lean`: semigroup contraction, abstract propagator/error bounds, geometric convergence, and logarithmic truncation order
  - `CompleteIntertwining.lean`, `CompleteInverse.lean`: actual finite algebraic identities
  - `EndToEnd.lean`, `OriginalCoordinates.lean`: complete spectral and original-coordinate error and convergence theorems
- `lakefile.toml`, `lean-toolchain` — Lean 4.33.1 / Mathlib project configuration. The Drive original listed Mathlib commit `0df444a360ea` in the manuscript and package README but did not pin it in `lakefile.toml`; the pin `rev = "0df444a360ea"` was added at publication time so CI can reproduce that revision. There is no `lake-manifest.json` in the original package.
- `verify_a37.py` — Python checks on an (N=2) golden-ratio purely imaginary coupled Siegel system and an (N=3) mixed non-normal Siegel system.

## Lean verification scope

The original v1.0.0 release formalized the core estimates only. The development branch now constructs the actual finite tensor hierarchy, the forward and inverse homogeneous coefficient families, and their concrete finite matrices. At the reproducible [CI #127 checkpoint](https://github.com/vexpaer/justsomepaper/actions/runs/46239305733) ([commit 53c0fbf4](https://github.com/vexpaer/justsomepaper/commit/53c0fbf4dbca2c7f96aa0aa8d9287723247a5185)), the entire imported project compiled and all 121 named theorem axiom checks passed.

| Machine-checked theorem | Scope |
| --- | --- |
| `truncatedForward_intertwining` | Concrete finite C V = V D from Diophantine Sylvester coefficients |
| `truncatedForwardInverse_identity`, `truncatedInverseForward_identity` | Both inverse identities, from finite word substitution |
| `concrete_error_eq_integral` | Actual truncated ODE error as the concrete variation-of-constants integral |
| `a37_end_to_end_error_bound` | Actual quantitative first-block error in eigen-coordinates, mapped by Q |
| `a37_end_to_end_uniform_convergence` | Uniform convergence of the actual finite ODE family under the paper's smallness condition |
| `a37_end_to_end_logarithmic_order` | Explicit logarithmic accuracy bound in eigen-coordinates |

The audited theorems at #127 depend only on `propext`, `Classical.choice`, and `Quot.sound`. No matrix intertwining, inverse identity, propagator estimate, or error integral is an additional hypothesis of the end-to-end theorem. The zero-nonlinearity case is included.

The original-coordinate extension in `OriginalCoordinates.lean` uses the explicit tensor-power coordinate change from `TensorCoordinateChange.lean`, `QuadraticCoordinateChange.lean`, and `GeneralCoordinateChange.lean`. All four original-coordinate theorems compiled and passed the mandatory axiom whitelist check at #127:

| Theorem | Scope |
| --- | --- |
| `a37_original_error_bound` | Quantitative first-block error for arbitrary diagonalizable linear part |
| `a37_original_sup_error_bound` | Uniform supremum error bound on the compact time interval |
| `a37_original_uniform_convergence` | Actual truncated ODE solutions converge uniformly under the explicit smallness condition |
| `a37_original_logarithmic_order` | Explicit logarithmic sufficient truncation order for a requested tolerance |

The amplitude parameter M is any nonnegative uniform bound on the transformed exact solution. The theorem does not require the Siegel convex-hull condition because it proves the more general Diophantine case, which includes the official Siegel target. The only ODE solution hypotheses are the actual coordinate derivatives and exact lifted initial conditions. The explicit canonical finite solution construction is also verified: [CI #133](https://github.com/vexpaer/justsomepaper/actions/runs/46239963762), [commit 4ae18db7](https://github.com/vexpaer/justsomepaper/commit/4ae18db7965f0f2b739bce0675db925607a0e476), passed all 126 named axiom checks. `CanonicalTruncation.lean` constructs the finite approximant and proves its initial condition and ODE, and `a37_canonical_sup_convergence` establishes the literal supremum limit. The official Open Quantum Problems Lean Verified designation is a separate maintainer decision; see the [formal badge request on issue #35](https://github.com/jpbruneton/open_quantum_problems/issues/35#issuecomment-7252703699).

## Releases

- [v2.0.0 — end-to-end Lean formalization](https://github.com/vexpaer/justsomepaper/releases/tag/a37-carleman-siegel-convergence-v2.0.0)
- [v1.0.0 — original partial formalization](https://github.com/vexpaer/justsomepaper/releases/tag/a37-carleman-siegel-convergence-v1.0.0)

## Reproduction

### Lean 4

```bash
lake update
lake exe cache get
lake build A37Carleman
```

### Python

```bash
python3 verify_a37.py
```

## Citation

Wang, Ximing (2026). *Geometric Convergence of Carleman Linearization for Nonresonant Quadratic Systems in the Siegel Domain* (Version 2.0.0) [Preprint]. Zenodo. [10.5281/zenodo.24648732](https://doi.org/10.5281/zenodo.24648732) ([record 24648732](https://zenodo.org/records/24648732)). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.
