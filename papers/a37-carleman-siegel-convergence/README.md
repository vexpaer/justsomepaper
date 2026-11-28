# Open Quantum Problem A37: Geometric Carleman Convergence in the Siegel Domain

This package contains a complete mathematical proof, a Lean 4 formalization of the core estimates, and a reproducible numerical check for [Open Quantum Problem A37](https://openquantumproblems.com/p/A37): Carleman convergence for nonresonant spectra in the Siegel domain.

The official catalog, checked on 28–29 November 2026, still marks A37 as Open (Sharp), not Claimed solved, and has no Lean-verified badge. Jennings, Korzekwa, Lostaglio, Sornborger, Subasi, and Wang ([Quantum 10, 2233 (2026)](https://doi.org/10.22331/q-2026-10-08-2233), [arXiv:2509.07155](https://arxiv.org/abs/2509.07155)) proved geometric convergence in the Poincaré domain, and in the Siegel domain only under a decoupling assumption (Theorem 5.12) or for time-oscillating (F_2) (Theorem 5.13). Their general Siegel error bound contains a super-exponential factor (k!\,\Xi_\nu(k-1)) and does not imply convergence. Boreale and Collodi ([arXiv:2606.24473v1](https://arxiv.org/abs/2606.24473), 23 June 2026) gave degree-aware finite-horizon Carleman bounds; they do not treat the Siegel/Diophantine case. A literature, catalog, and GitHub check of [jpbruneton/open_quantum_problems](https://github.com/jpbruneton/open_quantum_problems) (including closed issues and `docs/reviews`) found no earlier complete public proof of the official general coupled Siegel target.

This manuscript proves a dimension-free smallness condition (R_{\mathrm{Siegel}}<1), depending only on the Diophantine exponent (\nu), the column sparsity (s), and (\|Q^{-1}F_2 Q^{\otimes 2}\|\sup_t\|Q^{-1}x(t)\|/\Delta), under which the first-block truncation error converges geometrically and (k=O(\log(T/\varepsilon))) suffices. The stated theorem does not assume Jennings' decoupling or oscillating-(F_2) restrictions, and it includes the purely imaginary coupled nondegenerate case highlighted in the official residual. This package is a first public complete proof in that sense. It is not a claim that the official catalog has already marked the problem Solved, and it is not a complete Lean formalization of the official main theorem (see below).

Author: Ximing Wang, vexpaer@gmail.com. Date: 28 November 2026.

Paper title: *Geometric Convergence of Carleman Linearization for Nonresonant Quadratic Systems in the Siegel Domain*.

## Contents

- `A37_Carleman_Siegel_Convergence.pdf` / `.tex` — English manuscript (9 pages).
- `A37Carleman.lean` and `A37Carleman/*.lean` — Lean 4 formalization of core estimates:
  - `SiegelTree.lean`: Siegel–Pöschel tree-cancellation lemma (`siegel_tree_denom_bound`) and Catalan bound
  - `Majorant.lean`: scalar majorant inversion (`majorantBlock_le`) and propagator geometric-series bound (`carleman_propagator_sum_le`)
  - `Operators.lean`: 1-column-sparse decomposition, dominated-entry Hadamard bound, tree operator bounds, and inverse-block induction
  - `MainTheorem.lean`: semigroup contraction, abstract propagator/error bounds, geometric convergence, and logarithmic truncation order
- `lakefile.toml`, `lean-toolchain` — Lean 4.33.1 / Mathlib project configuration. The Drive original listed Mathlib commit `0df444a360ea` in the manuscript and package README but did not pin it in `lakefile.toml`; the pin `rev = "0df444a360ea"` was added at publication time so CI can reproduce that revision. There is no `lake-manifest.json` in the original package.
- `verify_a37.py` — Python checks on an (N=2) golden-ratio purely imaginary coupled Siegel system and an (N=3) mixed non-normal Siegel system.

## Lean scope (important)

The Lean project formalizes the combinatorial tree bounds, majorant inversion, 1-column-sparse operator-norm estimates, and abstract propagator / integral / convergence theorems. It does **not** construct the actual truncated Carleman matrices in Lean, and it does **not** prove the block intertwining identity (\tilde C_k \tilde V_k = \tilde V_k \tilde D_k), the block inversion (\tilde V_k \tilde W_k = I), or the identification of the real ODE truncation error with the variation-of-constants integral. Those identities are given as analytic arguments in the paper and are checked numerically in `verify_a37.py`. The GitHub Actions workflow rebuilds the Lean project and audits the formalized theorems; it is not a machine-checked proof of the official A37 main theorem in full.

The submitter reports a `lake build` with Lean 4.33.1 and Mathlib `0df444a360ea`, with 0 errors, 0 warnings, 0 `sorry`, and `#print axioms` equal to `[propext, Classical.choice, Quot.sound]` on the formalized main theorems. This was not independently rebuilt before publication except through the CI workflow in this repository.

## Reproduction

### Lean 4

```bash
lake exe cache get
lake build A37Carleman
```

### Python

```bash
python3 verify_a37.py
```
