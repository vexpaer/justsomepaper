# Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm

**Author:** Ximing Wang, with AI assistance.

For every copy count \(n\), the injective norm of the unnormalized qutrit determinant after grouping the three parties is \((2/\sqrt3)^{\lfloor n/2\rfloor}\). For the qutrit Werner–Holevo channel, the maximum output operator norm is \(3^{-m}\) on \(2m\) copies and \(3^{-m}/2\) on \(2m+1\). The optimization is unrestricted within each grouped party.

An exact SU(3) moment calculation controls near-separable site marginals. Symmetric extendibility produces such marginals asymptotically, and supermultiplicativity then yields every finite-copy value. The separable regularized relative entropy of the two-qutrit antisymmetric state and the regularized minimum output Rényi-infinity entropy are both \(\tfrac12\log_2 3\). This is distinct from Werner-state distillability and the rank-three amplification theorem.

- [Original release PDF (pre-revision)](paper.pdf) · [LaTeX source](paper.tex) · [Priority and prior work](PRIORITY.md) · [Internal O.W.L. assessment](RATING.md)
- Run **python verify.py** with Python 3 and SymPy 1.14.0 to replay the finite Casimir and normalization calculations.
- Run `cd lean && python3 audit_all.py` under Lean 4.36.0 + Mathlib (see [lean/README.md](lean/README.md), [lean/lake_build.log](lean/lake_build.log), and [Lean CI](../../.github/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml)) for the **unconditional, end-to-end Lean 4 formalization of the main norm theorems** (45 libraries, 46 `Audit*.lean` files, 561 unique audited theorems, 0 errors, 0 code/linter warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, verified by [CI 52106686939](https://github.com/vexpaer/justsomepaper/actions/runs/52106686939)). `QutritFull.lean` unconditionally proves `actual_calibration_gate`, `qutrit_determinant_all_tensor_powers`, and `qutrit_werner_holevo_all_tensor_powers` directly for the unrestricted complex tensor and mixed-input Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$, including Banach diagonalization, Bell-monogamy good-site variance bounds, compact $U(3)$ Haar integration, $\mathfrak{su}(3)$ invariant classification, real SVD, sharp third-moment Casimir bounds, and determinant-twisted cubic residual orthogonality.

**Publication revision (2026-12-11) & full Lean upgrade (2026-12-27):** the LaTeX source contains expanded introduction, exact general calibration contraction, third-moment derivations, symmetric-extension and relative-entropy arguments, references, and AI/verification disclosures. The checked-in PDF is the previous release; the manuscript CI builds the revised PDF as an artifact. The earlier Lean 4.33.1 algebraic/conditional formalization has been superseded by the unconditional end-to-end main-norm Lean 4.36.0 + Mathlib formalization in `lean/` (`QutritFull.lean`). See [publication audit](PUBLICATION_AUDIT.md). Independent specialist review remains pending. The final relative-entropy equivalence and regularized entropy limit are not yet separate Lean declarations. [A finite 48-element twirl and scalar Jensen bridge](LEAN-ENTROPY-BRIDGE.md), with [exact replay](verify_entropy_twirl.py), prepares this remaining formalization without requiring a general data-processing theorem.

## Zenodo archive

- Version 1.0.0: [10.5281/zenodo.25125987](https://doi.org/10.5281/zenodo.25125987) — Mathematical manuscript and exact replay (the later Lean release is separate).
- Concept DOI: [10.5281/zenodo.25125986](https://doi.org/10.5281/zenodo.25125986).
- Author: Ximing Wang.
