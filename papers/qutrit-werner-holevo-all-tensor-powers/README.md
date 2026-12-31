# Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm

**Author:** Ximing Wang, with AI assistance.

For every copy count \(n\), the injective norm of the unnormalized qutrit determinant after grouping the three parties is \((2/\sqrt3)^{\lfloor n/2\rfloor}\). For the qutrit Werner–Holevo channel, the maximum output operator norm is \(3^{-m}\) on \(2m\) copies and \(3^{-m}/2\) on \(2m+1\). The optimization is unrestricted within each grouped party.

An exact SU(3) moment calculation controls near-separable site marginals. Symmetric extendibility produces such marginals asymptotically, and supermultiplicativity then yields every finite-copy value. The separable regularized relative entropy of the two-qutrit antisymmetric state and the regularized minimum output Rényi-infinity entropy are both \(\tfrac12\log_2 3\). This is distinct from Werner-state distillability and the rank-three amplification theorem.

- [Original release PDF (pre-revision)](paper.pdf) · [LaTeX source](paper.tex) · [Priority and prior work](PRIORITY.md) · [Internal O.W.L. assessment](RATING.md)
- Run **python verify.py** with Python 3 and SymPy 1.14.0 to replay the finite Casimir and normalization calculations.
- Run `cd lean && python3 audit_all.py` under Lean 4.36.0 + Mathlib (see [lean/README.md](lean/README.md), [lean/lake_build.log](lean/lake_build.log), and [Lean CI](../../.github/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml)) for the **unconditional, full-paper end-to-end Lean 4 formalization** (49 libraries, 50 `Audit*.lean` files, 635 unique audited theorems, 0 errors, 0 code/linter warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, verified by [CI 52310811965](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965), [artifact 18060950279](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965/artifacts/18060950279); prior main-norm CI [52106686939](https://github.com/vexpaer/justsomepaper/actions/runs/52106686939)). `QutritFull.lean` unconditionally proves `actual_calibration_gate`, `qutrit_determinant_all_tensor_powers`, and `qutrit_werner_holevo_all_tensor_powers` directly for the unrestricted complex tensor and mixed-input Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$, and `QutritEntropy*.lean` (`QutritEntropy`, `QutritEntropyTensor`, `QutritEntropyEquiv`, `QutritEntropyMatrix`) unconditionally proves the finite 48-element twirl, tensorized separable-cone invariance, Choi contraction equivalence, matrix-level `IsLeast` relative-entropy values (`e9_matrixRelEntropy_isLeast`, `e9_matrixRelEntropy_even`, `e9_matrixRelEntropy_odd`), and the regularized limit (`e9_matrixRelEntropy_limit`).

**Publication revision (2026-12-11) & full Lean upgrade (2026-12-28):** the LaTeX source contains expanded introduction, exact general calibration contraction, third-moment derivations, symmetric-extension and relative-entropy arguments, references, and AI/verification disclosures. The checked-in PDF is the previous release; the manuscript CI builds the revised PDF as an artifact. The earlier Lean 4.33.1 algebraic/conditional formalization has been superseded by the unconditional full-paper end-to-end Lean 4.36.0 + Mathlib formalization in `lean/` (`QutritFull.lean` + `QutritEntropy*.lean`, PR #17 & PR #18). See [publication audit](PUBLICATION_AUDIT.md) and [finite entropy bridge](LEAN-ENTROPY-BRIDGE.md). Independent specialist review remains pending.

## December 31: flat optimizer rigidity (new, not Lean-formalized)

[Supplement PDF](flat-optimizer-rigidity/paper.pdf) · [Scope and reproduction](flat-optimizer-rigidity/README.md). The all-copy norm argument can be simplified by the exact trace-cubic identity, without the sharp adjoint moment/Casimir step. In every even diagonal optimizer each pair marginal is either I₉/9 or has largest eigenvalue strictly > 1/2 (NPT/distillable, trace-norm PPT separation > 1/6). The graph of nontrivial pairs has degree at most 5,695; maximally mixed pairs give an exact isometric restriction. 2,491 exact checks. No complete optimizer classification or higher-dimensional claim. The original parent Lean verification and historical releases remain unchanged; this supplement has no new Lean verification.

## Zenodo archive

- Version 1.0.0: [10.5281/zenodo.25125987](https://doi.org/10.5281/zenodo.25125987) — Mathematical manuscript and exact replay (the later Lean release is separate).
- Concept DOI: [10.5281/zenodo.25125986](https://doi.org/10.5281/zenodo.25125986).
- Author: Ximing Wang.
