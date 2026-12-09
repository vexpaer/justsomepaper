# Lean 4 Formalization: *The Exact Effect of a Bell Ancilla on PPT Relative Entropy*

This directory contains a standalone, zero-dependency **Lean 4.33.1** formalization (no Mathlib, no external packages) of the core mathematical theorems and exact rational certificates from `../paper.tex` and `../verify.py`.

## Build & Audit

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Build result**: 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms.
- **Axiom check**: `Audit.lean` verifies via `#print axioms` that every headline theorem depends solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). Full build and audit output is recorded in `lake_build.log`.

## Paper-to-Lean Theorem Map

| Paper Result | Lean Module | Key Verified Theorems |
|---|---|---|
| **Theorem 1** (Single-system reduction $\mathcal{K}_{1/d}$, uniform bound $\log(1+1/d)$, monotonicity) | `PPTBell/SingleSystemReduction.lean` | `twirled_ppt_iff_kappa_feasible`, `kappa_feasible_mono`, `uniform_bell_bound_witness`, `theorem1_log_gap_at_one` |
| **Theorem 2** (Universal regularization equality $E_{\mathrm{PPT}}^\infty = R^\infty$) | `PPTBell/SingleSystemReduction.lean` | `regularization_gap_bound`, `regularization_gap_lt` |
| **Proposition 1 & Corollary 1** (Bell-assisted PPT subadditivity / additivity sandwich) | `PPTBell/SingleSystemReduction.lean` | `bell_additivity_sandwich` |
| **Theorem 3** (Finite-$d$ stabilization & exact Rains stabilization criterion $R = E_{\mathrm{PPT}}$) | `PPTBell/Stabilization.lean` | `dual_support_bound`, `dual_rains_case`, `rains_stabilization_iff` |
| **Proposition 2** (Strict monotonicity below stabilization threshold) | `PPTBell/Stabilization.lean` | `strict_monotonicity_mixture_feasible` |
| **Theorem 4** (Asymptotic $1/d^2$ convergence / Frobenius defect cancellation) | `PPTBell/Stabilization.lean` | `block3_kernel_cancellation`, `frobenius_defect_bound`, `quadratic_lower_scaling` |
| **Theorem 5** (Exact closed form for Werner states in all dimensions $n \ge 3$ & $d \ge 1$; sharpness of Theorem 1) | `PPTBell/WernerClosedForm.lean` | `werner_x_le_uInf`, `werner_x_le_uFin`, `werner_uFin_le_uInf_iff`, `werner_optimizer_feasible`, `binary_kl_lower_bound`, `werner_optimal_interior`, `werner_optimal_symmetry_boundary`, `werner_optimal_upper_boundary`, `werner_antisymmetric_lower_bound`, `werner_sharpness_identity` |
| **Theorem 6** (Strict four-way qutrit separation $R < E_{\mathrm{PPT}}(\Phi_2) < E_{\mathrm{PPT}}(\Phi_3) < E_{\mathrm{PPT}}$) | `PPTBell/QutritCertificates.lean` | `sylvester_sos_identity`, `psd3_of_strict_sylvester`, `Sym3Q.isPSD3_of_isStrictPDB`, `avgLog_bounds_of_checkAllShiftsB`, `cert1_rains_state_and_upper` – `cert6_ppt_dual_lower`, `qutrit_four_way_strict_separation` |
| **Proposition 3** (Boundary example with $E_{\mathrm{PPT}}(\Phi_2) = R < E_{\mathrm{PPT}}$) | `PPTBell/QutritCertificates.lean` | `cert7_boundary_example` |
| **Proposition 4** (Rank-4 positive binegativity on $3 \otimes 3$) | `PPTBell/QutritCertificates.lean` | `cert8_positive_binegativity_rank4` |
| **Remark 1** (Simultaneous singularity of primal and dual optimizers) | `PPTBell/QutritCertificates.lean` | `cert9_simultaneous_singularity` |

## Scope & Transparency Boundary

This formalization is self-contained in pure Lean 4 without Mathlib, and explicitly separates the Lean-verified core from standard finite-dimensional functional analysis interfaces:

1. **Fully verified in Lean 4 (zero `sorry`, kernel-checked)**:
   - Ordered field arithmetic, finite sums, Cauchy–Schwarz, exact rational field `RatC`, and sound degree-3 rational `2 atanh` enclosures for `log` (`PPTBell/RatBasic.lean`, `PPTBell/OrderedLog.lean`).
   - Exact algebraic equivalence between $U \otimes \bar{U}$-twirled PPT feasibility on $\mathcal{H}_{AB} \otimes \mathbb{C}^d \otimes \mathbb{C}^d$ and the single-system cone $\mathcal{K}_{1/d}$, the uniform $(1 + 1/d)$ rescaling witness, regularization gap bounds, and the additivity sandwich (`PPTBell/SingleSystemReduction.lean`).
   - Dual support-function bounds, the Rains stabilization equivalence, strict monotonicity via mixture feasibility, and the $3 \times 3$ block-matrix kernel cancellation and quadratic $1/d^2$ Frobenius defect scaling (`PPTBell/Stabilization.lean`).
   - Complete three-regime closed-form optimality proof for $n$-dimensional Werner states ($n > 2, d \ge 1$), including binary KL first-order optimality and the sharpness identity achieving $\log(1 + 1/d)$ (`PPTBell/WernerClosedForm.lean`).
   - Soundness of strict Sylvester $3 \times 3$ PSD certificates (`sylvester_sos_identity`), sound shift-reduced `avgLog` interval bounds, and kernel-checked `decide` verification of all 9 exact rational qutrit certificates from `../verify.py`, yielding the strict four-way separation $0.503340 < 0.504 < 0.504006 < 0.564477 < 0.565 < 0.586504 < 0.596233 < 0.597 < 0.603414$ (`PPTBell/QutritCertificates.lean`).
2. **Abstracted as typeclass interfaces (not rebuilt from scratch without Mathlib)**:
   - `OrderedFieldWithLog` axiomatizes the real logarithm's standard analytic properties (`log_one`, `log_mul`, `log_le_sub_one`, and the degree-3 `atanh` Taylor inequalities on $[1, 2]$) rather than constructing $\mathbb{R}$ and $\ln$ from Dedekind cuts.
   - `BipartiteOperatorSpace` and `BipartiteInnerProductSpace` axiomatize finite-dimensional Hermitian operator spaces with trace, partial transpose, PSD cone, and Hilbert–Schmidt inner product (used for Theorems 1–4); finite-dimensional spectral decomposition, strong Slater duality, and data-processing/twirling invariance of quantum relative entropy are stated at the interface boundary.
