# Lean 4 Formalization: *The Exact Effect of a Bell Ancilla on PPT Relative Entropy*

This directory contains a standalone, zero-dependency **Lean 4.33.1** end-to-end formalization (no Mathlib, no external packages; 9 library modules, 11 `.lean` files, 6,173 lines, 292 theorems/lemmas, 62 axiom-audited headline theorems) of the mathematical theorems, concrete finite-dimensional bipartite matrix realizations, and exact rational certificates from `../paper.tex` and `../verify.py`.

## Build & Audit

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Build result**: 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, 0 custom axioms.
- **Axiom check**: `Audit.lean` verifies via `#print axioms` that all **62** headline theorems depend solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). Full build and audit output is recorded in `lake_build.log`, and every push is gated by `.github/workflows/ppt-bell-assistance-lean.yml`.

## Paper-to-Lean Theorem Map

| Paper Result | Lean Module | Key Verified Theorems |
|---|---|---|
| **Concrete Finite-Dimensional Matrix Model** (`SymBipMat K dA dB`, `Φ_d`, `F_d`, `P_±`, `Φ_d^Γ = (1/d) F_d`, Bell-twirl block coefficients, concrete `n×n` Werner partial transpose & feasibility bridge) | `PPTBell/EndToEndMatrixModel.lean` | `SymBipMat.quadForm_nonneg_of_psd`, `pt_phiMat`, `tr_phiMat`, `psd_phiMat`, `bell_twirl_pt_block_coefficients`, `pt_werner_combo`, `werner_isotropic_pt_iff_feasible` |
| **Theorem 1** (Single-system reduction $\mathcal{K}_{1/d}$, uniform bound $\log(1+1/d)$, monotonicity, Rényi transfer, Archimedean limit closures $K^\infty = E_{\mathrm{PPT}}^\infty$ & $K(\Phi_d \otimes \rho) = \log d + K(\rho)$) | `PPTBell/SingleSystemReduction.lean`, `PPTBell/EndToEndTheorems.lean` | `twirled_ppt_iff_kappa_feasible`, `kappa_feasible_mono`, `uniform_bell_bound_witness`, `theorem1_log_gap_at_one`, `regularization_gap_bound`, `regularization_gap_lt`, `bell_additivity_sandwich`, `regularization_limit_eq`, `bell_additivity_exact_limit`, `renyi_uniform_bell_bound` |
| **Theorem 2 & Proposition 2** (Finite-$d$ stabilization, exact Rains stabilization criterion, first-order linear regime bounds, strict monotonicity divergence drop) | `PPTBell/Stabilization.lean`, `PPTBell/EndToEndTheorems.lean` | `dual_support_bound`, `dual_rains_case`, `rains_stabilization_iff`, `strict_monotonicity_mixture_feasible`, `first_order_linear_regime_bounds`, `strict_monotonicity_divergence_gap` |
| **Theorem 3 / Theorem 4** (Concrete `2×2` sign-block rigidity & off-diagonal defect bound, `3×3` block-matrix kernel cancellation, quadratic $1/d^2$ lower & upper scaling) | `PPTBell/Stabilization.lean`, `PPTBell/EndToEndTheorems.lean` | `block2_sign_rigidity`, `block3_kernel_cancellation`, `frobenius_defect_bound`, `quadratic_lower_scaling`, `quadratic_upper_scaling` |
| **Theorem 5** (Exact closed form for Werner states in all dimensions $n \ge 3$ & $d \ge 1$, PPT regime $0 \le p \le 1/2$, sharpness of Theorem 1) | `PPTBell/WernerClosedForm.lean`, `PPTBell/EndToEndTheorems.lean` | `werner_x_le_uInf`, `werner_x_le_uFin`, `werner_uFin_le_uInf_iff`, `werner_optimizer_feasible`, `binary_kl_lower_bound`, `werner_optimal_interior`, `werner_optimal_symmetry_boundary`, `werner_optimal_upper_boundary`, `werner_antisymmetric_lower_bound`, `werner_sharpness_identity`, `werner_ppt_regime_zero` |
| **Theorem 6, Propositions 3–4, Remark 1 & Concrete `9×9` Qutrit Realization** (Explicit `9×9` matrix `qutritMat`, trace/PT/PSD bridge, strict four-way separation $R < K < F_2 < E_{\mathrm{PPT}}$, boundary/binegativity/singularity certificates, unified master theorem) | `PPTBell/QutritCertificates.lean`, `PPTBell/EndToEndQutritAndMaster.lean` | `sylvester_sos_identity`, `psd3_of_strict_sylvester`, `Sym3Q.isPSD3_of_isStrictPDB`, `avgLog_bounds_of_checkAllShiftsB`, `cert1_rains_state_and_upper` – `cert9_simultaneous_singularity`, `qutrit_four_way_strict_separation`, `tr_qutritMat`, `pt_qutritMat_block`, `psd_qutritMat_of_nonneg`, `qutrit_concrete_9x9_separation`, `ppt_bell_assistance_end_to_end_master` |

## Scope & Transparency Boundary

This formalization is self-contained in pure Lean 4 without Mathlib:

1. **Fully verified in Lean 4 (zero `sorry`, kernel-checked, CI-gated)**:
   - Ordered field arithmetic, finite sums, Cauchy–Schwarz, exact rational field `RatC`, and sound degree-3 rational `2 atanh` enclosures for `log` (`PPTBell/RatBasic.lean`, `PPTBell/OrderedLog.lean`).
   - Concrete finite-dimensional bipartite real symmetric matrix space `SymBipMat K dA dB` instantiating `BipartiteOperatorSpace` and `BipartiteInnerProductSpace`, explicit Bell projector `Φ_d`, swap `F_d`, projectors `P_±`, `Φ_d^Γ = (1/d) F_d`, exact Bell-twirled PT block coefficients, and concrete `n×n` Werner states with exact isotropic partial transpose and feasibility equivalence (`PPTBell/EndToEndMatrixModel.lean`).
   - Exact algebraic reduction to $\mathcal{K}_{1/d}$, uniform $\log(1+1/d)$ bound (including transfer to Petz/sandwiched/geometric Rényi divergences), Archimedean limit closures $K^\infty = E_{\mathrm{PPT}}^\infty$ and $K(\Phi_d \otimes \rho) = \log d + K(\rho)$, dual support-function & Rains stabilization criterion, first-order linear regime bounds, strict monotonicity divergence drop, concrete $2\times 2$ sign-block rigidity and off-diagonal defect bound, $3\times 3$ kernel cancellation, and quadratic $1/d^2$ lower & upper scaling (`PPTBell/SingleSystemReduction.lean`, `PPTBell/Stabilization.lean`, `PPTBell/EndToEndTheorems.lean`).
   - Complete three-regime closed-form optimality proof for $n$-dimensional Werner states ($n > 2, d \ge 1$) plus the PPT closure on $0 \le p \le 1/2$ and sharpness identity achieving $\log(1 + 1/d)$ (`PPTBell/WernerClosedForm.lean`, `PPTBell/EndToEndTheorems.lean`).
   - Concrete $9\times 9$ two-qutrit matrix realization `qutritMat` with first-principles trace, partial-transpose block diagonalization, and constructive 9-term rank-1 PSD proof, paired with kernel-checked `decide` verification of all 9 exact rational qutrit certificates from `../verify.py` and the unified `ppt_bell_assistance_end_to_end_master` theorem (`PPTBell/QutritCertificates.lean`, `PPTBell/EndToEndQutritAndMaster.lean`).
2. **Explicit analytic interface boundary (zero Mathlib)**:
   - `OrderedFieldWithLog` axiomatizes the real logarithm's standard analytic properties (`log_one`, `log_mul`, `log_le_sub_one`, and the degree-3 `atanh` Taylor inequalities on $[1, 2]$) rather than constructing $\mathbb{R}$ and $\ln$ from Dedekind cuts; standard finite-dimensional complex spectral decomposition, strong Slater duality, and data-processing/twirling invariance of quantum relative entropy are invoked at the analytic boundary.
