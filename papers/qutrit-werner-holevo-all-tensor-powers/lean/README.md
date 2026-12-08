# Lean 4 Formalization: Exact Tensor Powers of the Qutrit Determinant & Werner–Holevo Output Operator Norm

Pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, **190 proved theorems**, 3,473 lines across 8 `.lean` files) of the algebraic, representation-theoretic, and supermultiplicative core of `paper.tex` and `verify.py`.

## Verification Gate (Local Build & Axiom Audit)

Reproduce from this directory:

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Build result** (recorded in [`lake_build.log`](lake_build.log)): **0 errors, 0 warnings** across all 9 build jobs.
- **Forbidden tokens**: **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**.
- **Axiom audit** (`Audit.lean`, 33 main theorems): every theorem depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (`eps_sq_sum_eq_six`, `casimir_adjoint_eq_neg6`, `df_identities_true`, `K8_self_adjoint_true`, `K8_scalar_eigen_true`, `K8_minimal_poly_true`, and `K8_multiplicity_8` depend on **zero** axioms).

## 1-to-1 Paper-to-Lean Theorem Map

| Paper (`paper.tex` / `verify.py`) | Lean 4 Module & Declaration | What Is Proved |
| --- | --- | --- |
| §1, eq. (1): Schmidt parity bound `‖B ⊗ ε‖_inj = (2/√3) ‖B‖_inj` | `QutritWH/LeviCivita.lean`: `am_gm_three`, `schmidt_parity_bound`, `schmidt_parity_tight`, `eps_sq_sum_eq_six`, `eps_norm_beta_sq` | Exact 3-variable AM-GM (`27 xyz ≤ (x+y+z)³`), `(6 b₁ b₂ b₃)² ≤ 4/3` for `b₁²+b₂²+b₃²=1`, exact equality at flat weights `b_i² = 1/3`, and `∑ ε_{abc}² = 6`, `6²/27 = 4/3`. |
| §2, Lemma 2 (`cal`): equivariant contraction `M(det) = (2/3) I`, `M(det'(U)[HU]) = H` | `QutritWH/Calibration.lean`: `M_E9_int`, `M_det_eq_two_thirds_id`, `coeffDiag_exact`, `M_deriv_diag_equivariant` | Exact kernel-verified contraction `M(E9) = 4 I₉` (`M(det) = (2/3) I₉`) and symbolic proof over any `OrderedField K` that `M(T_H)_{kl} = δ_{kl} r_i c_a` for every two-sided trace-free diagonal `H_{(i,a)} = r_i c_a` (`∑ r_i = 0, ∑ c_a = 0`). |
| §3, eq. (2): variance gate & separable bound `v ≤ 1/4` | `QutritWH/Calibration.lean`: `calibration_variance_gate`, `tr_sq_ge_three_of_tr_three`, `separable_variance_bound` | `R²(1 + 4s²) ≤ 1 + 3s² + 2s³ ⟹ R² ≤ 1 + s²(2s - 1)/(1 + 4s²)` (`v ≤ 1/4 ⟹ R² ≤ 1`), plus `Tr(G_B) = 3 ⟹ Tr(G_B²) ≥ 3` and `(Tr(G²) - Tr(G_B²)/3)/8 ≤ 1/4`. |
| §3, Lemma 3 (`cubic`) & `verify.py`: SU(3) adjoint Casimir, `3D+F=1/2`, `Sym²(su(3))` spectrum, zero-sum quadratic bound | `QutritWH/SU3Casimir.lean`: `casimir_adjoint_eq_neg6`, `df_identities_true`, `K8_self_adjoint_true`, `K8_scalar_eigen_true`, `K8_minimal_poly_true`, `K8_multiplicity_8`, `sym_sq_positivity`, `zero_sum_quadratic_F_bound` | Exact Gell-Mann basis `∑ (1/g_k) A_k² = -6 I₈`, `3 D_{ij} + F_{ij} = 1/2`, `∑_j F_{ij} = 3/2`, `‖d‖² = 20/3`, `‖f‖² = 12`, `D K₃₆ = K₃₆ᵀ D`, `K₃₆ P = (3/2) P`, `(K₃₆ - 3/4 I)(K₃₆ + 1/2 I) = (3/2) P`, trace multiplicity `1 + 8 + 27 = 36`, and spectral-free algebraic proof of `wᵀ F w ≤ (3/4) ‖w‖²` for all zero-sum `w : Fin 8 → K`. |
| §3, Lemma 3 (`cubic`) & `verify.py`: sharp third moment `\|𝔼 Y³\| ≤ 2 v^{3/2}` | `QutritWH/ThirdMoment.lean`: `cs_d_f_bound`, `centered_cubic_expansion`, `verify_py_endpoint_certificates`, `centered_endpoint_poly_bound`, `third_moment_scaled_bound` | Exact square identity `(u+v)² ≤ 1/120`, centered SVD expansion `C(μ 1 + w) = 2 μ³ + (μ/10) wᵀ F w + C(w)`, zero-calculus polynomial proof `(1 + (3/10)t² + b t³)² ≤ (1 + t²)³` on `[0, √7]` (`b² = 16/15`), all `verify.py` rational certificates, and scaled bound `128 C(s)² ≤ 1`. |
| §4 Finale: supermultiplicativity + ratio-limit-1 upgrade | `QutritWH/AsymptoticUpgrade.lean`: `Q_archimedean`, `bernoulli_ineq`, `small_eps_pow_lt`, `supermult_ratio_limit_one_forces_eq_one` | Elementary Archimedean proof (no logarithms) that supermultiplicative `a_m ≥ 1` with `a_{m+1}/a_m → 1` forces `a_k = 1` for every finite `k`. |
| Theorem 1 & §5: all tensor powers, Werner–Holevo channel norms, tripartite overlap | `QutritWH/LeviCivita.lean`: `eps_contraction_int`, `eps_contraction_field`, `channel_norm_even`, `channel_norm_odd`, `tripartite_overlap_even`, `tripartite_overlap_odd`; `QutritWH/AsymptoticUpgrade.lean`: `main_theorem_all_tensor_powers` | `∑_c ε_{abc} ε_{dec} = δ_{ad}δ_{be} - δ_{ae}δ_{bd}` (`ε/√2` isometry onto `P_-`), and full Theorem 1: `t_{2m}² = t_{2m+1}² = (4/3)^m`, `ν_∞(Φ^{⊗ 2m}) = 3^{-m}`, `ν_∞(Φ^{⊗ (2m+1)}) = 3^{-m}/2`, and tripartite geometric overlap `t_n² / 6^n`. |

## Transparent Scope Boundary

This pure Lean 4 library formally verifies the complete algebraic, representation-theoretic, and supermultiplicative core above (and supersedes all finite checks in `verify.py` inside Lean's kernel). The analytic/topological ingredients external to this pure algebraic library remain in `paper.tex`:
- Banach's theorem for symmetric complex trilinear forms (`paper.tex` §1) and Gram–Schmidt orthonormalization;
- Haar integration on `SU(3)`, Schur orthogonality for the degree-3 Cauchy decomposition (`paper.tex` Lemma 2), and SVD reduction of the third moment (`paper.tex` Lemma 3);
- Compactness, symmetric extendibility, and the finite-dimensional quantum de Finetti theorem (`paper.tex` Lemma 4);
- Twirling and relative-entropy-of-entanglement identification (`paper.tex` §5).
