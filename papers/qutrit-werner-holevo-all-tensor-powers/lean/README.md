# Lean 4 Formalization: Exact Tensor Powers of the Qutrit Determinant and the Werner–Holevo Output Operator Norm

[![Lean 4.33.1 CI](https://github.com/vexpaer/justsomepaper/actions/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml)

Pure **Lean 4.33.1** (`leanprover/lean4:v4.33.1`) algebraic/model formalization and conditional integration theorem — **zero Mathlib**, **zero external dependencies**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `unsafe`**, **zero custom axioms**, and **zero compiler warnings** — covering selected algebraic, representation-theoretic and ordered-field model statements of `../paper.tex` and `../verify.py`.

## Build & Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (`lean-toolchain`)
- **Scale**: **9 library modules** (**11 `.lean` files** including `QutritWH.lean` and `Audit.lean`), **5,674 lines**, **228 theorems & lemmas**
- **Build**: `lake clean && lake build` — **12/12 jobs succeeded**, 0 errors, 0 warnings (`lake_build.log`)
- **Axiom Audit**: `lake env lean Audit.lean` — all **54 headline theorems** depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, `[propext]`, or no axioms)
- **CI Workflow**: `.github/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml`

```bash
cd papers/qutrit-werner-holevo-all-tensor-powers/lean
lake clean && lake build && lake env lean Audit.lean
```

## Module Map

| File | Lines | Theorems | Scope & Key Verified Results |
|---|---:|---:|---|
| `QutritWH/RatBasic.lean` | 1,020 | 118 | Self-contained `OrderedField K` typeclass, exact rational field `Q`, `ofNat`/`ofInt` homomorphisms, finite sums `fsum`, and finite-sum Cauchy–Schwarz (`fsum_cauchy_schwarz`). |
| `QutritWH/LeviCivita.lean` | 381 | 24 | Exact `eps` tensor, contraction `∑_c ε_{abc} ε_{dec} = δ_{ad} δ_{be} - δ_{ae} δ_{bd}`, 3-variable AM-GM, Section 1 Schmidt parity bound `(6 b₁b₂b₃)² ≤ 4/3` & flat-weight tightness, Section 5 channel norm & tripartite overlap closed forms. |
| `QutritWH/Calibration.lean` | 394 | 16 | Section 2 equivariant contractions `M(det) = (2/3) I₉` and `M(det'(U)[HU]) = H`, Section 3 variance gate `R² ≤ 1 + s²(2s-1)/(1+4s²)`, `Tr(G_B)=3 ⟹ ‖G_B‖² ≥ 3`, and separable variance bound `v ≤ 1/4`. |
| `QutritWH/SU3Casimir.lean` | 659 | 19 | Exact Gell-Mann commutator matrices `A₀..A₇`, adjoint Casimir `∑ (1/g_k) A_k² = -6 I₈`, quartic identities `3 D_{ij} + F_{ij} = 1/2`, `∑_j F_{ij} = 3/2`, `Sym²(su(3))` operator `K₃₆` minimal polynomial `(K₃₆ - 3/4 I)(K₃₆ + 1/2 I) = (3/2) P` (`1+8+27=36`), and spectral-free `wᵀ F w ≤ (3/4)‖w‖²` for all zero-sum `w`. |
| `QutritWH/ThirdMoment.lean` | 583 | 5 | Algebraic proof of Lemma 3 (`|𝔼 Y³| ≤ 2 v^{3/2}`): Cauchy–Schwarz `d`/`f` bound `(u+v)² ≤ 1/120`, centered SVD cubic expansion, zero-calculus polynomial bound on `[0, √7]`, `verify.py` rational certificates, and `128 C(s)² ≤ 1`. |
| `QutritWH/AsymptoticUpgrade.lean` | 362 | 8 | Archimedean property (`Q_archimedean`), Bernoulli's inequality, Section 4 supermultiplicativity + ratio-limit-1 upgrade (`∀ k, a k = 1`), and Theorem 1 (`main_theorem_all_tensor_powers`). |
| `QutritWH/EndToEndReductions.lean` | 827 | 16 | **Sections 1–2 concrete operational & algebraic bridges**: 3-vector Gram–Schmidt reduction for alternating trilinear forms (`gram_schmidt_3_alternating_bound`), concrete alternating expansion `(B ⊗ ε)(x,x,x) = 6 b₀b₁b₂ B(v₀,v₁,v₂)` with `(4/3)` bound & tightness (`section1_parity_bound_and_tight`), double contraction `∑ ε_{ijk} ε_{ijl} = 2 δ_{kl}` & first-order optimality `M(T) = 2 R G` (`first_order_optimality_implies_M_eq_2RG`), **full** two-sided trace-free diagonal equivariance (`M_deriv_general_diag_equivariant`, removing rank-1 restriction), and concrete `9×9` `H₀ = G - (1/3) I₃ ⊗ G_B` orthogonal decomposition (`H0OfG_exact_properties`). |
| `QutritWH/EndToEndMomentsAndSep.lean` | 812 | 15 | **Sections 2–4 end-to-end bridges**: direct moment-to-gate derivation from Lemmas 2–3 (`calibration_moment_gate_from_lemmas`), third-moment rescaling & uniform sharpness (`third_moment_rescaling_bound`, `third_moment_sharp_uniform`), spectral-free concrete finite separable `9×9` Gram purity & variance bound (`separable_quad9_le_normSq`, `separable_gram_purity_and_H0_bound`: `zᵀ G z ≤ ‖z‖²`, `‖G‖_{HS}² ≤ 3`, `‖H₀(G)‖_{HS}² / 8 ≤ 1/4`), encoded-state marginal `Tr_E |Ψ⟩⟨Ψ| = (1/3) Gᵀ` & transpose invariance (`encoded_state_marginal_and_transpose`), `H₀` Hilbert–Schmidt contraction (`H0_contraction_hs`), quantitative variance-gate continuity (`variance_gate_quantitative_continuity`), and Theorem 1 wiring (`theorem1_from_separable_marginals`). |
| `QutritWH/EndToEndChannelAndMaster.lean` | 520 | 7 | **Section 5 concrete channel/Choi identities & master theorem**: `Φ_WH(X) = (Tr(X) I₃ - Xᵀ)/2` trace/symmetry preservation (`whChannel_trace_and_symm`), antisymmetric Choi projector `P_- = (I₉ - F)/2` symmetry/idempotence/`Tr(P_-)=3` (`choiPMinus_projector_properties`), pure-input Lagrange & Choi identities with exact single-copy max `1/2` attained at `(e₀, e₁)` (`whChannel_pure_input_identities_and_max`), twirled-REE & tripartite overlap power laws (`twirled_ree_and_overlap_powers`), and the master integration theorem (`qutrit_wh_end_to_end_master`). |
| `QutritWH.lean` / `Audit.lean` | 116 | — | Top-level library import and 54-theorem `#print axioms` audit script. |

## Paper-to-Lean 1-to-1 Traceability

| Paper Statement (`paper.tex`) | Verified Lean Theorem(s) |
|---|---|
| §1 Gram–Schmidt reduction for alternating trilinear forms | `EndToEnd.gram_schmidt_3_alternating_bound` |
| §1 Eq. (1) Parity bound `(B ⊗ ε)(x,x,x)² ≤ (4/3) B(v₀,v₁,v₂)²` & tightness | `EndToEnd.tensorEpsDiag_eq_six`, `EndToEnd.section1_parity_bound_and_tight`, `schmidt_parity_bound`, `schmidt_parity_tight` |
| §2 First-order optimality `M(T) = 2 R G` | `EndToEnd.eps_double_contraction_int`, `EndToEnd.first_order_optimality_implies_M_eq_2RG` |
| §2 Lemma 2 Equivariant contractions `M(det) = (2/3) I` & `M(T_H) = H` (all two-sided trace-free diagonal `H`) | `M_det_eq_two_thirds_id`, `EndToEnd.M_deriv_general_diag_equivariant`, `M_deriv_diag_equivariant` |
| §2–§3 Concrete `9×9` `H₀ = G - (1/3) I₃ ⊗ G_B` orthogonal decomposition & `‖G_B‖² ≥ 3` | `EndToEnd.H0OfG_exact_properties`, `tr_sq_ge_three_of_tr_three` |
| §2–§3 Variance gate `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³` & `s ≤ 1/2 ⟹ R² ≤ 1` | `EndToEnd.calibration_moment_gate_from_lemmas`, `calibration_variance_gate` |
| §3 SU(3) Gell-Mann Casimir, `Sym²(su(3))` minimal polynomial & `wᵀ F w ≤ (3/4)‖w‖²` | `casimir_adjoint_eq_neg6`, `df_identities_true`, `K8_minimal_poly_true`, `K8_multiplicity_8`, `zero_sum_quadratic_F_bound` |
| §3 Lemma 3 Sharp third moment `|𝔼 Y³| ≤ 2 v^{3/2}` & uniform sharpness | `cs_d_f_bound`, `centered_cubic_expansion`, `centered_endpoint_poly_bound`, `third_moment_scaled_bound`, `EndToEnd.third_moment_rescaling_bound`, `EndToEnd.third_moment_sharp_uniform` |
| §4 Lemma 4 Separable `9×9` Gram purity (`‖G‖_{HS}² ≤ 3`), `‖H₀(G)‖_{HS}² / 8 ≤ 1/4`, marginal transpose invariance & `H₀` contraction | `EndToEnd.separable_quad9_le_normSq`, `EndToEnd.separable_gram_purity_and_H0_bound`, `EndToEnd.encoded_state_marginal_and_transpose`, `EndToEnd.H0_contraction_hs` |
| §4 Supermultiplicativity upgrade & Theorem 1 (all tensor powers `n ≥ 1`) | `EndToEnd.variance_gate_quantitative_continuity`, `supermult_ratio_limit_one_forces_eq_one`, `main_theorem_all_tensor_powers`, `EndToEnd.theorem1_from_separable_marginals` |
| §5 Channel `Φ_WH`, Choi projector `P_-`, single-copy max `1/2`, twirled REE & tripartite overlap | `EndToEnd.whChannel_trace_and_symm`, `EndToEnd.choiPMinus_projector_properties`, `EndToEnd.whChannel_pure_input_identities_and_max`, `EndToEnd.twirled_ree_and_overlap_powers`, `channel_norm_even`, `channel_norm_odd`, `tripartite_overlap_even`, `tripartite_overlap_odd` |
| §§1–5 Master End-to-End Integration | `EndToEnd.qutrit_wh_end_to_end_master` |

*Scope note*: Purely analytic/topological ingredients from classical functional analysis and quantum information theory (Banach's symmetric tensor theorem, Haar integration / Schur orthogonality on `SU(3)`, compactness / quantum de Finetti limit extraction) remain in `../paper.tex` and supply the exact hypotheses consumed by `EndToEnd.qutrit_wh_end_to_end_master`.

**Semantic boundary (publication audit, 2026-12-11):** the master theorem is quantified over an abstract `t2 : Nat → K`, not defined as the supremum over complex tensors. It assumes `hsuper`, `hparity`, `hgate`, and `hsep_lim`. The separable Gram model uses real/ordered-field matrices of the form `Mᵀ M ⊗ Nᵀ N`; it is not the full complex Hermitian state space. The third-moment endpoint theorem also takes its centered cubic bound as a hypothesis. Consequently these results are kernel-verified statements with meaningful algebraic coverage, not a complete kernel-checked proof of the original analytic main theorem. The manuscript provides the remaining analytic arguments. The module names containing `EndToEnd` are historical identifiers, not a completeness certification.
