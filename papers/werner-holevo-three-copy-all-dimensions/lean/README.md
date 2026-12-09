# Lean 4 Formalization: Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail

Standalone, zero-dependency **Lean 4.33.1** formalization (no Mathlib, no external packages) of the structural, representation-theoretic, certificate-validity, perturbation-tail, network-nonlocality, and concurrence-inequality results in *Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail* (`papers/werner-holevo-three-copy-all-dimensions/`).

## Build & Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Build status**: 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms.
- **Scale**: 6 library modules + root aggregator + axiom audit (`4,064` lines, `238` theorems/lemmas, `83` definitions/structures/instances, `54` audited headline theorems strictly within standard Lean axioms `[propext, Classical.choice, Quot.sound]` or axiom-free).
- **Build & audit log**: see [`lake_build.log`](lake_build.log).

## Module Overview & Paper-to-Lean Mapping

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| `WHTensorNorm/RatBasic.lean` | Preliminaries | Self-contained `OrderedField` typeclass with exact `Rat` instance and algebraic/order lemmas |
| `WHTensorNorm/S3Orbits.lean` | §2, §3, §5, §8 | Concrete `S_3` group (`S3.mul_assoc`, `conjugacy_class_sizes`), exact `2×2` standard irrep (`stdRep2x_hom`, `stdRep2x_trace`), local partial-transpose test matrices (`partialTransposeLocal_s12_symm`, Eq. 2), Burnside orbit counts (`orbit_count_n3..n8`: `14, 10, 54, 26, 154, 57`; `symmetry_group_orders`: `8, 72`; `seven_copy_matching_count`: `105`), and `6×6` convolution matrix `convL` exact eigenspaces (`convL_on_triv`, `convL_on_sgn`, `convL_on_std`) |
| `WHTensorNorm/ChannelAndBounds.lean` | §1, §2, §5, §7, §8 | Two-copy Cauchy–Schwarz diagonal-dominance proof (`two_copy_upper_bound`, `two_copy_attainment`), `d = 2` coincidence (`hsepPaired_at_d2`), exact `y = 2/(d-1)` & `g = 1+y` parameter identities (`paramY_bounds`, `dim_from_paramY`, `inv_paramG_add_one_pow`), exact norms `nuInf_n3..n8` (Theorems 1–4, 7), Theorem 5 `d = 4, 5` values (`27/1024, 1/648, 4/125, 1/4000`), and seven-copy supremum/gap (`seven_copy_sup_and_gap`: `< 1/16`, gap `≤ 3/(16d)`) |
| `WHTensorNorm/BernsteinCertificates.lean` | §4, §5, §6, §7 | Bernstein nonnegativity (`bernsteinBasis_nonneg`), PSD conic trace nonnegativity (`matTraceProd_psd_conic_nonneg`), Bernstein PSD combinations & congruence (`isPSD_bernstein_combo`, `isPSD_congruence`), unified certificate upper-bound soundness (`certificate_upper_bound`, Eqs. 3–7), exact paired-bound RHS matching (`cert_rhs_matches_hsepPaired`, `cert_rhs_n7_limit_at_y0`), and block/node counts (`112, 210, 216, 210`) |
| `WHTensorNorm/SevenCopyTail.lean` | §8 (Theorem 6) | Strict positivity of `convL` eigenvalues (`convL_eigenvalues_strictly_pos`: `≥ 4, 2, 4` on `[0, 1]`), elementary `ℓ_∞` Neumann-series bound (`neumann_inf_norm_bound`), Cauchy–Schwarz quadratic-form perturbation lower bound (`quadForm_perturbation_lower_bound`), strict PD preservation (`perturbed_gram_preserves_margin`), `d ≥ 51,200 ⟹ y ∈ (0, 2/51,199]` (`seven_copy_tail_y_interval`), and complete Theorem 6 assembly (`theorem6_seven_copy_tail_assembly`) |
| `WHTensorNorm/NetworkAndConcurrence.lean` | §9, §10 | Bipartite network purity/margin/product bounds (`purity_lower_bound`, `subsystem_antisym_margin_bound`, `bipartite_network_product_bound`), verified univariate integer-polynomial engine (`PolyInt`), and exact Bloch-sector concurrence inequalities for `n = 4, 6, 8` (`concurrence_n4_bloch_inequality`, `concurrence_n6_bloch_inequality`, `concurrence_n8_bloch_inequality`) |

## Scope Boundary

- **Mechanically verified in Lean 4**: All group/representation identities, Burnside orbit counts (`14, 10, 54, 26, 154, 57` and `105` seven-copy matchings), two-copy Cauchy–Schwarz bound and attainment, `y = 2/(d-1)` rational algebra, exact channel norm formulas for `n = 3, 4, 5, 6, 7, 8` and `d = 4, 5`, Bernstein/PSD certificate soundness (Eqs. 3–7), the complete `ℓ_∞` Neumann-series and Gram perturbation framework for Theorem 6 (`d ≥ 51,200`), the bipartite network nonlocality bounds (§9), and the exact `n = 4, 6, 8` Bloch-sector concurrence inequalities (§10).
- **Outside the Lean 4 kernel**: The large rational JSON Gram-matrix replays (`certificate*.json*`, verified by the standalone exact-arithmetic Python scripts `verify*.py` in the parent directory) and the ambient operator-theoretic bridges (Schur–Weyl duality, Takagi factorization, and the quantum Finner inequality in `paper.tex`) are kept as explicit hypotheses/interfaces rather than re-proved inside this zero-dependency Lean package.
