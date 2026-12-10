# Lean 4 Formalization: Exact Two-Copy Separable Distillation of Antisymmetric States

Standalone pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies) of *"Exact Two-Copy Separable Distillation of Antisymmetric States"* (Ximing Wang, December 2026), upgraded to `v1.3.0` with concrete finite-dimensional matrix, Kraus-instrument, `4 × 4` involution, protocol-coordinate, leaf-grouping, and one-way LOCC indicator bridges plus automated GitHub Actions Lean CI.

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (pure Lean 4 core, no Mathlib or third-party dependencies).
- **Scale**: 6 library modules + umbrella module `AntisymTwoCopySep.lean` + axiom audit `Audit.lean` (**8 `.lean` files**, **5,737 lines**, **249 proved theorems/lemmas**).
- **Hygiene**: `0` errors, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, `0 unsafe`, `0` custom axioms.
- **Build & Axiom Audit**: Verified via `lake clean && lake build` (9/9 jobs), `lake env lean Audit.lean` (all **77 audited headline theorems** depend exclusively on Lean 4's standard axioms `[propext, Classical.choice, Quot.sound]`), and `.github/workflows/antisymmetric-two-copy-sep-lean.yml`. Full output is recorded in `lake_build.log`.

## Module Map (1-to-1 Alignment with `paper.tex`)

| File | Paper Sections / Equations | Headline Formalized Results |
|---|---|---|
| `AntisymTwoCopySep/RatBasic.lean` | Foundational arithmetic | Pure Lean 4 `OrderedField K`, exact `Q`, `ofNat`/`ofInt`, finite sums `fsum`, Cauchy–Schwarz (`fsum_cauchy_schwarz`). |
| `AntisymTwoCopySep/PolarizedMinors.lean` | Sec. 2 (eqs. (2)–(4)), Lemma 1 (`l:resource`), Sec. 5 Lemma 2 (`l:codes`) | Polarized $2\times 2$ minors, rank $\ge 3$ injectivity & one-line exclusion, traceless $2\times 2$ no-isotropic-plane, traceless $3\times 3$ quadratic determinant & exterior-block / mixed-adjugate identities, rank-2 overlap $\le 1$, unrestricted overlap $\le 2$, `lemma_resource_bound`. |
| `AntisymTwoCopySep/ConverseBounds.lean` | Sec. 1, 3, 5, 6, 7, 8 (eqs. (1), (5)–(7), (13), (14), Proposition) | Exact parameters ($D, K_0, N_0, v, B, Q, f$), branch charge & global budget, exact rank-2 converse (unequal & equal dimensions), maximally entangled rank 3–4 converse $p \le r / (K_0(2r-4))$, supporting-line expected-entropy converse (`yield_bound_3_3`, `yield_bound_3_4`, `yield_bound_3_5`, `yield_bound_general_B`), strict superadditivity for all $d,e \ge 3$, $d=2, e \ge 3$ yield converse, and one-way LOCC monogamy Proposition $p \le 1/(d-1)$. |
| `AntisymTwoCopySep/ExplicitProtocols.lean` | Sec. 4, 5, 6 (eqs. (11), (12), (15); Theorems 1–3 achievability) | Covariant failure-map sector expectations (equal & unequal dimensions), heterogeneous probability formula, all 3 branches of unequal-dimension rank-2 achievability, Bell-pair $(3,4)$ and $(3,5)$ attainment, rank-3 achievability, and qutrit optimal two-rank instrument $(3 + L_3)/4$. |
| `AntisymTwoCopySep/AllPureTargets.lean` | Sec. 7, Theorem 4 (`t:allpure`, eqs. (16)–(18)) | Reciprocal-pair rearrangement & AM–GM bound (eq. (17)), reduction to $x \le p$, full Fourier–Motzkin equivalence between system (18) and the six bounds of eq. (16), explicit instrument feasibility for $q = \min(1 - K_0 x, (1-p)/f)$, and uniform rank-3/4 recovery ($3/(2(d-1)^2)$ and $1/(d-1)^2$). |
| `AntisymTwoCopySep/EndToEndBridges.lean` | Concrete end-to-end matrix, code, protocol & monogamy bridges (eqs. (4)–(7), (9)–(10), (12), (15), (17); Secs. 2–8) | Concrete `d × e` matrix Frobenius inner product / Gram traces (`leftGramTrace_eq_sq_sum`, `rightGramTrace_eq_sq_sum`), Frobenius Cauchy–Schwarz (`matInner_sq_le_frobSq`), exact Eq. (4) swap-overlap identity (`concrete_swap_overlap_identity`), unrestricted overlap ceiling `≤ 2`, diagonal-basis swap lower bound & branch-charge nonnegativity, finite Kraus-instrument Eqs. (5)–(7) charge-budget bridge (`concrete_kraus_instrument_charge_budget`), concrete `4 × 4` involution `J4` (`J4_sq`, `mat4Tr_J4_conj`), concrete `4 × 4` Schmidt-weighted Eq. (17) AM–GM trace bound (`concrete_J4_weighted_am_gm`), Theorem 4 `J`-fixed/`J`-paired convex realization, Eqs. (9)/(10)/(12) protocol virtual coordinates, Eq. (15) unequal-dimension four-sector Werner-twirl eigenvalues & positivity (`unequal_covariant_failure_sector_values`, `unequal_covariant_failure_sector_nonneg`), `d = 2, e ≥ 3` leaf-grouping yield bridge (`d2_e_concrete_leaf_yield_converse`), finite-probability-space one-way LOCC indicator monogamy (`concrete_one_way_locc_indicator_monogamy`), and three master integration theorems. |
| `AntisymTwoCopySep.lean` | Umbrella re-export | Re-exports all six library modules. |
| `Audit.lean` | Axiom audit | `#print axioms` on all 77 headline theorems. |

## Scope Boundary

- **Lean-verified**: All algebraic, finite-dimensional concrete matrix, `4 × 4` involution, Kraus-completeness, virtual-coordinate, Werner-twirl sector, order-theoretic, and finite-probability-space proofs over an arbitrary `OrderedField K` (including exact `Q` and $\mathbb{R}$), covering Lemma 1, Lemma 2, Theorems 1–4, the one-way LOCC monogamy Proposition, supporting-line expected-entropy yield bounds, strict superadditivity, and explicit protocol feasibility/attainment across all dimension regimes.
- **Analytic / External Python interface**: Complex Hilbert-space SVD/Schmidt-decomposition existence and transcendental binary-entropy (`log₂`) concavity bounds remain in the analytic proof of `paper.tex`, alongside the independent rational-arithmetic replay in `../verify.py`.

## Reproducing Locally

```bash
lake clean && lake build
lake env lean Audit.lean
```
