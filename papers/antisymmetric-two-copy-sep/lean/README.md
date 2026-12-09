# Lean 4 Formalization: Exact Two-Copy Separable Distillation of Antisymmetric States

Standalone pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies) of the core mathematical backbone of *"Exact Two-Copy Separable Distillation of Antisymmetric States"* (Ximing Wang, December 2026).

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (pure Lean 4 core, no Mathlib or third-party dependencies).
- **Scale**: 5 core modules + umbrella module `AntisymTwoCopySep.lean` + axiom audit `Audit.lean` (**203 proved theorems/lemmas**, **44 definitions/structures/instances**, **~4,400 lines**).
- **Hygiene**: `0` errors, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
- **Build & Axiom Audit**: Locally verified via `lake clean && lake build` (8/8 jobs) and `lake env lean Audit.lean` (all **52 headline theorems** depend exclusively on Lean 4's standard axioms `[propext, Classical.choice, Quot.sound]`). Full output is recorded in `lake_build.log`.

## Module Map (1-to-1 Alignment with `paper.tex`)

| File | Paper Sections / Equations | Headline Formalized Results |
|---|---|---|
| `AntisymTwoCopySep/RatBasic.lean` | Foundational arithmetic | Pure Lean 4 `OrderedField K`, exact `Q`, `ofNat`/`ofInt`, finite sums `fsum`, Cauchy–Schwarz (`fsum_cauchy_schwarz`). |
| `AntisymTwoCopySep/PolarizedMinors.lean` | Sec. 2 (eqs. (2)–(4)), Lemma 1 (`l:resource`), Sec. 5 Lemma 2 (`l:codes`) | Polarized $2\times 2$ minors, rank $\ge 3$ injectivity & one-line exclusion, traceless $2\times 2$ no-isotropic-plane, traceless $3\times 3$ quadratic determinant & exterior-block / mixed-adjugate identities, rank-2 overlap $\le 1$, unrestricted overlap $\le 2$, `lemma_resource_bound`. |
| `AntisymTwoCopySep/ConverseBounds.lean` | Sec. 1, 3, 5, 6, 7, 8 (eqs. (1), (5)–(7), (13), (14), Proposition) | Exact parameters ($D, K_0, N_0, v, B, Q, f$), branch charge & global budget, exact rank-2 converse (unequal & equal dimensions), maximally entangled rank 3–4 converse $p \le r / (K_0(2r-4))$, supporting-line expected-entropy converse (`yield_bound_3_3`, `yield_bound_3_4`, `yield_bound_3_5`, `yield_bound_general_B`), strict superadditivity for all $d,e \ge 3$, $d=2, e \ge 3$ yield converse, and one-way LOCC monogamy Proposition $p \le 1/(d-1)$. |
| `AntisymTwoCopySep/ExplicitProtocols.lean` | Sec. 4, 5, 6 (eqs. (11), (12), (15); Theorems 1–3 achievability) | Covariant failure-map sector expectations (equal & unequal dimensions), heterogeneous probability formula, all 3 branches of unequal-dimension rank-2 achievability, Bell-pair $(3,4)$ and $(3,5)$ attainment, rank-3 achievability, and qutrit optimal two-rank instrument $(3 + L_3)/4$. |
| `AntisymTwoCopySep/AllPureTargets.lean` | Sec. 7, Theorem 4 (`t:allpure`, eqs. (16)–(18)) | Reciprocal-pair rearrangement & AM–GM bound (eq. (17)), reduction to $x \le p$, full Fourier–Motzkin equivalence between system (18) and the six bounds of eq. (16), explicit instrument feasibility for $q = \min(1 - K_0 x, (1-p)/f)$, and uniform rank-3/4 recovery ($3/(2(d-1)^2)$ and $1/(d-1)^2$). |
| `AntisymTwoCopySep.lean` | Umbrella re-export | Re-exports all five modules. |
| `Audit.lean` | Axiom audit | `#print axioms` on all 52 headline theorems. |

## Scope Boundary

- **Lean-verified**: All algebraic/order-theoretic core proofs over an arbitrary `OrderedField K` (including exact `Q` and $\mathbb{R}$), covering Lemma 1, Lemma 2, Theorems 1–4, Proposition (one-way LOCC monogamy), supporting-line expected-entropy yield bounds, strict superadditivity, covariant failure-map expectations, explicit protocol feasibility/attainment across all dimension regimes, and the full Theorem 4 Fourier–Motzkin + instrument-coordinate closure.
- **Analytic / External Python interface**: Finite-dimensional Hilbert-space operator / Schmidt-decomposition / Kraus-map lifting from physical separable instruments to the algebraic polarized-minor and branch-charge inequalities remains in the analytic proof of `paper.tex`, alongside the independent rational-arithmetic replay in `../verify.py`.

## Reproducing Locally

```bash
lake clean && lake build
lake env lean Audit.lean
```
