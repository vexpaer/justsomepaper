# Standalone Lean 4.33.1 Formalization — Antisymmetric LOCC Fidelity Gap

[![Lean](https://img.shields.io/github/actions/workflow/status/vexpaer/justsomepaper/antisymmetric-locc-fidelity-gap-lean.yml?branch=main&label=Lean)](https://github.com/vexpaer/justsomepaper/actions/workflows/antisymmetric-locc-fidelity-gap-lean.yml)

Complete standalone **pure Lean 4.33.1** (zero Mathlib, zero external dependencies) end-to-end formalization of *A Single-Copy Fidelity Gap Between Separable Operations and the Closure of LOCC* (`papers/antisymmetric-locc-fidelity-gap/paper.tex`), covering **Theorems 1–4**, **Corollaries 1–2**, **Lemma 5**, and concrete operational/algebraic end-to-end bridges.

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (zero Mathlib, zero external Lake dependencies)
- **Scope**: **12 `.lean` files** (**10 library modules** + `AntisymLoccFidelityGap.lean` + `Audit.lean`), **6,481 lines**, **224 theorems/lemmas**
- **Axiom audit**: **77** headline theorems verified via `lake env lean Audit.lean`; all depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms
- **Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 extern`, `0` custom axioms, `0` build warnings
- **CI & logs**: Automated GitHub Actions workflow [`.github/workflows/antisymmetric-locc-fidelity-gap-lean.yml`](../../../.github/workflows/antisymmetric-locc-fidelity-gap-lean.yml); full build and axiom-audit transcript archived in [`lake_build.log`](lake_build.log)

## Module Structure

| Module | Lines | Theorems / Lemmas | Contents |
| --- | ---: | ---: | --- |
| [`AntisymLoccFidelityGap/RatBasic.lean`](AntisymLoccFidelityGap/RatBasic.lean) | 1,158 | 140 | Self-contained `OrderedField K` typeclass, rational arithmetic, positivity/division/inequality lemmas |
| [`AntisymLoccFidelityGap/LoccFidelityGap.lean`](AntisymLoccFidelityGap/LoccFidelityGap.lean) | 556 | 13 | Theorem 1 (`t:gap`), Chitambar–Duan benchmark, log-det barrier second derivative, spectral/trace Markov bounds, witness contraction |
| [`AntisymLoccFidelityGap/SingleCopySepLocc.lean`](AntisymLoccFidelityGap/SingleCopySepLocc.lean) | 353 | 9 | Theorem 2 (`t:sep`), exact SEP law `min(1, 1/((d-1)c))`, one-way LOCC `1/(d-1)`, two-way strict advantage |
| [`AntisymLoccFidelityGap/MultiCopyPpt.lean`](AntisymLoccFidelityGap/MultiCopyPpt.lean) | 1,036 | 14 | Theorem 3 (`t:ppt`) & Corollary 2 (`c:two`), multi-copy `T(ds)` / `A(ds)` / `H` sector dominance, PPT negativity ceiling, two-copy converse & tail |
| [`AntisymLoccFidelityGap/OptimalExpectedEntropy.lean`](AntisymLoccFidelityGap/OptimalExpectedEntropy.lean) | 537 | 8 | Theorem 4 (`t:avg`) & Lemma 5 (`l:entropy`), affine upper envelope, two-level Hessian positivity, adjacent-rank CPP achievability |
| [`AntisymLoccFidelityGap/EndToEndLoccTree.lean`](AntisymLoccFidelityGap/EndToEndLoccTree.lean) | 569 | 14 | Finite binary LOCC tree induction (weight conservation, barrier supermartingale, trace martingale, Markov bounds, Theorem 1 end-to-end), concrete `3×3` wedge matrix & Corollary 1 Chitambar–Duan closure, finite weighted Cauchy–Schwarz & Jensen continuation infidelity |
| [`AntisymLoccFidelityGap/EndToEndSepLocc.lean`](AntisymLoccFidelityGap/EndToEndSepLocc.lean) | 438 | 7 | Rank-2 kernel coincidence, concrete `d`-dimensional SEP instrument diagonal/off-diagonal identities, concrete two-way LOCC POVM completeness, Wootters expected entropy bound |
| [`AntisymLoccFidelityGap/EndToEndPptTransform.lean`](AntisymLoccFidelityGap/EndToEndPptTransform.lean) | 651 | 10 | Exact `2^n`-sector tensor Werner forward/inverse partial-transpose transforms (`ptEval`/`invPtEval`), two-sided inversion, exact PT spectra of `I`, `G`, `H`, first-principles derivations of Theorem 3 Eqs. (5) and (6) |
| [`AntisymLoccFidelityGap/EndToEndTwoCopy.lean`](AntisymLoccFidelityGap/EndToEndTwoCopy.lean) | 689 | 4 | Exact equivalence `KThreshold K [d, d] = twoCopyCrossing K d` and complete 4-sector `ptEval [d, d]` verification of Corollary 2 tail (eliminating the `∨ True` placeholder in `two_copy_tail_achievable`) |
| [`AntisymLoccFidelityGap/EndToEndBridges.lean`](AntisymLoccFidelityGap/EndToEndBridges.lean) | 391 | 5 | Theorem 4 exact `2^n`-sector PT validity & Bell-factor lift, Lemma 5 global piecewise-linear concavity across all integer knots & strict monotonicity of `s(t)`, and `antisym_locc_fidelity_gap_end_to_end_master` |
| [`AntisymLoccFidelityGap.lean`](AntisymLoccFidelityGap.lean) & [`Audit.lean`](Audit.lean) | 103 | — | Top-level library entrypoint and 77-theorem `#print axioms` audit script |

## Local Build & Audit

```bash
cd papers/antisymmetric-locc-fidelity-gap/lean
lean --version
lake clean
lake build
lake env lean Audit.lean
```
