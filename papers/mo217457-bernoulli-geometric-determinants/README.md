# Exact Bernoulli Laws for Three-Seasonal Determinant Recurrences

**Priority:** 🟡 provisional first for the exact Bernoulli theorem only. This is not a first refutation or a complete solution of the unrestricted MathOverflow question.

[![Lean CI](https://img.shields.io/github/actions/workflow/status/vexpaer/justsomepaper/mo217457-bernoulli-geometric-determinants-lean.yml?branch=main&label=Lean)](https://github.com/vexpaer/justsomepaper/actions/workflows/mo217457-bernoulli-geometric-determinants-lean.yml) · [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/mo217457-bernoulli-geometric-determinants-v1.0.0)

## Scope and priority

The original [MathOverflow 217457 question](https://mathoverflow.net/questions/217457/is-this-2x2-determinant-sequence-positive-and-increasing) asks whether D(n+1)>D(n)>0 for arbitrary non-negative integer-valued random variables with s0>0. It does not assume independence. The author separately reported numerical evidence for the companion sequence D-tilde.

The unrestricted strict-increase claim was already refuted by [Left to Solve PR #28432](https://github.com/lefttosolve2/open-math-agents/pull/28432), posted November 28, 2026. That prior Lean-checked work also proves D(n)>0 and D(n)<=D(n+1) for independent claims. The first independent degenerate example here is reproduced with attribution.

The provisional new contribution is the exact geometric law for the **three-seasonal independent Bernoulli specialization**, including the companion determinant. A related Bernoulli determinant result exists for a different homogeneous risk model with income rate 2 ([Grigutis–Jankauskas, arXiv:2102.06987](https://arxiv.org/abs/2102.06987)); it does not use the same recurrence.

See [PRIORITY.md](PRIORITY.md) for the separate proof-priority and Lean-priority audit.

## Main theorem

For independent Bernoulli variables X_i in {0,1}, write p=a0, q=b0, r=c0, and R=(s0+s1+s2)/s0. For every n>=1, the exact formulas are:

- D_n = R^(n-1)/(q r)
- -Dtilde_n = ((s0+s1)/(s0 q r)) R^(n-1)
When qr<1, R>1, D_n is strictly increasing and positive, and D-tilde_n is strictly decreasing and negative for every n>=0.

## Included results

- An explicit dependent fair-coin coupling with D_n periodic of period 3.
- Two independent degenerate examples; the first is already in PR #28432.
- Exact generating functions under independence.
- Exact low-order identities for D0, D1, D2-D1, D-tilde0, and D-tilde0-D-tilde1.
- The all-index Bernoulli geometric law and strict monotonicity theorem.

## Verification scope

The supplied Lean 4.36.0 archive contains six Lean files, 2,292 lines and 155 declarations. The supplied build report records 14/14 successful lake build jobs, zero sorry, zero warnings, and zero native_decide. Repository CI replays the build and checks the axiom audit.

**Formalized:** the coupled counterexample, the independent degenerate examples, and the full Bernoulli geometric-law/strict-monotonicity theorem. The low-order Lean module proves only D0, D1, and D-tilde0.

**Not formalized:** the generating-function proposition, the identity for D2-D1, and the identity for D-tilde0-D-tilde1. The full manuscript is therefore not described as fully Lean-verified.

The exact-rational Python verifier uses only the standard library. All five suites pass: 10 generating-function trials, the dependent counterexample, the degenerate examples, 100 random low-order checks, and six Bernoulli parameter triples through n=25.

## Files

- [Manuscript source](paper.tex) — corrected scope and prior-work discussion.
- [Lean source archive](MO217457_Lean_Source.zip) — pure Lean 4.36.0, Init-only.
- [Exact-rational Python verifier](verify_mo217457.py).
- [Priority audit](PRIORITY.md).
- [Citation metadata](CITATION.cff).
- The compiled five-page PDF is attached to the GitHub release.

## Reproduce

Extract MO217457_Lean_Source.zip, run lake build in the extracted project, run lake env lean MO217457.lean for the axiom audit, then run python3 verify_mo217457.py.

The PDF is built by the repository workflow with pdfLaTeX. The release is created only after Lean, axiom-audit, Python, and PDF checks pass.
