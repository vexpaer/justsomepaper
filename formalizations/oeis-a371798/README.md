# OEIS A371798 — Lean 4 formalization

**Author:** Ximing Wang (Vexpaer), with substantial generative-AI assistance. Original artifact dated 27 November 2026.

## Scope and attribution

Spezia's algebraic generating function. The archived priority review identifies Barry (2016) and the 2021 formula in [OEIS A100100](https://oeis.org/A100100) as covering the underlying q-parametric identity. Credit Manyama and Spezia for [OEIS A371798](https://oeis.org/A371798) and Elizalde et al. for the interval-closed-set generating function ([arXiv:2412.16368](https://arxiv.org/abs/2412.16368)).

No mathematical priority is claimed. The archive review provisionally identified no earlier equivalent Lean formalization; this is a candidate novel formalization, not a certification of global priority. The original source is preserved byte-for-byte (Git blob SHA `0b190c0381b8e9e58e508f3a178a9157c7c9603f`). The original artifact reports a successful Lean build with standard axioms; the historical migrated CI run has since been checked (see the independent audit below).

## Reproduce

From the repository root, with elan installed:

```sh
bash .github/scripts/verify-formalization-oeis.sh 371798 FormalConjectures/OEIS/371798.lean OEIS371798 catSeries_eq sqrtSeries_sq sqrtSeries_mul_binomSeries_zero binomSeries_eq aSeries_linear_eq a371798_linear_eq conjecture_spezia_a371798 a371798_rationalized_eq a371798_initial
```

The script pins Formal Conjectures at `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean v4.33.1) and audits the named declarations. See the [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml). The pinned replay is the verification procedure; the historical migrated CI run has now been checked below.

[Lean source](FormalConjectures/OEIS/371798.lean). Apache-2.0 as stated in the original source header.

## Archived manuscript

- [Original PDF](paper/oeis_a371798_paper.pdf)
- [Original LaTeX source](paper/oeis_a371798_paper.tex)

These files are preserved byte-for-byte from the original Drive archive as historical research and proof-exposition artifacts. The manuscript predates the priority review; the attribution, priority assessment and verification scope in this README govern how this contribution should be described. No new mathematical priority or official problem resolution is claimed by preserving the manuscript.

## Independent audit (December 24, 2026)

Direct binomial expansion and the linear generating-function identity agreed in 2,107 coefficient cases (q=-3–3, n=0–300). At q=-1, the first 301 terms match both the published b-file and the alternative binomial sum. These are finite exact arithmetic checks, not proofs of the unbounded statements. Run the [independent checker](../verify_oeis_formalizations.py) from a temporary directory; it downloads only public OEIS data if not already present.

The [historical CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46266436645) succeeded, including the named proof build and axiom-audit step. The Lean source at commit `69559dc6f8ce7403a10c9de70bfd40176e552388` has the identical Git blob `0b190c0381b8e9e58e508f3a178a9157c7c9603f` as this snapshot. This checks historical CI provenance, not a new local Lean build.

The equivalent Left to Solve proof [PR #48981](https://github.com/lefttosolve2/open-math-agents/pull/48981) is merged and its proof file is present on the platform's main branch. No duplicate submission or mathematical priority claim is warranted.
