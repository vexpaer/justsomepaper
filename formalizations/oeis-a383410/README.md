# OEIS A383410 — Lean 4 formalization

**Author:** Ximing Wang (Vexpaer), with substantial generative-AI assistance. Original artifact dated 27 November 2026.

## Scope and attribution

Kurkov's binomial array and Stirling-number closed form. The archived priority review found that the original zero-column identity and the parameterized zero-column formula are covered by earlier mathematics (including a 2012 publication). Credit Kurkov for [OEIS A383410](https://oeis.org/A383410) and [OEIS A005649](https://oeis.org/A005649) for the known exponential generating function and Stirling-number formula. Full bibliographic identification of the 2012 source remains to be checked.

No mathematical priority is claimed. The archive review provisionally identified no earlier equivalent Lean formalization; this is a candidate novel formalization, not a certification of global priority. The original source is preserved byte-for-byte (Git blob SHA `4989ff2010067b0db1c6c703376f1fad35130dd1`). The original artifact reports a successful Lean build with standard axioms; the historical migrated CI run has since been checked (see the independent audit below).

## Reproduce

From the repository root, with elan installed:

```sh
bash .github/scripts/verify-formalization-oeis.sh 383410 FormalConjectures/OEIS/383410.lean OEIS383410 A_gen_eq_closed_form A383410_closed_form coeff_uSeries_pow egfCol0_mul_two_sub_exp_pow conjecture_kurkov_a383410_egf conjecture_kurkov_a383410_col0 a383410_col0_initial
```

The script pins Formal Conjectures at `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean v4.33.1) and audits the named declarations. See the [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml). The pinned replay is the verification procedure; the historical migrated CI run has now been checked below.

[Lean source](FormalConjectures/OEIS/383410.lean). Apache-2.0 as stated in the original source header.

## Archived manuscript

- [Original PDF](paper/oeis_a383410_paper.pdf)
- [Original LaTeX source](paper/oeis_a383410_paper.tex)

These files are preserved byte-for-byte from the original Drive archive as historical research and proof-exposition artifacts. The manuscript predates the priority review; the attribution, priority assessment and verification scope in this README govern how this contribution should be described. No new mathematical priority or official problem resolution is claimed by preserving the manuscript.

## Independent audit (December 24, 2026)

Independent array recurrence and Stirling-number closed form agreed in 1,445 cases (r=0–4, n,k=0–16); all 55 published array terms and the first 17 A005649 terms also agree. These are finite exact arithmetic checks, not proofs of the unbounded statements. Run the [independent checker](../verify_oeis_formalizations.py) from a temporary directory; it downloads only public OEIS data if not already present.

The [historical CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46266436645) succeeded, including the named proof build and axiom-audit step. The Lean source at commit `69559dc6f8ce7403a10c9de70bfd40176e552388` has the identical Git blob `4989ff2010067b0db1c6c703376f1fad35130dd1` as this snapshot. This checks historical CI provenance, not a new local Lean build.

The equivalent Left to Solve proof [PR #52797](https://github.com/lefttosolve2/open-math-agents/pull/52797) is merged and its proof file is present on the platform's main branch. No duplicate submission or mathematical priority claim is warranted.
