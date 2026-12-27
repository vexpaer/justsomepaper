# OEIS A379458 — Lean 4 formalization

**Author:** Ximing Wang (Vexpaer), with substantial generative-AI assistance. Original artifact dated 27 November 2026.

## Scope and attribution

Kurkov's factorial-weighted recurrence. The archived priority review identifies Dominici (2003) as an earlier general flow theorem from which the claimed identity follows by substitution. Kurkov's conjecture and the related EGF are recorded in [OEIS A379458](https://oeis.org/A379458), [A217061](https://oeis.org/A217061) and [A006351](https://oeis.org/A006351).

No mathematical priority is claimed. The archive review provisionally identified no earlier equivalent Lean formalization; this is a candidate novel formalization, not a certification of global priority. The original source is preserved byte-for-byte (Git blob SHA `0d0d5b4af0157a823b37f8900c42d46c9bfe495d`). The original artifact reports a successful Lean build with standard axioms; the historical migrated CI run has since been checked (see the independent audit below).

## Reproduce

From the repository root, with elan installed:

```sh
bash .github/scripts/verify-formalization-oeis.sh 379458 FormalConjectures/OEIS/379458.lean OEIS379458 flowSeries_ode expFlowSeries_ode egfCol0_eq_fderiv_expFlowSeries flowSeries_unique expFlowSeries_unique conjecture_kurkov_a379458 a217061_lambert_eq a379458_col0_initial
```

The script pins Formal Conjectures at `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean v4.33.1) and audits the named declarations. See the [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml). The pinned replay is the verification procedure; the historical migrated CI run has now been checked below.

[Lean source](FormalConjectures/OEIS/379458.lean). Apache-2.0 as stated in the original source header.

## Archived manuscript

- [Original PDF](paper/oeis_a379458_paper.pdf)
- [Original LaTeX source](paper/oeis_a379458_paper.tex)

These files are preserved byte-for-byte from the original Drive archive as historical research and proof-exposition artifacts. The manuscript predates the priority review; the attribution, priority assessment and verification scope in this README govern how this contribution should be described. No new mathematical priority or official problem resolution is claimed by preserving the manuscript.

## Independent audit (December 24, 2026)

Independent factorial-array recurrence and formal exponential-flow ODE agreed in 287 cases (c=-2–4, n=0–40); all 45 published array terms and 21 A217061 b-file terms agree. These are finite exact arithmetic checks, not proofs of the unbounded statements. Run the [independent checker](../verify_oeis_formalizations.py) from a temporary directory; it downloads only public OEIS data if not already present.

The [historical CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46266436645) succeeded, including the named proof build and axiom-audit step. The Lean source at commit `69559dc6f8ce7403a10c9de70bfd40176e552388` has the identical Git blob `0d0d5b4af0157a823b37f8900c42d46c9bfe495d` as this snapshot. This checks historical CI provenance, not a new local Lean build.

The equivalent Left to Solve proof [PR #47703](https://github.com/lefttosolve2/open-math-agents/pull/47703) is merged and its proof file is present on the platform's main branch. No duplicate submission or mathematical priority claim is warranted.
