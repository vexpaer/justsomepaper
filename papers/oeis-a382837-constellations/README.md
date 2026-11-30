# OEIS A382837 — Finite constellations and odd terms

Imported 2026-11-30. The original even-gap conjecture has an earlier proof and Lean formalization in [open-math-agents PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036), merged 2026-11-28. Credit is due to Jaiswal for the conjecture and KoaOkano/Codex for the earlier formal solution. The finite-constellation, odd-gap and positive-density strengthenings are the focus of this import; their priority is not established.

- [TeX manuscript](Jaiswal_OEIS_A382837_Manuscript.tex) (reviewed version)
- [Original prose manuscript](Jaiswal_OEIS_A382837_Manuscript.md) (retained for provenance; earlier review identified inconsistencies, so prefer the TeX)
- [Lean source](A382837Constellations.lean) · [Python script](verify_a382837.py) · [Submission documentation](SUBMISSION_README.md)

The Lean source and Lake configuration are the original native-document text exports. The original review did not execute lake build; the source includes a tactic placeholder that must elaborate successfully. Independent [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml) checks the actual build and selected main declarations. No claim of complete Lean verification or global priority is made before the relevant checks.

```sh
lake update
lake exe cache get
lake build
```
