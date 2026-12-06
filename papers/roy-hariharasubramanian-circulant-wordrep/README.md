# Roy–Hariharasubramanian Problem 3: Non-word-representable 6- and 7-regular circulants

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Original problem: [arXiv:2512.05480, §4, Problem 3](https://arxiv.org/abs/2512.05480). Both classes contain counterexamples, with exact minimum orders 12 and 10 respectively. All 6-regular circulants are induced-W5-free; the 7-regular examples exist at every even order >=10. The scaled 6-regular family is generally disconnected for d>1.

## Artifacts

The original [research bundle](CirculantWordRep_Lean4_v4.36.0.zip) contains the English paper PDF/TeX, Python verifier, and complete Lean project (six source files, Lean 4.36.0, no Mathlib). Extract it before running:

```sh
unzip CirculantWordRep_Lean4_v4.36.0.zip
python3 verify_circulant_wordrep.py
cd lean_project && lake build
```

The source includes theorem `CirculantWordRep.roy_hariharasubramanian_problem3_resolution`. Gemini reports 14/14 build jobs, zero sorry and zero native_decide. The original Python script was independently run and all five checks passed. GitHub CI is separate from that report.

## Priority

Mathematical proof and Lean formalization: provisional first public solution/first formalization as of 2026-12-02; searches did not identify an earlier exact resolution. The semi-transitive orientation characterization is established prior work, [Halldórsson–Kitaev–Pyatkin (2016)](https://doi.org/10.1016/j.dam.2015.07.033). Related prior circulant work: [Srinivasan–Hariharasubramanian](https://doi.org/10.1016/j.dam.2025.08.025). AI-assisted research; provisional priority is not independent peer review.
