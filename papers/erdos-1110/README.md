# Erdős Problem 1110 — Congruence obstructions and antichain entropy

Imported 2026-11-30. The manuscript claims density and pairwise-coprime nonrepresentability results for the parameter regimes described in the paper, leaving (5,2), (9,2), and (5,3) unresolved. This is partial progress, not a complete resolution of the original problem. Mathematical priority has not been independently established.

- [TeX manuscript](Erdos1110_Paper.tex) · [Lean source](Erdos1110.lean) · [Submission documentation](SUBMISSION_README.md)

The imported Lean source formalizes selected congruence, Euclid-sequence and entropy/combinatorial results. No original successful local build was supplied. The import pins Lean/Mathlib v4.33.1 as a reproducibility choice (the source did not specify an exact version); see [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml). A successful build verifies only the formal declarations, not every analytic conclusion in the paper.

```sh
lake update
lake exe cache get
lake build
```
