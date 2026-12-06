# Erdős Problem 1110 — Congruence obstructions and antichain entropy

**Author:** Ximing Wang.

Imported 2026-11-30. The manuscript claims density and pairwise-coprime nonrepresentability results for the parameter regimes described in the paper, leaving (5,2), (9,2), and (5,3) unresolved. This is partial progress, not a complete resolution of the original problem. Mathematical priority has not been independently established.

- [TeX manuscript](Erdos1110_Paper.tex) · [Lean source](Erdos1110.lean) · [Submission documentation](SUBMISSION_README.md)

The Lean source formalizes selected congruence, Euclid-sequence and entropy/combinatorial results. Proof scripts were repaired after import, using pinned Lean/Mathlib v4.33.1; the original audited theorem statements were preserved.

Independent GitHub Actions replay on 2026-11-30 at commit [`849ff0aaac`](https://github.com/vexpaer/justsomepaper/commit/849ff0aaacd7e6743a8c4c52bb9b5942add11b32) **passed**: Lean 4.33.1, successful `lake build`, no `sorry` warnings, and [selected-declaration axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550405) passed. Audited declarations: `Erdos1110.erdos_1110_4_3`, `Erdos1110.erdos_1110_7_2`, `Erdos1110.classification_of_pairs`. Their dependencies are limited to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (or a subset). The analytic conclusions not represented by these formal declarations are not certified by this audit.

```sh
lake update
lake exe cache get
lake build
```
