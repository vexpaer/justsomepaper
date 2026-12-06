# Power Domination in Middle Graphs Equals Edge Domination

[Current manuscript source](manuscript.tex) · [PDF](paper.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Complete resolution of Shahbaznejad–Kazemi–Pelayo Conjecture 51, [arXiv:2106.13496v1, §6](https://arxiv.org/html/2106.13496#S6), originally posed June 25, 2021.

For every finite simple graph G, the power domination number of its middle graph equals its edge domination number plus its number of isolated vertices. Thus the conjecture holds exactly for graphs without isolated vertices, including all connected graphs of order at least two. The proof characterizes all power dominating sets using a fort barrier and proves that one parallel propagation round suffices.

## Artifacts

- [paper.pdf](paper.pdf) — original manuscript, dated December 2, 2026.
- [MiddlePowerDom_Lean4_v4.36.0.zip](MiddlePowerDom_Lean4_v4.36.0.zip) — original complete archive, containing the matching PDF, TeX, original README, independent Python verifier, and pure Lean project.

Extract the ZIP, then run `cd lean_project && lake build` using Lean 4.36.0. The unified theorem is `MiddlePowerDom.shahbaznejad_kazemi_pelayo_conjecture51_resolution`. The supplied manuscript and README report 12/12 build jobs, no sorry, no native_decide, and only standard kernel axioms. This claim is accepted under the repository intake policy; independent CI is configured separately.

## Priority

**Mathematical proof: provisional first. Lean formalization: provisional first.** The complete proof was inspected and the universal Lean theorem statement checked. No earlier complete result or Lean implementation was located in the public literature and code searches. Prior special cases include Thenmozhi–Prabha (2017), [paper](https://acadpubl.eu/jsi/2017-114-5/articles/2.pdf), and the original 2021 paper, which establishes an upper bound and several graph-family cases. No claim of verified global priority is made.

Original archive and standalone PDF have matching embedded PDF SHA-256: `10242af93db79479b74dfcf7715c174ce71b97a3fde216472e16def1218c0c36`.

AI-assisted research. Release is published by CI after build and axiom audit.
