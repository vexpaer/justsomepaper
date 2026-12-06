# Klostermeyer–Mynhardt eternal vertex cover Cartesian-product conjecture

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Priority: provisional first mathematical disproof and provisional first Lean formalization (2026-12-03).** Public literature and GitHub searches found no earlier equivalent counterexample or Lean implementation. This is not a peer-reviewed priority determination.

For friendship graphs F_k and F_l, k,l ≥ 2, each factor has evc = τ, while their Cartesian product has τ = 2kl+2k+2l and evc = τ+1. F_2 × F_2 (25 vertices, τ=16, evc=17) is the smallest instance of this family, not a certified globally minimum counterexample.

Original sources: [2009, p. 248, Question 5 and Conjecture 6](https://ajc.maths.uq.edu.au/pdf/45/ajc_v45_p235.pdf); [2015 survey, Conjecture 10.16](https://arxiv.org/abs/1407.5228). Related prior work: [Babu et al.](https://arxiv.org/abs/1812.05125), [Spartan bipartite graphs](https://arxiv.org/abs/2308.04548), [Spartan characterization](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.45).

## Source artifact

The original [complete ZIP](EternalVertexCoverCartesian_Lean4_v4.36.0.zip) contains manuscript PDF/TeX, Python verifier, README, Lake project, and all four Lean modules. Unzip and run `lake clean && lake build` in EternalVertexCoverCartesian. Gemini reports a successful Lean 4.36.0 build with no sorry or native_decide; independent CI replay is configured. The Lean definition ValidGuardMove explicitly requires traversal of the attacked edge; its connected-cover proof uses that edge and swaps guards when both endpoints are occupied.

## Manuscript errata

Question 5 only assumes one factor has evc=τ. Both factor equalities suffice to refute it as well as Conjecture 6. The manuscript prose should specify actual edge traversal, swap both occupied endpoints, and route the connected-cover shift to the occupied endpoint of the attacked edge before crossing it. The Lean source already uses the stronger correct rule. The bilinear argument only needs integer A,B; the stated real inequality follows by checking the four rectangle corners. The original manuscript is preserved as supplied.
