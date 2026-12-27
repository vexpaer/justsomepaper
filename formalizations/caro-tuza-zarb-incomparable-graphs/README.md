# Caro–Tuza–Zarb: H-exact graphs — independent Lean formalization

Author: Ximing Wang, with AI assistance. Reviewed 2026-12-08.

**Mathematical priority: no. Lean priority: provisional.** Caro, Tuza and Christina Zarb, *Incomparable graphs and graph Ramsey numbers*, Utilitas Mathematica 129 (2026), 189–209, [DOI](https://doi.org/10.61091/um129-10); [arXiv v2](https://arxiv.org/html/2605.22077v2), May 27, 2026. Theorem 5.1(b,c) already proves the connected-graph/tree lower bound using the same disjoint-clique construction. Fact 2.1(g) gives f(P3)=f(K2 ∪ K1)=4 and f(P4)=5; these immediately refute the proposed upper bound in Section 7(a) and the Ramsey comparison in 7(b). R(K2 ∪ K1,K3)=3 is elementary. The manuscript itself credits Fact 2.1(g). No new mathematical priority or general determination for arbitrary trees is claimed.

Literature and GitHub searches on 2026-12-08 identified no earlier equivalent Lean proof. [Related independent research](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/assets/BigWIN2/gates/BW2-B86-P07/audit/math.md) treats a different five-vertex tree using SAT/RUP. [Cross-theory database entry](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/items/201112_author_proof.tex) is a LaTeX transcription, not an equivalent Lean proof.

## Scope and verification

Gemini reports pure Lean 4.36.0, 14/14 build tasks, six Lean files, 942 lines, 27 lemmas/theorems, zero sorry and warnings, standard core axioms only. The master theorem `IncomparableGraphs.caro_tuza_zarb_problems_7a_and_7b` was inspected: it establishes the general lower-bound witness, P3/P4 counterexamples, k=3 Ramsey counterexample, and sharpness witness and Ramsey avoidance. Exact f(P3)=4 and exact R(P3,K3)=5 in the manuscript are prior results and are not separately established as equalities by the master theorem. General tree exact values remain open. CI independently replays the supplied source and audits the master theorem.

```sh
unzip incomparable_graphs_lean.zip
cd incomparable_graphs
lake build
```

The original manuscript and Python verifier are retained as supplied. Release is gated on CI.
