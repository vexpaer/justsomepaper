# Disproof of the Samuel–Joseph G₃,₂-Free Upper Domatic Number Conjecture

**Author:** Ximing Wang.

Source: L. C. Samuel and M. Joseph, *Upper domatic number of regular graphs*, Discrete Mathematics Letters 8 (2022), 16–21, online 2021, [DOI](https://doi.org/10.47443/dml.2021.0054), Remark 2.2.

## Results and attribution

- Eight-vertex 5-regular counterexample: the graph is already depicted in Figure 8(a) of Samuel–Joseph. The identification of its relevance to the conjecture is provisionally new.
- Infinite family: the manuscript claims exact upper domatic number 7r and deficit r for connected (8r−1)-regular induced-K₂,₂,₂-free graphs, r≥1; mathematical priority provisional.
- The general clique-order bound is prior work; the manuscript supplies a self-contained proof.
- Minimality of order eight is a manuscript result, not a theorem in the supplied Lean file.

## Formalization

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/samuel-joseph-upper-domatic-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/samuel-joseph-upper-domatic-lean.yml)

The repaired source passed `lake build`, direct Lean replay, and all three named theorem axiom checks with Lean 4.36.0 ([successful run](https://github.com/vexpaer/justsomepaper/actions/runs/46617885101), commit `c19638ee35bee349bea0dcbe58ab46cd1c7a89d2`). No `sorry`, no custom axioms, and no Mathlib dependency. Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) occur. The infinite family proof uses quotient/remainder bag coordinates and finite certificates for domination and the weighted clique bound. The audited target statements are `upper_domatic_clique_bound`, `samuel_joseph_counterexample_order_8`, and `samuel_joseph_counterexample_infinite_family`. The latter two encode exact partition maxima, induced-subgraph freeness, and regularity. The current source also checks `Gstar_diameter_le_two` and `Gfam_diameter_le_two` for connectivity, and `Gfam_clique_size_4r` and `Gfam_clique_le_4r` for the exact clique number of the infinite family. Minimum-order optimality remains a manuscript result.

Run `lake build` in this directory. Lean is pinned in `lean-toolchain`. See the [original archive README](source/README.original.md) and [manuscript](paper/Samuel_Joseph_G32_Free_Upper_Domatic_Disproof.tex). The archived source was produced with AI assistance. No global priority is certified.
