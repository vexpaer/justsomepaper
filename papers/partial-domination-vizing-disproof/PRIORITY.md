# First-publication review — Partial Domination Vizing Conjecture

## Decision

| Component | Assessment |
| --- | --- |
| Mathematical disproof | 🟡 Provisional first |
| Lean formalization | 🟡 Provisional first |
| Repository destination | papers/partial-domination-vizing-disproof/ |

The manuscript gives a connected-tree counterexample for every rational \(p\in(0,1)\), and a family with an unbounded violation ratio. The supplied Lean project formalizes the universal rational disproof and the principal \(p=1/2\) inequalities.

## Original problem and prior work

1. **Case–Fenstermacher–Ganguly–Laskar (2019):** “Properties of Partial Dominating Sets of Graphs,” *Congressus Numerantium* 234 (2019), 183–194, [arXiv:1906.00135](https://arxiv.org/abs/1906.00135). Section 2 proposes \(\gamma_p(G\square H)\ge\gamma_p(G)\gamma_p(H)\), with particular interest in \(p=1/2\). This is the conjecture addressed here.
2. **Case–Hedetniemi–Laskar–Lipman (2017):** “Partial domination in graphs,” *Congressus Numerantium* 228 (2017), 85–95. This is foundational work on partial domination, not a Cartesian-product counterexample.
3. **Partial domination in supercubic graphs (2023):** [Discrete Mathematics](https://www.sciencedirect.com/science/article/pii/S0012365X23003552). This studies \(\alpha\)-partial domination in connected cubic graphs and bounds in terms of order/minimum degree; the paper does not address the Case–Fenstermacher–Ganguly–Laskar Cartesian-product inequality.

The literature searches performed for this intake found no earlier equivalent disproof on connected trees, no all-rational-\(p\) counterexample family, and no paper making the violation ratio unbounded for this conjecture.

## Lean priority and scope

- Public GitHub code searches for universal_tree_disproof, partialDomNum broomGraph, and PartialDomVizing Lean4 returned no matching results. The current vexpaer/justsomepaper tree also had no corresponding project path before this intake.
- The supplied Lean 4.36.0 archive contains six source files, no Mathlib dependency, and no actual sorry or admit proof holes. Its accompanying README reports a successful 14/14 lake clean && lake build.
- The formalized statements cover the universal rational disproof, the infinite \(p=1/2\) family, and the strict inequalities that refute the conjecture in the finite examples.
- Exact finite minima \(\gamma_{1/2}(B(88,218))=23\) and \(\gamma_{1/2}(K_{1,7}\cup\overline{K_{19}})=7\) are checked by explicit witnesses in verify.py; the supplied Lean theorems state the lower bounds and refutation inequalities, not these sharpened equalities as separate theorem declarations.

The mathematical and Lean priority assessments remain provisional. Search absence is evidence for a scoped first-publication assessment, not a proof of worldwide priority.
