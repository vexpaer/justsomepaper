# Complete Graphs Maximize Modularity Edit Distance: Resolution of McDiarmid and Skerman's Question 4

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Target Problem:** Question 4 of Colin McDiarmid and Fiona Skerman, *On graphs with modularity zero or near-zero*, *The Electronic Journal of Combinatorics* 33(3) (2026), #P3.51 (DOI: `10.37236/12644`, arXiv:2311.06875).

## Contents
- `modularity_edit_distance.pdf` — Compiled paper (3-pass `lualatex`, 0 errors, 0 warnings).
- `modularity_edit_distance.tex` — LaTeX source.
- `ModularityEditDistance.lean` — Complete Lean 4 formalization (12 main theorems, 0 `sorry`, 0 warnings, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `lean-toolchain` — Exact Lean 4 toolchain (`leanprover/lean4:v4.33.1`).

## Main Results
1. **Affirmative Resolution of Question 4 (`mcDiarmid_skerman_question_4`)**: Every finite simple graph $G$ on $n \ge 4$ vertices satisfies $\delta(G) \le \lfloor n/2 \rfloor + 1 = \delta(K_n)$.
2. **Stronger Pure-Deletion Bound (`pure_deletion_bound_at_most_one_leaf`)**: Every simple graph $G$ on $n \ge 5$ vertices with no isolated vertices and at most one degree-$1$ vertex (in particular, every graph with minimum degree $\ge 2$) satisfies $\delta^-(G) \le \lfloor n/2 \rfloor + 1$.
3. **Exact Balanced-Cut Double-Counting Identity (`balanced_cut_double_count`)** and **Cut-Deletion Update (`delete_cut_edges_score`)**.
4. **Base Case $n = 4$ (`modularity_edit_bound_four`)** and **$\ge 2$ Leaves Bound (`two_leaves_edit_bound`)**.
