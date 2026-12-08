# Optimal square-root bounds for maximal distance-2 independent sets

Research archive: Ximing Wang, with AI assistance.

**Priority (2026-12-08): provisional first mathematical proof and provisional first Lean formalization of the complete k=2 case of Problem 5.1.** The other fixed k≥3 cases remain outside this result.

The construction establishes sqrt(n/2) ≤ γ₂(n) ≤ 103 sqrt(n) for n≥2, with upper constant 6 for n≥10580. The lower bound is prior. In the new deterministic construction on m q vertices, the fibers are exactly the maximal distance-2 independent sets. Cross-fiber reachability follows from a nonzero quadratic coefficient polynomial and five complete blocks; Bertrand's postulate and open-twin padding cover all orders.

Prior work: [Taletskii–Pereyra, Utilitas Mathematica 129 (2026), 39–53](https://doi.org/10.61091/um129-02), published 2026-12-04, Theorems 4.3 and 4.7, Lemma 2.1 and Problem 5.1 (printed p. 51, not 52). Their upper bound was O(sqrt(n log n)). Searches of public literature and GitHub found no earlier equivalent proof or Lean formalization as of intake. Priority remains provisional.

Lean 4.36.0 (no Mathlib): supplied report states 16/16 build jobs, 0 sorry, 0 warnings, core axioms only. The actual Main.lean master theorem `taletskii_pereyra_problem_5_1_k2` was inspected: it states the universal lower bound and both unconditional existential upper bounds over finite simple isolate-free graphs. No local rebuild was required. CI independently builds the original archive and prints axioms before release.

- [Original manuscript PDF](manuscript.pdf)
- [Original TeX](manuscript.tex)
- [Lean source archive](maximal_distance2_lean.zip)
- [Python verifier](verify_gamma2.py)

Original files preserved for provenance. Correct printed page reference to 51; the manuscript's author field is a descriptive title rather than a personal name.
