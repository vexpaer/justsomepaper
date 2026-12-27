# Weighted dijoin packing with degree-two deletions at five clusters per side

**Ximing Wang — South China University of Technology (2026-12-26).** Independently repaired mathematical result from the Gemini1 R409 research direction.

For every p,q ≥ 5, nonempty source and sink clusters, arbitrary bipartite deletion graph H with maximum degree at most two (including isolated four-cycles), and nonnegative integral individual-arc weights, the weighted packing number of dijoins equals the minimum weighted dicut. This strictly improves the prior unrestricted p,q ≥ 7 and C₄-free p,q ≥ 6 thresholds. Together with the earlier min(p,q) ≤ 2 theorem, the remaining small-side range is 3 or 4. No general Woodall conjecture resolution or optimality claim is made.

The proof closes an asymmetric five-cluster boundary in the two-color repair argument; its running time is polynomial in the explicit edge-copy expansion, not in binary encoded weight length alone. Lean: not formalized.

Files: [paper](paper.pdf), [LaTeX source](paper.tex), [independent exact verifier](verify.py), [verification log](verify.log), [priority and scope](PRIORITY.md). Run `python verify.py`. All 810 component-type graphs, 11,679 generated color families, 31,294 candidate flips, 35,643 pairwise comparisons and 28,520 physical-shore checks passed. These finite tests are secondary checks of the analytic proof, not proof by sampling.
