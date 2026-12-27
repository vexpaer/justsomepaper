# Exact admissible Boolean-polynomial symmetry exclusions

Ximing Wang (South China University of Technology), December 26, 2026.

An independently checked finite theorem excludes **20 specified block-symmetry classes**: four at (q,s)=(8,3), all five listed at (9,3), seven at (10,4), and all four listed at (12,5). Nineteen classes allow either value at the zero input; only the explicitly pinned S3 class at (10,4) imposes zero low/high boundary layers and full coefficient one. The exact generator permutations, block sizes, and pin parameters are in cases.json.

Each certificate proves infeasibility of integer Möbius inequalities by exhaustive binary branching with sound integer interval propagation. The separate checker reconstructs all coefficients via explicit cube submasks and compares them with the combinatorial block-count formula. **1,489,197 branch nodes, 1,489,217 contradiction leaves and 16,891,125 implications** independently passed. No floating MILP status is used as proof. To regenerate the trees and independently validate them, run `python3 verify.py` (standard-library Python and C++17 compiler). The checker rejects incomplete and noncontradictory leaves. The certificates are regenerated rather than committing megabytes of trees.

The original primary paper already reports (32,12), exponent 8/3, in Section 4 (v1 is the current arXiv version). Thus these are scoped finite exclusions, **not** a graph exponent improvement, not general nonexistence at q=8 or q=9, not the unrestricted graph-inertia result, and not a Lean proof.

- [Paper PDF](paper.pdf) · [TeX source](paper.tex)
- [Exact case manifest](cases.json) · [Search source](search.cpp) · [Independent checker](check.py) · [Reproduction](verify.py) · [Audit log](verification.log)
