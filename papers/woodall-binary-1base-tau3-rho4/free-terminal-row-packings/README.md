# Free terminal rows: complete missing-neighbor macro family

Ximing Wang (South China University of Technology), December 30, 2026. [PDF](paper.pdf) · [TeX](paper.tex) · [Exact independent verifier](verify.py) · [Verification log](verify.log).

For **all k≥3 and all weakly connected loopless directed macro-multigraphs**, the single-missing-neighbor bridge expansion admits a partition into k dijoins if and only if each source degree is at least k. No tree, SCC-size, commutative permutation, or holonomy restriction. A row-wise terminal fill retains the tail-star property and completely removes the terminal anchor compatibility constraint. Also permits one designated second bridge at each zero-internal terminal to omit a non-permutation label function of max fiber k−2 for k≥4. This proves τ=ν=k for the stated family; not general Woodall or a reduction of another class to this model.

Exact replay: 21,221 macro instances (19,455 exhaustive small graphs, 1,000 random mixed multigraphs, 766 closed root-path cases), 1,033,741 sink partitions, 48,447,660 contracted directed arc checks, 110,383 strong colors. Additionally 13,856 local terminal instances, 95,498 strong colors and 1,669,308 tail-star checks; 5,067 colliding second-terminal bridges. Run python verify.py with the standard library. Counts are supporting evidence; proof is all k≥3. Parent E/89 retained, no Lean.
