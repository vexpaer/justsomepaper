# Sharp tensor amplification of separable overlap through local rank three

By Ximing Wang (with AI assistance). Mathematical proof with exact regression examples; **[Lean-verified normalized Schmidt-coordinate bounds and qutrit witness](lean/README.md)** (134 audited theorems at the last confirmed checkpoint; arbitrary-tester reduction and full rigidity classification remain unfinished in Lean).

For a positive bipartite complex operator, let \(h\) be its maximum product expectation. When two bipartite operators are tensored and their corresponding parties grouped, the sharp amplification factors relative to \(h(J)h(K)\) are **1, 1 and 4/3** at smaller local tester Schmidt ranks **1, 2 and 3**, respectively. This proves strong multiplicativity for every qubit–qudit positive operator against arbitrary positive partners, with neither trace preservation nor a PPT assumption. It answers the arbitrary two-qubit question in [Dilley–Chang–Larson–Chitambar (2025)](https://doi.org/10.1103/4ct9-2xhs).

At rank three, the original Werner–Holevo example is globally extremal. Every saturating compressed pair has the qutrit antisymmetric form tensored with an identity, up to local bases; the other tester's Schmidt amplitudes come in triples. This gives sharp operator-norm endpoint bounds for completely positive maps with one local dimension at most three, and corresponding bounds for squared tripartite injective norms. It does not settle arbitrary higher dimensions, other Schatten exponents, real-product optimization, or the unrestricted many-copy qutrit question.

- [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
- [Priority and literature](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- To replay the exact regression examples, run **python verify.py** with Python 3 and NumPy 2.3.5. It tests Gaussian-integer identities, 180 finite rank-bound examples, 28 qutrit saturation examples with spectators, 20 qubit saturation examples, and 3 Schmidt trace identities. The argument in the paper, not the tests, proves the universal results.
