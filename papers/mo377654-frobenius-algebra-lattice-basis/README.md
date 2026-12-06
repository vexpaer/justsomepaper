# MO 377654 — Monomial lattice bases of commutative Frobenius algebras

**Author:** Ximing Wang.

**Provisional original results, not a complete classification.** Original manuscript and Lean ZIP are retained verbatim as research artifacts; this README supersedes their overbroad scope claims.

- Q1: universal counterexample A8 = K[x,y,z]/(x²,z²,y²−xz), with no meet of x,y in its unique basis of monomial images. Q2a: non-isomorphic examples sharing B2 over F2/F3 and specified field classes.
- Q2b: realizations of diamonds and parallel chains and a five-element kite; no necessary-and-sufficient classification. The kite poset 1 > x,y > z > s is **graded**, with ranks 3,2,2,1,0; the manuscript's “non-graded” label is erroneous. The multiplication may be nonhomogeneous in the displayed generators.
- Unique-coatom rigidity was already observed in MO 365106 (2020); do not claim priority for it. The original question already gives Boolean, product-of-chains and pentagon examples. Quadratic-form algebras themselves are standard; novelty concerns the explicit divisibility-lattice conclusions and counterexamples, not the abstract algebras.
- Lean: source report states Lean 4.36.0, 14/14 build jobs, zero sorry/admit, 109 lemmas. Source uses bespoke coordinate algebra definitions; exported statements cover A8 socle/closure/non-lattice, F2/F3 non-isomorphism, diamond and kite realizations. Quotient-presentation identification and global classification are not established by the exported theorems. No prior matching Lean implementation found by exact MO ID and public search; priority provisional.
- Sources: [MO 377654](https://mathoverflow.net/questions/377654), [MO 365106](https://mathoverflow.net/questions/365106), [Left to Solve](https://lefttosolve.com/p/mo-377654), [prior example of a quadratic-form Gorenstein algebra](https://publikationen.uni-tuebingen.de/xmlui/bitstream/handle/10900/83393/Dissertation-Faten-Komaira.pdf).

Audit date: 2026-12-05. Reproduce with the included ZIP: unzip, cd mo377654, lake build.
