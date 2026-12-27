# Uniform polynomial repair for domino-free weighted dijoin packing

**Ximing Wang, South China University of Technology**

At the existing R415 threshold p,q≥3d+3, for induced-domino-free deletion graphs H with Δ(H)≤d, arbitrary nonempty clusters and nonnegative integer arc weights, descending-level canonical Kempe repair takes at most τ·|M(H)|≤τ·|E(H)|≤τd·min(p,q) swaps. This removes the previous exponential-in-variable-d swap bound. No change to the existence theorem's threshold or hypotheses.

A harmonic charging proof bounds the number of maximal bicliques. Deterministic enumeration uses pairwise intersections, radix deduplication of padded sorted right-shore vectors before closure, and the biclique-count bound, for O(d²|E(H)|) word operations after adjacency preprocessing. The naive repeated-closure reference implementation has O(d³|E(H)|) intersection work. Running time is polynomial in the expanded multigraph (W = total arc weight), **not** claimed polynomial in binary-encoded weights or strongly polynomial.

Independent exhaustive 4×4 check: 65,536 labelled graphs, 48,160 domino-free, 189,933 bicliques, 353,120 exact edge charges. Incoming test replay: five suites passed, including 20 forced repairs and 8 cascade swaps with 24 downward blockers; 32 ordinary packing instances happened to require zero repair.

[PDF](paper.pdf) · [TeX](paper.tex) · [Independent exhaustive verifier](independent.py) · [Log](independent.log) · [Reference R417 verifier](verify_r417.py) · [Replay log](verify.log) · [Priority audit](PRIORITY.md)

Unformalized; no general Woodall claim or lower unrestricted threshold.
