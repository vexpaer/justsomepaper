# Order nine: infinite alternation of normal amplified orbit distances

**Ximing Wang — South China University of Technology** · January 1, 2027

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [proof audit](AUDIT.md) · [priority](PRIORITY.md) · [rating](RATING.md).

One fixed diagonal normal pair of order nine gives squared distance 27/13 at every even repetition and a gap of at least c/h above it at every odd repetition h. This improves order 12 and gives a new upper bound on the smallest counterexample order in Esa's second residual question; it is not a minimality theorem. The first residual question (infinite alternation for a fixed pair) is satisfied.

The fourth spectral variable has zero leading reduced Gram cross; a higher-order dual transportation potential forces a discrete color allocation. The trace potential cancels by a marginal identity, while a two-scale relative estimate makes the positive global certificate coercive.

Replay: `python3 exact_gram.py` (numpy, sympy); arithmetic in Q(i√3), 78 independent unpolarized coefficient identities, 27 scalar triples, 18 color costs and 1,000 parity checks. See verification.log and SHA256SUMS. These finite identities support the analytic all-multiplicity proof; no Lean or external review claim.
