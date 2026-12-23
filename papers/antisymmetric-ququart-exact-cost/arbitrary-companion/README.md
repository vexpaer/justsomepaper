# Strong output purity multiplicativity in every dimension

**Ximing Wang**, December 24, 2026. [PDF](arbitrary-companion.pdf) · [LaTeX](arbitrary-companion.tex) · [Exact algebra replay](verify_arbitrary_companion.py).

For every local dimension d ≥ 2, the one-particle reduction of the exterior square is strongly multiplicative in maximum output 2-norm against **every finite-dimensional quantum channel**. The original all-dimensional manuscript had a d ≤ 17 arbitrary-companion cutoff; the [December 10 minimum-cost-locus manuscript](../minimum-cost-locus/minimum-cost-slater-locus.tex) already removed it even for arbitrary linear companions. This note restates that result and is not a separate new priority claim.

For d ≥ 6 the note records a strict purity deficit of at least η_d(p₀+p₂), where η_d = min((d−4)/(4(d−2)), 3/(2d)), and classifies every maximizing pure input as a simple-wedge product with an optimal companion input. The displayed stability estimate is superseded by the [sharper stability refinement](../minimum-cost-locus/stability-refinement/).

The key step, already in the December 10 manuscript, is the rectangular cyclic trace identity Tr_C[(A_j A_i*)²] = Tr_E[(A_i* A_j)²], yielding a bound by both marginal overlaps, and hence the improved rank-six swap coefficient 2/5 for arbitrary companions.

**Verification:** `python verify_arbitrary_companion.py` (standard library) checks 2,000 exact Gaussian-integer rectangular matrix controls, 9,995 rational dimension checks, and 5,000 exact rank inequalities. The proof uses the earlier signed transport and exterior-square averaging; the finite checks do not establish the general analytic theorem by themselves. The earlier proof was independently examined in the [December 10 OQP literature review](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-10-literature-update.md), not this new supplement. The earlier minimum-cost-locus proof is the correct internal priority reference. The revised note does not claim additional novelty.

No general p ≠ 2 multiplicativity, von Neumann entropy additivity, interior Werner cost, distillation, or new Lean coverage is claimed. Earlier release and Zenodo archives are unchanged.
