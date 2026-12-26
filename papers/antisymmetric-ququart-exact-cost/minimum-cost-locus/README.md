# The minimum LOCC cost locus for antisymmetric support states

The [December 26 collective-phase/rank-adaptive refinement](collective-rank-stability/) improves the unrestricted local constants in dimensions 3–8, supplies dimension-independent bounded-rank constants and strengthens the logarithmic cost gap. [Liston (October 22, 2026)](https://doi.org/10.5281/zenodo.23579771) previously proved the shared endpoint/purity/arbitrary-channel theorem; this independent proof and distinct minimum-cost-locus results are retained, with corrected endpoint priority.

**Ximing Wang** · December 2026. [Paper](minimum-cost-slater-locus.pdf) · [LaTeX](minimum-cost-slater-locus.tex) · [Priority and scope](PRIORITY.md).

The [December 24 refinement](stability-refinement/) strengthens the local stability constants and gives the logarithmic cost-gap lower bound, with exponential strong converse.

For a fixed block of m physical antisymmetric sites (of arbitrary, possibly different, local dimensions), the asymptotic LOCC cost of a state on the tensor wedge support equals m ebits **if and only if** the state is a convex mixture of products of local simple wedges. For every other state the manuscript gives a positive squared-distance lower bound on the excess, with exponentially vanishing formation success below the bound. The all-dimensional norm proof is strengthened to arbitrary linear companions, which permits exponentially tilted witnesses.

This does not evaluate cost at every point outside the locus. It does not solve the Werner problem with positive weight in both symmetric and antisymmetric sectors. This supplement is analytic and not Lean-verified. The project's previous Lean backbone does not cover this new theorem.

Replay: python verify_slater.py | diff -u exact-replay.log -
