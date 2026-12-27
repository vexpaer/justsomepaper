# The antisymmetric Werner state costs one ebit in every dimension

**Ximing Wang**, December 2026. [Paper (PDF)](exact-antisymmetric-entanglement-cost.pdf) · [LaTeX](exact-antisymmetric-entanglement-cost.tex) · [Priority and scope](PRIORITY.md).

The normalized bipartite antisymmetric projector has exact asymptotic **LOCC entanglement cost one ebit in every local dimension d ≥ 2**. More strongly, the sharp physical reduced purity on any product of n antisymmetric subspaces, with arbitrary possibly different dimensions, is `2^(-n)`. The formation and LOCC costs of the corresponding product states are both n ebits.

The proof treats arbitrary self-complementary companion channels. With an unrestricted companion the same squared maximal output 2-norm multiplication identity is established through local dimension 17. The method combines a rank-six symmetric swap bound with an exterior-square trace-norm estimate averaged over four-planes. It closes the physical antisymmetric-endpoint problem, not the general Werner-state cost problem, the PPT-relaxation problem, or LOCC distillation.

The all-dimension theorem is entirely analytic. The included exact Python replay checks the sector conventions, arithmetic identities and thresholds. Run `python verify_exact_all.py` and `sha256sum -c SHA256SUMS`. This work has not been formalized in Lean.
