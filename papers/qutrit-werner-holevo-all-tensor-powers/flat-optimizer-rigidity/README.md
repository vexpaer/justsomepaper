# Flat optimizer rigidity and trace-cubic proof (December 31)

A new supplement to the [parent all-copy qutrit determinant theorem](../paper.tex), with author Ximing Wang (SCUT).

- Every even diagonal optimizer has flat one-site marginals. The exact trace-cubic identity reduces the original norm argument to the reduction bound and the existing calibration, eliminating its sharp third-moment/Casimir step.
- Every pair marginal is either I9/9 or has largest eigenvalue strictly greater than 1/2; the latter is distillable/NPT and has trace-norm distance greater than 1/6 to the set of normalized PPT states.
- The graph of nonmaximally mixed pair marginals has degree at most 5695, uniformly in the number of copies. A maximally mixed pair gives an exact isometric restriction of the remaining form to the normalized two-copy determinant.
- The rigidity theorem uses the parent's sharp moment bound; the alternative norm proof does not. No classification of arbitrary (non-diagonal) maximizing triples, factorization into pairs, higher-dimensional norm, or new Lean proof is asserted.

[Paper PDF](paper.pdf) · [Source](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

Reproduce: `python3 verify.py` (standard library, exact Gaussian-integer and rational arithmetic; 2491 checks); `sha256sum -c SHA256SUMS`. Historical parent releases and existing Lean verification are unchanged. This new supplement has not been formalized in Lean.
