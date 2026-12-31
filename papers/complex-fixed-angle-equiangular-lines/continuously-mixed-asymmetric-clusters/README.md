# Continuously mixed fully asymmetric complex clusters

**Ximing Wang — South China University of Technology, 2026-12-31**

- At every fixed 4 < t < 4.489308251..., infinitely many genuinely distinct fully asymmetric pairs near the triangle–apex family occur together in asymptotically optimal exact complex equiangular systems (common absolute inner product 1/(1+t), coefficient 8/3).
- Match the normalized rank-two skew magnitude; the common-channel cross isometry and positive real leading core then work for distinct local Grams. The antipodal circle argument does not require monotonicity of the skew invariant.
- Exact example at t=17/4: 15-dimensional contraction, nonsingular Jacobian, locally smooth three-parameter mixed-pair family and continuation to nearby angles. Both shapes have four distinct kernel weights and all six nonreal edges. The kernel weight multisets are distinct after normalization and label permutation.
- Finite angle 4/21 certificates: 480, 992, 2016, 4064 lines of rank at most 200, 392, 776, 1544.
- Same parent project, not a separate O-admission, release or universal mixed-realization theorem. No Lean or external peer review.

[Paper PDF](paper.pdf) · [TeX source](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

Reproduce with Python 3 standard library only:

    python verify_rotation.py
    python verify_mixed_finite.py
    sha256sum -c SHA256SUMS

The root proposal is frozen in mixed.json; the verifier recomputes all interval derivatives and applies a contraction proof, not a numerical root-finding claim.

