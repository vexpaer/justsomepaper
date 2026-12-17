# Priority and prior work — MO 475014

**Mathematical priority:** 🟡 provisional first scoped result. The claim concerns the homotopy type of the order complex of affine totally isotropic subspaces over F₂ and the top-degree V-invariant subspace described in the manuscript. [MathOverflow 475014](https://mathoverflow.net/questions/475014) had no posted answer when checked on 2026-12-12.

**Lean priority:** 🟡 provisional first partial formalization. No equivalent public Lean implementation was found in targeted GitHub searches. The supplied project formalizes selected quadratic-form, translation, fixed-point, and arithmetic helper lemmas only; it does not formalize the general RAO induction, shellability, simplicial homology, socle theorem, or cyclic-subgroup restrictions.

## Related prior work

- [SageMath: AffineOrthogonalPolarGraph](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/classical_geometries.html) documents the established affine polar graph family.
- [Zhou and Wu, arXiv:2609.26240](https://arxiv.org/abs/2609.26240) studies first subconstituents of orthogonal graphs, affine polar graph structure, cliques, cores, and automorphisms. The located source does not state the exact affine-poset homotopy or top-homology invariant results claimed here.
- [MathOverflow 475014](https://mathoverflow.net/questions/475014) is the original open question.

## Limits

The general RAO argument is a manuscript-level proof candidate and requires independent mathematical review. The cyclic-subgroup theorem in Section 3.2 is stated without proof; only n = 2 ranks are computed by Python. The n = 2 Loewy and endomorphism-ring claims in Section 3.3 are not reproduced by the supplied verifier or Lean code. The complete F₂[V]-module is not classified by this artifact.

Provisional priority is not a certification of worldwide priority, correctness, peer review, or a complete resolution of the original representation-theoretic question.
