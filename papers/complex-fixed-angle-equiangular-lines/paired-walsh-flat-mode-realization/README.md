# Flat-mode complex cluster realization

This continuation proves exact global realization of every admissible finite-abelian translation-invariant Hermitian cluster Gram (including every circulant cluster), and more generally matched pairs with flat orthogonal real lines and skew planes. The paired Walsh shear involutions allow both components of a plane to be spread independently while maintaining exact normalized cross isometry. Their entrywise squares cancel on every local kernel.

It also proves the single-core real-cross construction fails uniformly near the four-point simplex, using a dimension intersection inside the five-dimensional traceless symmetric matrix space. The exact high-phase four-cycle family is realized across its full admissible range. General nonuniform complex circulations, unmatched mixed types and unrestricted integer cardinality remain open.

- [Paper](paper.pdf) / [source](paper.tex)
- [Audit](AUDIT.md) / [priority review](PRIORITY.md)
- Run `python verify.py` for 731,238 exact integer assertions/entries. Run `OPENBLAS_NUM_THREADS=1 python numerical.py` and `OPENBLAS_NUM_THREADS=1 python constant_five.py` for supplementary finite numerical checks (NumPy needed).

No Lean or external peer review. The parent O/90 provisional assessment is unchanged.
