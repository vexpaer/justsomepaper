# Exact Three-, Four-, and Five-Copy Werner–Holevo Output Norms in Every Dimension

Ximing Wang · December 2026 · computer-assisted exact proofs, not Lean-formalized

For the antisymmetric Werner–Holevo channel in every dimension d≥2,
the maximum output operator norms are:

| Tensor power | Exact norm | Reproduce the upper-bound certificate |
| --- | --- | --- |
| 3 | 2/[d(d−1)²] | `python3 verify.py` |
| 4 | 4/[d²(d−1)²] | `python3 verify4.py` |
| 5 | 4/[d²(d−1)³] | `python3 verify5.py` |

For the fifth power, two maximally entangled pairs and a single
site with orthogonal testers attain the optimum. The upper bound is
uniform in the dimension, with 54 orbit identities and 924 positive
rational Gram matrices. The fifth-power verifier uses only Python's
standard library. NumPy is required for the first two verifiers.
None of the verifiers runs an optimizer or tests just a finite set
of dimensions.

- [Manuscript](paper.tex)
- [Priority and scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- [v1.2.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.2.0)

The dimension-three all-power result predates this note. For d≥4 the
claims here are about powers 3, 4, and 5, not all copy counts, general
Schatten norms, or NPT distillability.
