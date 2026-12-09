# Exact Three- and Four-Copy Werner–Holevo Output Norms in Every Dimension

Ximing Wang · December 2026 · computer-assisted exact proof, not Lean-formalized

For every d≥2, the maximum output operator norm of the third tensor
power of the antisymmetric Werner–Holevo channel is 2/[d(d−1)²].
Equivalently, the maximum product overlap of three antisymmetric
projectors is (d−1)/(4d). The lower bound pairs two copies and
uses orthogonal vectors on the third. The upper bound is a bosonic
two-extension certificate uniform in the dimension.

- [Manuscript](paper.tex)
- [Priority and scope](PRIORITY.md) · [Provisional O.W.L. assessment](RATING.md)
- [Rational certificate](certificate.json) · [Exact verifier](verify.py)
- [v1.1.0 PDF and sources](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.1.0)

Run python3 verify.py with NumPy installed. It checks 112 positive
rational Gram matrices and 210 exact interpolation identities.
No numerical optimization is needed. The fourth power also has an exact formula: 4/[d²(d−1)²].
Run python3 verify4.py for the separate four-copy certificate.
The results concern the third and fourth powers, not all copy counts or all Schatten norms.
