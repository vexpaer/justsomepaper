# Exact two-core Werner PPT atlas

[Manuscript](werner-two-core-atlas.pdf) · [TeX](werner-two-core-atlas.tex) · [Priority and scope](PRIORITY.md)

An exact piecewise rational formula for two antisymmetric Werner factors,
in every ordered local dimension pair a ≥ b ≥ 3, tensored with a maximally
entangled projector of any rank m ≥ 1. For m = 2^k this gives all profiles
with two nonqubit factors and k qubit singlets. At any fixed m ≥ 2 the
nontrivial PPT-to-separable ratio among the one- and two-core families is
minimized uniquely by two qutrits.

Replay with the standard library:

    sha256sum -c SHA256SUMS
    python3 verify.py

The manuscript proves all regions by analytic primal/dual certificates.
The independent replay checks these with exact fractions over a finite
grid including region boundaries, ties, exceptions, and large unequal
parameters. There is no new Lean verification or separate O.W.L. grade.
