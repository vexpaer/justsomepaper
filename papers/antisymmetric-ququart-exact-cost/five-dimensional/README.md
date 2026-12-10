# Exact antisymmetric entanglement cost in local dimension five

**Ximing Wang**, December 2026. [Paper (PDF)](antisymmetric-ququint-exact-cost.pdf) · [LaTeX source](antisymmetric-ququint-exact-cost.tex) · [Priority and scope](PRIORITY.md).

The normalized dimension-five antisymmetric Werner state has LOCC entanglement cost exactly **one ebit**, with entanglement of formation exactly n at every tensor power n. Its one-particle reduction channel has strong maximum output 2-norm multiplicativity with an arbitrary companion. This also covers all heterogeneous products of dimension-four and dimension-five antisymmetric states.

A companion threshold proves the exact finite-copy maximum purity 2^(-n) through four, three, two and two copies in local dimensions six, seven, eight and nine, respectively. It does not determine the regularized LOCC cost in those higher dimensions.

Analytic proof and exact coefficient replay; not Lean-formalized. Replay with `python -m pip install sympy==1.14.0` and `python verify_five_lift.py`. Verify files with `sha256sum -c SHA256SUMS`.
