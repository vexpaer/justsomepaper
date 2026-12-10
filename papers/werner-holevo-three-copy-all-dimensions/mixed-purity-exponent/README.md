# Exact finite-dimensional exponent of the antisymmetric purity PPT relaxation

**Ximing Wang**, December 2026. [Paper (PDF)](werner-purity-exponent.pdf) · [TeX](werner-purity-exponent.tex) · [Priority and scope](PRIORITY.md).

The full swap-parity-preserving, two-copy PPT linear program of Christandl, Schuch, and Winter has exact exponential factors

- `1/2` at dimensions 2 and 3;
- `(2d-1)/(3d)` for 4 through 9;
- `3d(d^3-3d^2+2d+2) / (2(2d^4-3d^3+d^2-8d-8))` for every d ≥ 10.

For arbitrary dimension lists the relaxed value lies between one quarter of the corresponding product and the product itself. Repetitions of a fixed list approach that upper estimate with relative error decaying geometrically. This gives stricter LOCC entanglement-cost lower bounds for every finite d ≥ 6 than the previous supplements. The true purity and the exact LOCC cost for d ≥ 4 are not settled.

The proof is analytic. A two-sided row-cone identity gives the upper bound; four explicit tensor terms give a positive lower witness and maintain swap parity. The finite replays check exact identities, polynomial coefficient signs and mixed profiles; they are not what extends the proof to arbitrary dimensions or tensor length.

To replay: `python -m pip install sympy==1.14.0`, then `python verify_exponent.py`. Verify file checksums with `sha256sum -c SHA256SUMS`. This is a mathematical supplement in the existing Werner–Holevo project, not a new Lean verification or a claim that the parent conjecture is solved.
