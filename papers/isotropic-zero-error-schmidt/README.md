# Exact Schmidt numbers of isotropic products

**Ximing Wang · v1.3.0 · 2026-12-10**

- Complete two-factor qubit classification for arbitrary fidelities. The rank-three endpoint for identical factors is \((2+\sqrt{2})/4 \approx 0.85355339\), not \(\sqrt{3}/2\). In the entangled quadrant, the rank-three region is a quarter disk.
- An exact rank-deficiency witness for any nonnegative combination of partial Bell projections, for arbitrarily many factors of heterogeneous dimensions. Its optimum and, for positive singleton weights, optimizer rigidity follow from a product-kernel resolvent comparison.
- Exact full-Schmidt-number threshold in all dimensions and all tensor lengths: the last transition is governed by a product of one-site square-root expressions. For identical factors it occurs at infidelity asymptotic to (ln 2)^2/[(d−1)n^2], not the exponentially small scale of the global fidelity test.
- Arbitrary-factor exact low-rank region up to the smallest active local dimension; exact regularized zero-error cost at infinitely many fidelities and a sharp first-order expansion near separability. This is not a formula for the vanishing-error cost or for arbitrary ranks of arbitrary products.

The v1.3.0 supplement proves the exact rank-8, rank-16 and Fourier-dual rank thresholds at every qubit copy count, using explicit rational certificate files. The v1.2.0 supplement determines the rank-three coherence threshold for every number of qubit copies and the cubic finite-length deficit, as well as the exact rank-four threshold for both coherence and Schmidt number at every copy length. The v1.1.0 supplement computes the exact three-copy rank-three coherence endpoint (0.718995…), proves a strict gap after isotropic twirling, and brackets the Schmidt-number threshold by 0.7202937 and 0.721118. The v1.0.1 revision makes the prior coherence and antidistinguishability constructions explicit and identifies the exact overlap with their results.

[Paper](isotropic-zero-error-schmidt.pdf) · [TeX](isotropic-zero-error-schmidt.tex) · [Priority and scope](PRIORITY.md)

Replay the exact supporting arithmetic with `python3 verify_moments.py | diff -u exact-replay.log -` and verify the snapshot with `sha256sum -c SHA256SUMS`. To build the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error isotropic-zero-error-schmidt.tex` twice with standard LaTeX packages. The proof is analytic; there is no Lean formalization.
