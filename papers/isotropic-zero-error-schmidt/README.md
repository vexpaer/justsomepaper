# Exact zero-error entanglement cost of isotropic states

**Ximing Wang · v2.0.0 · 2026-12-10**

- **Every dimension and fidelity:** the regularized cost of exact LOCC preparation is \(\log_2\max\{1,dF\}\). The same formula was previously known for PPT-preserving operations. The separate vanishing-error cost is not addressed by this theorem.
- **Finite qubit products with unequal fidelities:** the exact whole-Bell-pair cost is \(\lceil\sum_i\log_2\max\{1,2F_i\}\rceil\). The construction also gives exact tests at divisible budgets, and at most one extra Bell pair over the rounded lower bound for arbitrary mixed dimensions.
- **Exact coherence:** the regularized cost of \((1-r)I/d+rJ/d\) is \(\log_2(1+(d-1)r)\). A size-tilted monotone coupling on coordinate subgroups gives an analytic proof and replaces the earlier separate power-of-two certificates.
- Earlier results include the exact two-copy rank-three threshold \((2+\sqrt2)/4\), the full-Schmidt-number transition in arbitrary isotropic products, and a strict gap between coherence and Schmidt-number thresholds at rank 3 for three qubit copies. Finite intermediate ranks are not generally classified.

[Paper](isotropic-zero-error-schmidt.pdf) · [TeX](isotropic-zero-error-schmidt.tex) · [Priority and scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)

The new theorem is analytic. Run python3 verify_transport.py and compare its output to transport-replay.log. The SHA256SUMS manifest verifies the release source snapshot. Previous exact checks are retained for the independent rank-threshold results. There is no Lean formalization.
