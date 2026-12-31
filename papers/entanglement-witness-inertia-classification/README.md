# Complete inertia classification of bipartite and multipartite entanglement witnesses

**Ximing Wang — South China University of Technology**  
Preprint, December 31, 2026. [Paper (PDF)](paper.pdf) · [Source](paper.tex) · [Priority](PRIORITY.md) · [Audit](AUDIT.md) · [O.W.L. assessment](RATING.md).

For an arbitrary finite tensor product of local dimensions m_i, the nonzero Hermitian operators nonnegative on every fully product vector have inertia (q,z,r) if and only if r ≥ 1, q+z+r = ∏m_i, and

    r+q ≤ max { ∏b_i : 1 ≤ b_i ≤ m_i, Σ(b_i−1) ≤ r−1 }.

Every allowable inertia also occurs in the fully separable decomposable cone. The proof gives an inertia-preserving local compression; bipartite saturation forces actual product-local support. In unrestricted bipartite dimensions the sharp relation is q ≤ floor((r−1)^2/4). This resolves the 2020 positive-eigenvalue question and the 2024/25 open 2×4 (2,3,3) witness possibility, and substantially generalizes these questions.

The classification concerns inertia, not the full numerical spectrum, the narrower single-partial-transpose subclass, or absolute separability versus absolute PPT. No Lean formalization or external peer review is claimed.

Replay: `python3 verify.py` (Python standard library; 147,251 exact checks). The finite checks support the analytic proof, not replace it.
