# Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail

Ximing Wang · December 2026 · computer-assisted exact proofs, not Lean-formalized

For the antisymmetric Werner–Holevo channel in every dimension d≥2,
the maximum output operator norms are:

| Tensor power | Exact norm | Reproduce the upper-bound certificate |
| --- | --- | --- |
| 3 | 2/[d(d−1)²] | `python3 verify.py` |
| 4 | 4/[d²(d−1)²] | `python3 verify4.py` |
| 5 | 4/[d²(d−1)³] | `python3 verify5.py` |
| 6 | 8/[d³(d−1)³] | `python3 verify6.py` |
| 8 | 16/[d⁴(d−1)⁴] | `python3 verify8.py` |

For the fifth power, two maximally entangled pairs and a single
site with orthogonal testers attain the optimum. The upper bound is
uniform in the dimension, with 54 orbit identities and 924 positive
rational Gram matrices. The sixth-power certificate uses 26 orbit
identities and 1,105 positive rational Gram matrices. The eighth-power
certificate uses 57 orbit identities and 1,751 rational positive-semidefinite
Gram matrices. The last three verifiers use only Python's standard library. NumPy is required for the first two verifiers.
The note also derives an all-copy bound restricted to states prepared
from independent bipartite quantum sources without communication.
None of the verifiers runs an optimizer or tests just a finite set
of dimensions.

- [Manuscript](paper.tex)
- [Priority and scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- [v1.6.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.6.0)

For the seventh power, the sharp dimension-free product-overlap
bound is 1/16, attained in the limit d→∞. The maximum output operator
norm is exactly 1/648 at d=4 and 1/4000 at d=5. It is also exactly
8/[d³(d−1)⁴] for all d≥51,200 by an exact rational continuation bound.
The values at intermediate finite dimensions are not all covered. Replay
the fixed certificates with
`python3 verify7fixed.py certificate7-limit.json.gz certificate7-d4.json.gz certificate7-d5.json.gz`.

Replay the tail with `python3 verify7tail.py` (NumPy and python-flint).

The dimension-three all-power result predates this note. No claim is
made for arbitrary copy counts, general Schatten norms, or NPT distillability.
