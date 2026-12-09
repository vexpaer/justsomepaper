# Exact Werner–Holevo Tensor-Power Norms and Sharp Seven- and Ten-Copy Limits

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
- [v1.7.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.7.0)

For the seventh power, the sharp dimension-free product-overlap
bound is 1/16, attained in the limit d→∞. The maximum output operator norm is exactly
8/[d³(d−1)⁴] for every integer 4≤d≤50 and for all d≥3,900.
The intervening dimensions are not covered by this version.
Replay the exact finite-window and tail certificates with
`python3 verify7tail.py 50` (NumPy and python-flint); the original
endpoint and d=4,5 witnesses can also be checked with
`python3 verify7fixed.py certificate7-limit.json.gz certificate7-d4.json.gz certificate7-d5.json.gz`.

The dimension-three all-power result predates this note. No claim is
made for arbitrary copy counts, general Schatten norms, or NPT distillability.

For ten copies, the product overlap is at most 1/32 in every
dimension and converges to 1/32 as d→∞. In channel normalization,
(d−1)^10 times the maximum output operator norm converges to 32.
Five Bell pairs give the matching asymptotic lower bound. This is
not an exact formula at arbitrary finite d.

Replay the ten-copy endpoint with
`python3 verify_fixed_extended.py 10 certificate10-limit.json.gz`.
