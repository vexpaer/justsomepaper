# Exact Werner–Holevo Tensor-Power Norms Through Eight Copies and Sharp Nine- and Ten-Copy Limits

Ximing Wang · December 2026 · computer-assisted exact proofs + standalone Lean 4 formalization (`lean/`)

For the antisymmetric Werner–Holevo channel in every dimension d≥2,
the maximum output operator norms are:

| Tensor power | Exact norm | Reproduce the upper-bound certificate |
| --- | --- | --- |
| 3 | 2/[d(d−1)²] | `python3 verify.py` |
| 4 | 4/[d²(d−1)²] | `python3 verify4.py` |
| 5 | 4/[d²(d−1)³] | `python3 verify5.py` |
| 6 | 8/[d³(d−1)³] | `python3 verify6.py` |
| 7 | 8/[d³(d−1)⁴] | `python3 verify7tail.py 50` |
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
- [v1.8.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.8.0)

The seventh-power proof glues a finite window, a large-dimension
tail, and twelve rational positivity charts across the entire gap.
The middle-interval verifier rationalizes an inverse candidate, then
checks every identity and inequality exactly. It does not assume
any floating-point result. Use NumPy and python-flint for this check.

The dimension-three all-power result predates this note. No claim is
made for arbitrary copy counts, general Schatten norms, or NPT distillability.

For both nine and ten copies, the sharp dimension-free product
overlap is 1/32, attained as d→∞. In channel normalization,
(d−1)^n times the maximum output operator norm converges to
16 at n=9 and 32 at n=10. The paired formula is also exact for
all sufficiently large dimensions at both n=9 and n=10.
This is not a general finite-dimensional formula for those powers.

- `python3 verify_fixed_extended.py 9 certificate9-poly.json.gz`
- `python3 verify_fixed_extended.py 10 certificate10-poly.json.gz`
- `python3 verify10tail.py` for eventual ten-copy exactness
- `python3 verify9tail.py` for eventual nine-copy exactness
