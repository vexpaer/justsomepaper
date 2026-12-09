# Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds

Ximing Wang · December 2026 · computer-assisted exact proofs, not Lean-formalized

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
| 9 | 16/[d⁴(d−1)⁵] | Run the higher-copy replay below |
| 10 | 32/[d⁵(d−1)⁵] | Run the higher-copy replay below |
| 12 | 64/[d⁶(d−1)⁶] | Exact finite witnesses and connected rational Gram charts |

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
- [v1.11.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.11.0)

The seventh-power proof glues a finite window, a large-dimension
tail, and twelve rational positivity charts across the entire gap.
The middle-interval verifier rationalizes an inverse candidate, then
checks every identity and inequality exactly. It does not assume
any floating-point result. Use NumPy and python-flint for this check.

The dimension-three all-power result predates this note. No claim is
made for arbitrary copy counts, general Schatten norms, or NPT distillability.

For both nine and ten copies, the sharp dimension-free product
overlap is 1/32, attained as d→∞. The finite-dimensional paired
formulas are exact for every d, not just in the large-dimension tail.
The upper-bound proof joins exact finite witnesses to an explicit
tail via positive rational Gram charts. To reproduce either proof,
set `N FIRST TAIL` to `9 140 10000` or `10 25 1000`, respectively:

```sh
# Use: set -- 9 140 10000   or: set -- 10 25 1000
N=$1; FIRST=$2; TAIL=$3
python3 verify_fixed_extended.py "$N" "certificate${N}-poly.json.gz"
python3 "verify${N}tail.py" --store-samples
python3 verify_relative.py "$N" "$TAIL"
python3 integer_chart_tables.py "$N"
python3 verify_mid.py "$N" "$FIRST" "$TAIL"
python3 verify_finite.py "$N" "$FIRST"
```

These verifiers require NumPy and python-flint. An approximate
inverse candidate is checked by exact arithmetic; the proof does not
assume floating-point positivity. No claim is made for arbitrary
higher copy counts or NPT distillability.

For eleven and fourteen copies the sharp dimension-free product overlaps
are 1/64 and 1/128. The paired maximum-output formulas
32/[d⁵(d−1)⁶] and 128/[d⁷(d−1)⁷] also hold for all sufficiently large
dimensions, respectively. This does not resolve the thirteenth power,
the remaining finite dimensions for eleven or fourteen, or arbitrary
copy counts. See [the release CI workflow](../../.github/workflows/werner-holevo-three-copy-all-dimensions.yml)
for exact replay of points, continuous charts, and structural limits.
