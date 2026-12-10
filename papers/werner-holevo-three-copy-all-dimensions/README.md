# Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds

Ximing Wang · December 2026 · exact proofs with a separate partial Lean backbone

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
- [v1.18.0 PDF and source archive](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.18.0)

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

## Unequal local dimensions

[v1.21.0 mixed-dimension supplement](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.21.0):

- **Three factors** $a \ge b \ge c \ge 2$: exact maximum output operator norm $2/[b(a-1)(c-1)]$; also an exact two-chart PPT formula. [Proof and certificate](mixed-three/)
- **Four factors** $a \ge b \ge c \ge d \ge 2$: exact norm $4/[bd(a-1)(c-1)]$. [Analytic transfer proof](mixed-four/)
- [Complete optimizer characterization](mixed-rigidity/) for both counts, including dimension-two equality cases.

[v1.22.0 five- and six-factor supplement](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.22.0):
the profiles $(a,b,b,b,d)$ and $(a,b,b,b,d,e)$ are exact for
$a \ge b \ge d \ge e \ge 2$, including all optimizing testers.
[Proof and exact replay](mixed-five-six/).

The [heterogeneous profiles and PPT supplement](mixed-ppt-heterogeneous/) gives
new exact five/six profiles including fully unequal examples, four sharp
three-large-dimension limits, and a uniform all-copy PPT relative estimate
with three exact finite chambers and a sharp initial negativity tradeoff.
No new Lean coverage is claimed by this supplement.

The [uniform qutrit-fourth-site supplement](mixed-fourth-qutrit/) determines
the actual separable five/six-factor optima for every ordered profile
with fourth dimension three. The largest three dimensions are independent
and unbounded. Exact finite/interval rational replay, no new Lean claim.

The [uniform dimension-four fourth-site supplement](mixed-fourth-ququart/) proves
the actual five/six separable optima for every ordered profile whose fourth
dimension is four. It is independent of the qutrit case and covers every
finite middle scale by exact rational point/interval proofs; no new Lean claim.

The [unequal optimizer rigidity note](mixed-unequal-optimizer-rigidity/) classifies
all optimal testers for the five/six profiles with fourth dimension three or four,
including the exact final-qubit singlet condition. Analytic rectangular-Bell
obstruction plus strict rational margin audit, not new Lean coverage.

[v1.27.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.27.0)
extends the exact values and all optimizer equality cases to
[fourth dimension five](mixed-fourth-dimension-five/).
[v1.28.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.28.0)
does the same for [fourth dimension six](mixed-fourth-dimension-six/).
The other dimensions remain arbitrary, subject to ordering.
These extensions use strict rational certificate replay, not new Lean coverage.

The v1.19.0–v1.39.0 supplements (`mixed-three/`, `mixed-four/`, `mixed-rigidity/`, `mixed-five-six/`, `mixed-ppt-heterogeneous/`, `mixed-fourth-qutrit/`, `mixed-fourth-ququart/`, `mixed-unequal-optimizer-rigidity/`, `mixed-fourth-dimension-five/`, `mixed-fourth-dimension-six/`, `mixed-ppt-five-chambers/`, `mixed-ppt-paired-atlas/`, `mixed-ppt-paired-qubit/`, `mixed-ppt-sharp-gap/`, `mixed-bell-thresholds/`, `mixed-two-core-atlas/`, `mixed-uniform-gap-13/`, `mixed-purity-bound/`, `mixed-purity-barrier/`, `mixed-small-purity/`, `mixed-purity-exponent/`) are now covered in the [standalone Lean 4.33.1 core backbone](lean/README.md) (synced through v1.39.0; the large rational, Bernstein, recursive-cover, and 14/15-site box-enumeration Python/FLINT certificate replays remain outside Lean). These supplements do not give an unrestricted higher mixed-copy formula.

[v1.29.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.29.0): the [five exact PPT chambers](mixed-ppt-five-chambers/) supplement proves the PPT optimum and PPT relative entropy for every `(D,b,b,d,d)` with `D >= b >= d^2`, `d >= 3`. Two new branches fill the former `D < b*d^2` gap in this regime. Exact symbolic rational verification; no new Lean claim and no separable formula is asserted.

[v1.30.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.30.0) removes the separation requirement for the [paired PPT atlas](mixed-ppt-paired-atlas/), reaching all `D >= b >= d >= 3`. [v1.31.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.31.0) covers the [qubit endpoint](mixed-ppt-paired-qubit/), completing the exact PPT optimum and PPT relative entropy on every ordered paired profile `(D,b,b,d,d)` with `D >= b >= d >= 2`.

[v1.32.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.32.0) proves the [sharp uniform five-factor PPT/SEP gap](mixed-ppt-sharp-gap/): the ratio is at least 96/89 for every non-all-qubit dimension profile, with equality only at the dimension multiset `(3, 3, 2, 2, 2)`. These supplements use exact symbolic rational certificates; no new Lean claim or unrestricted separable formula.

[v1.33.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.33.0) proves [exact Bell thresholds](mixed-bell-thresholds/) for heterogeneous Werner products, the antisymmetric chamber below saturation, and the sharp six-factor PPT/SEP ratio 27/25.
[v1.34.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.34.0) computes [every two-nonqubit PPT profile](mixed-two-core-atlas/) at arbitrary maximally entangled ancillary rank.
[v1.35.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.35.0) proves the [sharp heterogeneous gap through thirteen](mixed-uniform-gap-13/), with equality only at two qutrits padded by qubit singlets. The bounds also allow any length at least six with at most thirteen nonqubit sites. These are mathematical supplements, not Lean updates or unrestricted separable formulas.

[v1.36.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.36.0) proves [dimension-sensitive purity and cost bounds](mixed-purity-bound/) for heterogeneous antisymmetric products, and a strict gap at arbitrary length when all nonqubit dimensions are at least eleven or the profile is qutrit-rich. See the [qutrit notation erratum](mixed-purity-bound/ERRATUM.md).
[v1.37.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.37.0), the [full two-copy PPT barrier](mixed-purity-barrier/), proves that its optimal uniform purity exponent is 3/4 and extends the sharp gap through fourteen nonqubit sites. [v1.38.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.38.0), the [small-dimension supplement](mixed-small-purity/), improves cost bounds at local dimensions 4–6, matches the relaxation exponents at 4 and 5, and advances the exact heterogeneous floor through fifteen. Both release archives and their exact replays were checked. See the Lean project for its scope; the large exact certificate replays and the general exact cost are not claimed as Lean results.
[v1.39.0](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.39.0), the [finite-dimensional purity exponent](mixed-purity-exponent/), completes the exact asymptotic calculation for the full two-copy, parity-preserving PPT purity relaxation in all dimensions. The heterogeneous finite-length bounds match to an absolute factor of four, with geometric relative saturation on repetitions. This sharpens LOCC cost lower bounds for each finite dimension at least six; the exact physical cost still remains open.


## Higher powers: sharp dimension-free bounds and exact large-dimension formulas

| Power | Sharp dimension-free overlap | Exact maximum-output norm for all sufficiently large d |
| --- | --- | --- |
| 11 | 1/64 | 32/[d^5(d−1)^6] |
| 13 | 1/128 | 64/[d^6(d−1)^7] |
| 14 | 1/128 | 128/[d^7(d−1)^7] |
| 15 | 1/256 | 128/[d^7(d−1)^8] |
| 16 | 1/256 | 256/[d^8(d−1)^8] |
| 17 | 1/512 | 256/[d^8(d−1)^9] |
| 18 | 1/512 | 512/[d^9(d−1)^9] |

The overlap bounds hold in every dimension and are approached as d tends to infinity. The corresponding finite-dimensional norm formulas need not follow from those overlap bounds alone. The paired formula is not claimed for all copy counts or at unverified finite dimensions.

Independent rational witnesses additionally cover (11 copies, d=4), (11 copies, d=5), (13 copies, d=4), (13 copies, d=5), (13 copies, d=6), (14 copies, d=4), (14 copies, d=5).

A full-rank strict certificate classifies all optimizers up to phases, including the orthogonal singleton for odd powers, and gives a global quadratic stability bound at each certified dimension. At twelve copies this classification holds for every d ≥ 4. See the [CI workflow](../../.github/workflows/werner-holevo-three-copy-all-dimensions.yml) for exact replay of points, continuous charts, and structural limits.

To replay the odd-power witnesses locally, use NumPy, python-flint, a C++17 compiler, and GMP:

```sh
python3 unpack_odd_witnesses.py
g++ -O3 -std=c++17 wh_stream_probe.cpp -lgmpxx -lgmp -o wh_stream_probe
g++ -O3 -std=c++17 wh_stream_lift.cpp -lgmpxx -lgmp -o wh_stream_lift
python3 verify_stream_odd.py 13 --rank certificate13-0-twirl-structural.json.gz
python3 verify_stream_odd.py 15 --rank certificate15-0-twirl-structural.json.gz
```

Three-bundle replay uses exact integers and rationals, including the positivity tests. The wider arbitrary-copy optimization problem is not resolved.

The one-site inequality propagates the paired value from any odd power to the next even power. At sixteen copies it also transfers the Bell-pair rigidity result. A separate theorem computes the exact distributed concurrence of graph states supported on unions of trees and cycles.

Further exact finite certificates: (11 copies, d=6), (11 copies, d=7), (11 copies, d=8), (11 copies, d=9), (11 copies, d=10), (13 copies, d=7), (14 copies, d=6), (14 copies, d=7).

An independent endpoint replay for sixteen copies uses an extra local marginal constraint for diagonal optimizers.

The seventeenth-power certificate uses scalar constraints derived from stationarity of an optimizing pair in each swap sector. The odd-to-even transfer gives the eighteenth power. Exact rational verification is separate from the existing Lean core; no higher-power Lean claim is made.

The new replay is:

```sh
python3 unpack_stationary_witnesses.py
WHVERIFY_WORKERS=4 python3 verify_stream_odd_stationary.py 17 certificate17-0-twirl-stationary-structural.json.gz --rank
```

The stationary replay checks the raw rational coefficient equations, exact equality
directions, rank, and strict Gram positivity. The archive also adds exact finite
cases for power 11 at d=11,12,13,14 and for powers 13 and 14 at d=8.

## All-copy structured bounds and a relaxation obstruction

The paired finite-dimensional upper holds for every copy count for
two inputs from a common copying-tree isometry. In particular,
even weighted graph states of rank width one over their finite
field have a sharp Bell-pair bound. This does not establish the
unrestricted arbitrary-copy conjecture.

No power n≥2 in d≥3 has an entrywise-nonnegative range projector
in any product basis. This obstruction does not assume paired optimality.

The ordinary two-replica MacWilliams/shadow relaxation is solved
explicitly for even n and local dimension d≥n−1. Its false
all-antisymmetric mass tends to 1/2 at each fixed n. These are
formal feasible enumerators, not quantum states.

The accompanying exact checks use only Python, except that the
rational copying-tree and clone-word checks also use NumPy.

### One structured tester is sufficient

A copied pair can now be removed from a *single* tester with exact
loss at most β. The other tester is arbitrary. Recursive copied-pair
testers obey the paired all-copy bound and its equality classification
for d≥3. In particular the bound covers graph states over every finite
field of rank width one, and more generally the weighted pendant-peelable
class (including coronas with arbitrary cores). The fixed-graph norm
has a sharp uniform deficit away from the paired graph class. Weighted
cycles also obey the all-copy bound by a two-step transfer spectrum.
The proved copied-support projection estimate quantifies what a
future structural result about arbitrary optimizers would need to supply.

The absolute-value comparison of the grouped matrix is strictly
loose at every n≥1 and d≥3, even after choosing the best product basis.
No arbitrary-input, arbitrary-copy norm formula or new Lean claim.

### Entanglement-profile exclusion
Every absolutely maximally entangled input, without any stabilizer
assumption, is strictly below the paired product overlap against an
arbitrary second input, for all d,n ≥ 3. A support-flag inequality
handles the remaining qutrit parameter, without asserting its existence.
One tester with a suitable even-cut Schmidt profile obeys the paired
upper bound; all weighted finite-field graph testers obey it in an
explicit large-d range, with equality only for the paired graph shapes.
This does not resolve the arbitrary-input problem.

Version 1.18.0 independently replays the nineteenth-power exact endpoint,
with 6,578 orbit identities modulo 2,297 equality directions and rank
4,280 in the quotient. Odd-to-even transfer gives the twentieth-power
result. Both sharp dimension-free overlaps are 1/1024; the norm
formulas are proved for sufficiently large local dimension only.
The compact certificate reconstructs an exact rational correction on
a pinned full-rank minor before testing all strict Gram blocks.

For a weighted graph tester and arbitrary opponent, a diagonal-completion
rank r bounds the overlap by 2^(-n) [2(1-1/d)]^r. This is sharp with
equality classified by disjoint even complete components with factorable
weights. A conditional branch inequality also controls arbitrary testers
of bounded adaptive product-measurement depth, gives a vertex-cover bound
with equality classified, and applies in particular to every weighted
bipartite graph tester. In the uniform independent edge-weight ensemble,
the fraction of graphs reaching the paired overlap is exponentially small
uniformly for all prime powers d >= 3. Unlike unsigned graph weight counts (Miller et al.,
arXiv:2207.07665), the proof controls every graph-basis character.

The independent [exact ququart antisymmetric LOCC cost](../antisymmetric-ququart-exact-cost/) proves the physical purity exponent $1/2$ at local dimension four and cost exactly one ebit. This differs from the two-copy PPT relaxation exponent $7/12$ above. Higher-dimensional exact LOCC cost remains open.
