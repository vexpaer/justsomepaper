# Priority and scope check

Checked 2026-12-09. This is a provisional mathematical priority
judgment; there is no formal Lean or external review claim.

- [Werner and Holevo (2002)](https://arxiv.org/abs/quant-ph/0203003)
  give the canonical output purity multiplicativity counterexample.
  Their two-copy maximally entangled input supplies the paired
  component of the present lower bound. Neither that construction
  nor the failure of single-letter multiplicativity is new here.
- [Montanaro (2013)](https://arxiv.org/abs/1112.5271), Section 1.1,
  discusses the paired antisymmetric example and why higher tensor
  powers need separate analysis. Bounds on weak multiplicativity
  for random channels are different from the exact third tensor
  power of this fixed channel.
- [Exact tensor powers of the qutrit determinant and the
  Werner–Holevo output operator norm](https://github.com/vexpaer/justsomepaper/tree/main/papers/qutrit-werner-holevo-all-tensor-powers)
  is a prior all-copy result at d=3; the overlap value at d=3 is
  not a new formula. At d=2 each local projector is a singlet.
  [Sharp tensor amplification through local rank three](https://github.com/vexpaer/justsomepaper/tree/main/papers/sharp-separable-amplification-rank-three)
  controls a distinct restricted amplification problem and does
  not give the all-d third power.
- Work on [polarized Werner–Holevo channels](https://qiqc-op.com/problem/op_ad05396ff490713c/)
  concerns exponents 1<p<2, not the maximum operator norm here.
  The three-copy NPT-distillability literature tests a different
  Werner operator against Schmidt-rank-two witnesses; here the
  input is the completely antisymmetric projector and the
  overlap optimization is over product tests across the bundles.

Searches combining the channel's name with *third tensor power*,
*three copies*, *maximum output operator norm*, *antisymmetric
product overlap*, and the characteristic formulas did not locate
the same all-dimension third-power upper bound. The certificate is
a rational identity in the dimension parameter, not a finite list
of numerical optima. No all-copy claim is made for d>3.

Version 1.1.0 also proves the exact fourth power for all d, using
Takagi factorization to impose full bosonic support on the extension.
The four-copy Werner endpoint undistillability problem uses a different
operator and Schmidt-rank-two test; it is not solved here. Targeted
searches did not find the all-dimension fourth-power norm formula.

Version 1.2.0 determines the fifth power in all dimensions. Targeted
searches used *fifth tensor power*, *five copies*, *output infinity norm*,
and *antisymmetric product overlap*. The sharp upper bound for d≥4
was not found in the sources searched. [Chitambar, George, Doolittle,
and Junge (2023), Section VII C](https://arxiv.org/abs/2109.11144)
derive a PPT relaxation for arbitrary copy count. Their PPT value is
an upper bound, not the sharper separable optimum proved in this
version. [Rungta et al. (2001)](https://arxiv.org/abs/quant-ph/0102040)
establish the closely related universal state inversion formalism,
not the present fifth-power maximum. The new result is not a solution
to either general tensor-power multiplicativity or NPT distillability.

Version 1.3.0 adds the sixth power in all dimensions. Searches for
*sixth tensor power* and *six copies* combined with the channel name,
*maximum output infinity norm*, and *antisymmetric product overlap*
did not find the same d≥4 sharp upper bound. The three-pair lower
bound follows directly from the original two-copy construction; the
new result is the matching upper bound. The proof does not infer
tensorization of the upper bound beyond six copies.

Version 1.4.0 proves the exact eighth power. The matching upper
bound for d≥4 was not located in the published sources, preprints,
or source repositories searched. The sixth- and eighth-power
results also bound distributed concurrence. [Eltschka and Siewert
(2020)](https://arxiv.org/abs/1908.04220) study maxima of the single
highest correlation sector, not the alternating purity sum
optimized here. The eighth-power result does not imply or include
the seventh power for d≥4.

The network-state bound is an application of [Renou et al.'s quantum
Finner inequality, Theorem 2 (2019)](https://arxiv.org/abs/1901.08287).
The Finner inequality itself is prior work, and the resulting network
bound does not extend to arbitrary testers.

Version 1.5.0 determines the sharp dimension-free seventh-power
product-overlap bound, the exact limit as dimension increases, and
the exact finite-dimensional values at d=4 and d=5. The bounds
for every finite d are not claimed sharp. Searches for *seven copies*,
*seventh tensor power*, and the dimension limit of the antisymmetric
product overlap did not locate these same results in the checked
sources. The prior qutrit all-power result remains separate.

Version 1.6.0 proves the matching seventh-power upper bound for
all sufficiently large dimensions using exact polynomial compatibility
and an explicit positivity interval. The conservative threshold is
not a claim about the first dimension where the formula holds.

Version 1.7.0 sharpens the explicit seven-copy tail to d≥3,900 and
adds independently replayed finite dimensions. It also determines
the sharp dimension-free ten-copy product overlap. Searches combining
*tenth tensor power*, *ten copies*, *Werner–Holevo*, *antisymmetric
product overlap* and *maximum output norm* did not find the same
sharp dimension limit in the sources checked. The five-pair lower
bound itself follows from the 2002 construction. This version does
not claim the paired formula for general finite dimensions at ten
copies, a result for nine copies, or the regularized all-copy norm.

Version 1.8.0 closes the remaining seventh-power dimension gap
with exact rational positivity charts. It proves the sharp
nine-copy dimension-free overlap of 1/32. Searches combining
*ninth tensor power*, *nine copies*, the channel name and the
antisymmetric product overlap did not locate that dimension limit.
The polynomial continuation proves the exact paired formula for
all sufficiently large dimensions for the ninth and tenth powers.
This does not solve arbitrary finite dimensions for those powers
or regularized all-copy multiplicativity.

Version 1.9.0 closes the finite-dimension gaps for the ninth and
tenth powers. Together with the elementary first two powers and the
previous version's results, the exact scope is every local dimension
and every copy count through ten. No matching all-dimension ninth-
or tenth-copy upper formula was found in the literature and source
repositories checked. The claim is about a fixed canonical 2002
channel, not the regularized all-copy norm or distillability.

Version 1.10.0 extends the sharp dimension limits and eventual
paired formulas to eleven and twelve copies. Targeted searches for
the eleventh and twelfth tensor powers did not locate these sharp
upper bounds in the sources checked. The eleven-copy proof uses
orthogonal-plane averaging, and a local contraction identity
gives a structural continuation criterion valid at arbitrary
copy count when the strict endpoint and rank hypotheses are met.
The criterion does not assert those hypotheses for every copy count.

Version 1.11.0 verifies exact dimensional coverage at twelve copies
and proves the sharp dimension-free overlap 1/128 at fourteen copies,
with an exact paired formula in the large-dimension tail. Searches
for the twelfth and fourteenth powers, their paired formula, and
the relevant separable overlap did not find the corresponding upper
bounds in the literature surveyed. This is a provisional novelty
judgment and does not claim an exhaustive priority search. The
thirteenth power and arbitrary-copy formula remain open here.

Version 1.12.0 closes the previous large-dimension gap at thirteen copies. The complementary Alice transpose also gives the sharp fifteenth-copy limit and its eventual formula. It proves optimizer rigidity at any dimension admitting the stated full-rank strict witness. The older all-copy qutrit formula is not claimed as new. No unrestricted arbitrary-copy formula is inferred.

December 9 literature check: [Christandl–Schuch–Winter](https://arxiv.org/abs/0910.4151) give dimension-independent antisymmetric-state bounds and [Montanaro](https://arxiv.org/abs/1112.5271) discusses the higher-power channel problem. [Huber–Klep–Magron–Volčič](https://arxiv.org/abs/2108.08720) give permutation-algebra witnesses for multipartite Werner-state separability, not the exact two-tester tensor-power norms claimed here. [Denker–Imai–Gühne](https://arxiv.org/abs/2506.15609v2) study different geometric-entanglement optimizations over chiral symmetry sectors. Targeted searches for the thirteenth and fifteenth powers and Bell-pair optimizer rigidity did not identify a matching proof; this judgment is provisional.

Version 1.13.0 proves the sixteenth-power formula and rigidity for all sufficiently large dimensions by an odd-to-even transfer, and computes the exact all-copy graph-state subclass consisting of trees and cycles (not an unrestricted all-copy result).

Version 1.14.0 gives new exact seventeenth- and eighteenth-power bounds for the original Werner–Holevo channel. Targeted searches for these fixed powers did not find a matching result. Separate work on rank-two witnesses for NPT Werner-state distillability concerns a different optimization, not the product-vector operator norm here. The novelty assessment remains provisional.

Version 1.15.0 gives a common-copying-tree upper bound for every
copy count and a sharp rank-width-one graph-state bound at every
finite field size. The tensor norm multiplication step is the
known nonnegative-amplitude argument of Zhu, Chen and Hayashi
(arXiv:1002.2511); the new step is the odd operator-cap/positive
even-block decomposition. The polynomial-factorization proof rules out
nonnegative projector bases for every nontrivial power, rather than
attempting to apply nonnegative-tensor multiplicativity to the full range.
The single-channel observation in Chitambar et al. (arXiv:2109.11144)
does not address regrouped bases of arbitrary tensor powers. Rains' weight and shadow identities
(arXiv:quant-ph/9611001) are standard. Huber and Siewert
(arXiv:2506.21282) study a different, AME feasibility question;
their work does not supply the relaxation optimum here.
Priority assessment remains provisional. No all-input, all-copy
solution or Lean claim is made.

Version 1.16.0 gives analytic one-tester copied-pair extraction and
rigidity, and two exact character recurrences for weighted pendant
graphs. The basic stabilizer expansion and local complementation are
standard; the exact norm bound with the other tester arbitrary is the
specific new scope. The all-copy nonnegative-basis obstruction is
strengthened to every entrywise absolute-value comparison, separately
from any conjecture on the norm. Searches did not locate matching
results; priority remains provisional.

Version 1.17.0 credits Scott's necessary length bounds and the
Rains/Huber et al. shadow tests used for parameter reduction. The
new scope is strict exclusion of AME testers from the paired overlap,
not a claim on AME existence. The Weyl support-flag average bounds
the overlap against an arbitrary second tester. Literature searches
for this comparison and the graph-state upper bound found no matching
statement; mathematical priority remains provisional.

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

Version 1.21.0 adds the exact separable support for arbitrary unequal
triples and quadruples, the exact triple PPT relaxation, and complete
equality conditions. The mixed-dimension priority checks are in the
[triple](mixed-three/PRIORITY.md), [quadruple](mixed-four/PRIORITY.md),
and [rigidity](mixed-rigidity/PRIORITY.md) notes. The earlier same-dimension
transfer and the Bell-pair lower bound are credited to the prior work.
The additional result remains in the same project; no Lean or external
verification of the mixed-dimension notes is claimed.

Version 1.22.0 gives complete five- and six-factor results for three
equal middle dimensions, at every admissible finite dimension.
The [supplement's priority record](mixed-five-six/PRIORITY.md) distinguishes
these exact heterogeneous profiles from the prior homogeneous
theorems, and records that unrestricted additional middle dimensions
are still open. All optimizer claims in the supplement have exact
rational and analytic verification, not a new Lean claim.

The [heterogeneous PPT and separable supplement](mixed-ppt-heterogeneous/PRIORITY.md)
adds ten exact anisotropic separable certificates, an arbitrary-arity PPT scaling
law, three finite-dimensional PPT chambers, and a small-negativity tradeoff.
The priority record credits previous finite parity trial states, the twirled LP,
and the paired lower bounds. No general mixed five/six classification is claimed.

The [uniform qutrit-fourth-site supplement](mixed-fourth-qutrit/PRIORITY.md)
fills the entire residual set of middle dimensions when the fourth site
has dimension three. This is exact separate from the PPT formula; unrestricted
mixed five/six remains open outside the established profiles.

The [uniform fourth-dimension-four supplement](mixed-fourth-ququart/PRIORITY.md)
extends the same unequal-profile project beyond the qutrit slice, covering
all finite middle scales with fourth local dimension four. The PPT comparison
is separate. Unrestricted higher fourth dimensions remain open.

The [unequal optimizer rigidity note](mixed-unequal-optimizer-rigidity/PRIORITY.md)
classifies all maximizers on the already established dimension-three and
dimension-four fourth-site slices. It uses exact strict margins and a
rectangular amplitude obstruction absent from the equal-middle proof.

The [exact finite-dimensional purity exponent](mixed-purity-exponent/PRIORITY.md) completes the asymptotic-rate calculation for the original CSW two-copy PPT relaxation, including heterogeneous profiles. The priority audit credits the original finite calculations, earlier bounds and the exact d=4,5 branches. It neither claims an exact LOCC cost nor new Lean verification.
