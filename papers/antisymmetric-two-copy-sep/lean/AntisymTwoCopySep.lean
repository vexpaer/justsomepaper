import AntisymTwoCopySep.RatBasic
import AntisymTwoCopySep.PolarizedMinors
import AntisymTwoCopySep.ConverseBounds
import AntisymTwoCopySep.ExplicitProtocols
import AntisymTwoCopySep.AllPureTargets
import AntisymTwoCopySep.EndToEndBridges

/-!
# Exact Two-Copy Separable Distillation of Antisymmetric States

Umbrella module re-exporting all six standalone pure Lean 4.33.1 modules for
*"Exact Two-Copy Separable Distillation of Antisymmetric States"* (Ximing Wang, December 2026):

- `AntisymTwoCopySep.RatBasic`: Pure Lean 4 ordered-field arithmetic, exact `Q`, finite sums,
  and Cauchy–Schwarz.
- `AntisymTwoCopySep.PolarizedMinors`: Polarized `2 × 2` minors, traceless `3 × 3` adjugate /
  exterior-block identities, Lemma 1 (`l:resource`), and Lemma 2 (`l:codes`).
- `AntisymTwoCopySep.ConverseBounds`: Branch charge & global budget (eqs. (5)–(7)), exact
  rank-2 converse (eqs. (1) and (13)), maximally entangled rank 3–4 converse, supporting-line
  expected-entropy yield converse (eq. (14)) & strict superadditivity for all `d, e ≥ 3`,
  `d = 2, e ≥ 3` yield converse, and one-way LOCC monogamy Proposition.
- `AntisymTwoCopySep.ExplicitProtocols`: Covariant failure-map sector expectations (eqs. (11)
  and (15)), all three branches of unequal-dimension rank-2 achievability, Bell-pair `(3,4)`
  and `(3,5)` attainment, rank-3 achievability (eq. (12)), and qutrit optimal two-rank
  instrument `(3 + L₃)/4`.
- `AntisymTwoCopySep.AllPureTargets`: Arbitrary pure rank-3/4 targets at equal input dimensions
  (Section 7, Theorem 4 `t:allpure`, eqs. (16)–(18)), reciprocal-pair AM–GM (eq. (17)),
  Fourier–Motzkin equivalence, explicit instrument feasibility, and uniform rank-3/4 recovery.
- `AntisymTwoCopySep.EndToEndBridges`: Concrete `d × e` matrix Frobenius/Gram traces and
  Eq. (4) swap-overlap identity, diagonal-basis swap lower bound, finite Kraus-instrument
  Eqs. (5)–(7) charge-budget bridge, concrete `4 × 4` anti-diagonal involution `J4` and
  Schmidt-weighted Eq. (17) AM–GM trace bound, Theorem 4 convex extreme-point realization,
  Eqs. (9)/(10)/(12) protocol virtual coordinates, Eq. (15) unequal-dimension four-sector
  Werner-twirl positivity, `d = 2, e ≥ 3` leaf-grouping yield bridge, concrete one-way LOCC
  indicator monogamy, and master end-to-end integration theorems.
-/
