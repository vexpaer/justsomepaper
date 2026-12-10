import AntisymExactCost.RatBasic
import AntisymExactCost.HodgeCliffordQuquart
import AntisymExactCost.SignedGramTheorem
import AntisymExactCost.FiveAndAllDimensions
import AntisymExactCost.StrongConverseAndLimit

/-!
# Exact Antisymmetric Entanglement Cost & Strong-Converse Irreversibility (v1.0.0–v1.3.0)

Standalone, zero-Mathlib Lean 4.33.1 formalization of the four-part paper series in
`papers/antisymmetric-ququart-exact-cost/`:

* `AntisymExactCost.RatBasic`: self-contained `OrderedField`, `Q`, `fsum`, Cauchy–Schwarz,
  and `Lean.Grind.CommRing` bridge.
* `AntisymExactCost.HodgeCliffordQuquart`: explicit Hodge-real `4 × 4` basis `V_0..V_5`,
  chiral Clifford relations (`36` pairs each), all `1,296` Hilbert–Schmidt Gram tensor
  entries (kernel-verified by `decide`, zero `native_decide`), and `n`-fold `2⁻ⁿ` purity.
* `AntisymExactCost.SignedGramTheorem`: v1.0.0 Theorem 1 (Signed Gram Theorem),
  deficit AM–GM minimization, group-of-2 assembly, rectangular odd-diagonal prefix cap
  and adjacent involution attainment, and §3 Polarized Werner–Holevo channels `Φ_{x,d}`.
* `AntisymExactCost.FiveAndAllDimensions`: v1.1.0 (`five-dimensional/`) signed
  strengthening in `d = 4`, exact `d = 5` 1-ebit cost for arbitrary companions,
  finite-copy thresholds `d = 6..9`; and v1.2.0 (`all-dimensions/`) rank-sensitive
  swap bound (`κ = 2/5, 8/15`), all-dimensional (`d ≥ 6`) self-complementary exact
  1-ebit cost, arbitrary-companion `6 ≤ d ≤ 17` certificate, and mixed-dimensional
  product induction.
* `AntisymExactCost.StrongConverseAndLimit`: v1.3.0 (`strong-converse/`) Schmidt-truncation
  Cauchy–Schwarz bound, partial-transpose trace norm `1 + 2/d`, strict LOCC threshold
  separation (`d ≥ 3`), two-copy local Bell-pair overlap `β_d = (d-1)/(2d)`, floor-rate
  superadditivity, and large-dimension limit `lim_{d→∞} 1/β_d = 2`.
-/
