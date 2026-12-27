import AntisymExactCost.RatBasic
import AntisymExactCost.HodgeCliffordQuquart
import AntisymExactCost.SignedGramTheorem
import AntisymExactCost.FiveAndAllDimensions
import AntisymExactCost.StrongConverseAndLimit
import AntisymExactCost.MinimumCostLocus
import AntisymExactCost.MixedWernerEndpoint
import AntisymExactCost.CoherentTypeCorrection
import AntisymExactCost.TwoIsotropicAdditivity
import AntisymExactCost.SymmetryThresholdCost
import AntisymExactCost.IsotropicExponentialConverse
import AntisymExactCost.OrthogonalTwirlConverse
import AntisymExactCost.EndToEndMatrixBridges

/-!
# Exact Antisymmetric Entanglement Cost, Threshold Extraction & Exponential Strong Converses (v1.0.0–v1.10.0)

Standalone, zero-Mathlib Lean 4.33.1 formalization of the eleven-part paper series in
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
* `AntisymExactCost.MinimumCostLocus`: v1.4.0 (`minimum-cost-locus/`) stability constants
  `C_d`, kernel-verified `81`-entry `d = 3` compressed swap `(I + Swap)/4`, quantitative
  Hodge stability (`d = 4`), Haar deficit elimination (`d = 5`), symbolic all-`d ≥ 6`
  transport minimum and `6 R / c_d ≤ 8 d`, universal `d ≥ 5` skew-SVD overlap, tilted
  test completing-the-square & `D² / (4 C)` optimization, and `d = 4` Hodge scope example.
* `AntisymExactCost.MixedWernerEndpoint`: v1.5.0 (`mixed-werner-endpoint/`) exact plateau
  radius `r_d = 1 / (32 (C_d + 1))`, radical & Young quartic plateau assembly (Theorem 1),
  standalone `B_{1/3}` purity bound and sharpness, two-site obstruction `rs = 1 / (d + 1)`
  establishing optimal `Θ(1/d)` dimensional order, spectral test domination orientation,
  and complex interpolation exponents `1/(2q) = (1 - θ)/2 + θ/4`.
* `AntisymExactCost.CoherentTypeCorrection`: v1.6.0 (`coherent-type-correction/`) pure-block
  variational rate & subadditive entropy, convex-hull affine closure, exact unimodal
  one-step total-variation identity, `ℤ³` shift telescoping, correlated 4-site seed moments,
  Werner endpoint slope sandwich & tangent nonadditivity criterion, polar-block AM–GM
  contraction, one-site isotropic seed fidelity `F = 4(d-1)/d²`, and strict slope gap.
* `AntisymExactCost.TwoIsotropicAdditivity`: v1.7.0 (`two-isotropic-additivity/`) two-factor
  polar-block AM–GM bound, `ℓ²` and weighted marginal affine minorants, full finite
  rearrangement inequality on `Fin n` for all `n`, exact `(3, 4, 5)` rotation gap
  `288(λ_i - λ_j)²/625`, diagonal conditional fidelity identity, Theorem 1 formation
  additivity assembly, and sharp two-factor tracial log-Sobolev tensorization.
* `AntisymExactCost.SymmetryThresholdCost`: v1.8.0 (`symmetry-threshold-cost/`) isotropic
  and Werner compressed-branch concurrence bounds, convexity chord & completeness summation,
  exact two-plane attainment, symbolic all-`d ≥ 2` separability threshold constants &
  `(d + 1) / (3 (d - 1))` ratio, and fixed-copy leading formation coefficients.
* `AntisymExactCost.IsotropicExponentialConverse`: v1.9.0 (`isotropic-exponential-strong-converse/`)
  supporting-line defect & unnormalized intercept, exact scalar Dirichlet-form comparison
  (`q = 2, 4, 6, 8`), hypercontractive derivative cancellation, Schmidt-number test witness
  and strict negative exponent, hyperbolic stationary point, and Bell-diagonal range.
* `AntisymExactCost.OrthogonalTwirlConverse`: v1.10.0 (`orthogonal-twirl-strong-converse/`)
  interior-replacement simplex positivity, exponent-change curve identities & Cauchy-strip
  derivative bound without positivity, universal rate-exponent theorem for all `margin > 0`
  and `M > 0`, and two-qubit strong-superadditivity linear witness assembly.
* `AntisymExactCost.EndToEndMatrixBridges`: end-to-end matrix-level and Hilbert-space
  bridges closing the general-dimension gap: complex `CMat K m n` algebra & trace
  cyclicity, block expansion & phased `±i` superposition bound (matrix-level Eq. (3)),
  general-dimension prefix capacity attainment (all `k, l : Nat`) & 2D Abel summation
  by parts yielding `signed_gram_theorem_v100_end_to_end`, arbitrary-dimension Clifford
  4-letter trace identity (`clifford_trace_four`, `clifford_boundary_channel_gram`), and
  the ququart 6-wedge uniform-mixture & convex-roof exact formation-cost bridge
  (`stdWedge_reduced_purity_exact`, `ququart_convex_roof_exact_cost`).
-/
