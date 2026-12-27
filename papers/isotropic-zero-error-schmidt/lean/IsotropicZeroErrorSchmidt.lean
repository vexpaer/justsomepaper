import IsotropicZeroErrorSchmidt.RatBasic
import IsotropicZeroErrorSchmidt.SizeTiltedTransport
import IsotropicZeroErrorSchmidt.FullAndLowRankThresholds
import IsotropicZeroErrorSchmidt.TwoQubitClassification
import IsotropicZeroErrorSchmidt.ThreeCopySeparation
import IsotropicZeroErrorSchmidt.HigherCopyPowers
import IsotropicZeroErrorSchmidt.CorrelatedDephasing
import IsotropicZeroErrorSchmidt.CoherenceSpectral
import IsotropicZeroErrorSchmidt.ProjectorNearFree
import IsotropicZeroErrorSchmidt.TwoQutritStaircase
import IsotropicZeroErrorSchmidt.FinitePPTDilution
import IsotropicZeroErrorSchmidt.ThreeQuarterParity
import IsotropicZeroErrorSchmidt.HeterogeneousRankSix
import IsotropicZeroErrorSchmidt.PenultimateThreshold
import IsotropicZeroErrorSchmidt.GeneralRankSix
import IsotropicZeroErrorSchmidt.RankFiveAll
import IsotropicZeroErrorSchmidt.RankSixSevenAll
import IsotropicZeroErrorSchmidt.OddRankSaturation

/-!
# Isotropic Zero-Error Entanglement Cost & Finite Schmidt-Number Thresholds (Lean 4)

Standalone zero-Mathlib Lean 4.33.1 formalization of the full end-to-end algebraic,
combinatorial, spectral-SOS, semidefinite, Krawtchouk, and rational-certificate proofs of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.10.0) by Ximing Wang (`papers/isotropic-zero-error-schmidt/`).

## Module Map
- `IsotropicZeroErrorSchmidt.RatBasic`: Ordered field axioms, finite sums `fsum`,
  exact rational field `Q`, and `Lean.Grind.CommRing` bridge.
- `IsotropicZeroErrorSchmidt.SizeTiltedTransport`: **Theorems 2, 3 & Corollary 4** (§2).
- `IsotropicZeroErrorSchmidt.FullAndLowRankThresholds`: **Theorems 5, 6, 7** (§§3–5).
- `IsotropicZeroErrorSchmidt.TwoQubitClassification`: **Theorem 1** (§§1 & 6).
- `IsotropicZeroErrorSchmidt.ThreeCopySeparation`: **Theorem 8** (§8).
- `IsotropicZeroErrorSchmidt.HigherCopyPowers`: **Theorems 9, 10, 11** (§§9–11).
- `IsotropicZeroErrorSchmidt.CorrelatedDephasing`: **Theorem 12** (§3 / correlated dephasing).
- `IsotropicZeroErrorSchmidt.CoherenceSpectral`: **Theorem 13** (§4 / coherence spectral bounds).
- `IsotropicZeroErrorSchmidt.ProjectorNearFree`: **Theorem 14** (§5 / projector near-free separation).
- `IsotropicZeroErrorSchmidt.TwoQutritStaircase`: **Theorem 15** (§6 / two-qutrit staircase).
- `IsotropicZeroErrorSchmidt.FinitePPTDilution`: **Theorems 16, 17** (§16 / finite PPT dilution & asymmetric separation).
- `IsotropicZeroErrorSchmidt.ThreeQuarterParity`: **Theorem `thm:threequarters`** (v2.5.0 / three-quarter parity threshold, rigid Schmidt spectrum, concrete diagonal seeds, weight matching, and 13-digit rational brackets).
- `IsotropicZeroErrorSchmidt.HeterogeneousRankSix`: **Heterogeneous `n = 3` classification & Theorem `thm:two-equal-three`** (v2.6.0 / unequal-slope parity sharpness, 6-edge distribution, critical slope bracket, split-weight witness, 5 exact `𝔽₂³` diagonal seeds, and exact parameter matching).
- `IsotropicZeroErrorSchmidt.PenultimateThreshold`: **Theorem `thm:penultimate` & `isotropic_v260_end_to_end_master`** (v2.6.0 / fixed deficiency-two threshold `F_{D-2, n}` to all algebraic orders, Krawtchouk localized kernel, deficit decomposition, last-sector absorption, two-sided gap extraction, and kernel-verified rational boxes for `n = 4, 5, 6, 8`).
- `IsotropicZeroErrorSchmidt.GeneralRankSix`: **Theorem `thm:rank6-general`** (v2.7.0 / arbitrary three-factor rank-six threshold, 18-vertex outer moment polytope, full-dimensionality, elimination of the 6 half-integral extra vertices for product odds, 7-coordinate weighted Cauchy–Schwarz converse & attaining ensemble, explicit 3-phase scalar evaluation on `t = (x, y, y)`, and 6 kernel-verified asymmetric rational ray certificates).
- `IsotropicZeroErrorSchmidt.RankFiveAll`: **Theorem `thm:rank-five-all`, Theorem `thm:rank-five-three`, unrestricted three-copy quantum brackets (`k = 3, 5`), & `isotropic_v280_end_to_end_master`** (v2.8.0 / all-length factor-width-five parity cutoff, exact 5-word `(2, 3)` characteristic eigenvalue, barycentric triangle decomposition, 5-word seed profiles, closed-form `n ≥ 200` Taylor & replay bounds, exact `n = 3` 8-equation system & rational enclosure, enhanced rank-3 moment envelope, `A_3(Q) ≥ 3 - 2 z²`, and kernel-verified rational quantum upper/lower brackets).
- `IsotropicZeroErrorSchmidt.RankSixSevenAll`: **Theorem `thm:rank-six-all` & Theorem `thm:rank-seven-all`** (v2.9.0 / all-length rank-six cutoff and factor-width-seven cutoff at every length, Walsh parity-total identities, descending-ratio tail bound, `n = 4` monotone witnesses, exact 15×15 full-mask inverse & local heterogeneous neighborhood verification, `coh6` `n = 4` certificate, and `rank7` `(3, 4)` seed templates & `n ≥ 55` Taylor/replay bounds).
- `IsotropicZeroErrorSchmidt.OddRankSaturation`: **Theorem `thm:odd-saturation` & `isotropic_v2100_end_to_end_master`** (v2.10.0 / Bell-bound saturation at fixed odd ranks `k = 3, 5, 7`, residual parity-split mixture algebra, `n ≥ 10` rank-3 analytic slack, full-mask affine span sign-reversal lemma, strict quantum advantage Walsh witness separation & implicit-function slope positivity, kernel-verified `n = 5..9` rank-3 certificates, direct `ℚ(√3)` Pauli expansion of 64-word rank-5 and 256-word rank-7 zero-full-weight projectors, and uniform `k = 5 (N = 100)` / `k = 7 (N = 3000)` `exp` & descending-ratio certificates).
-/
