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

/-!
# Isotropic Zero-Error Entanglement Cost & Finite Schmidt-Number Thresholds (Lean 4)

Standalone zero-Mathlib Lean 4.33.1 formalization of the full end-to-end algebraic,
combinatorial, spectral-SOS, semidefinite, and rational-certificate proofs of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.4.0) by Ximing Wang (`papers/isotropic-zero-error-schmidt/`).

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
-/
