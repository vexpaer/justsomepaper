import IsotropicZeroErrorSchmidt.RatBasic
import IsotropicZeroErrorSchmidt.SizeTiltedTransport
import IsotropicZeroErrorSchmidt.FullAndLowRankThresholds
import IsotropicZeroErrorSchmidt.TwoQubitClassification
import IsotropicZeroErrorSchmidt.ThreeCopySeparation
import IsotropicZeroErrorSchmidt.HigherCopyPowers

/-!
# Isotropic Zero-Error Entanglement Cost & Finite Schmidt-Number Thresholds (Lean 4)

Standalone zero-Mathlib Lean 4.33.1 formalization of the exact algebraic,
combinatorial, spectral-SOS, and rational-certificate backbone of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.0.0) by Ximing Wang (`papers/isotropic-zero-error-schmidt/`).

## Module Map
- `IsotropicZeroErrorSchmidt.RatBasic`: Ordered field axioms, finite sums `fsum`,
  exact rational field `Q`, and `Lean.Grind.CommRing` bridge.
- `IsotropicZeroErrorSchmidt.SizeTiltedTransport`: **Theorems 2, 3 & Corollary 4** (§2).
- `IsotropicZeroErrorSchmidt.FullAndLowRankThresholds`: **Theorems 5, 6, 7** (§§3–5).
- `IsotropicZeroErrorSchmidt.TwoQubitClassification`: **Theorem 1** (§§1 & 6).
- `IsotropicZeroErrorSchmidt.ThreeCopySeparation`: **Theorem 8** (§8).
- `IsotropicZeroErrorSchmidt.HigherCopyPowers`: **Theorems 9, 10, 11** (§§9–11).
-/
