import FlaggedPOVM.RatBasic
import FlaggedPOVM.OperatorModel
import FlaggedPOVM.PooledRepair
import FlaggedPOVM.FlaggedLower
import FlaggedPOVM.BalancedCost
import FlaggedPOVM.GaussianAlgebra

/-!
# Flagged POVM Quarter Threshold & Native `1/15` Guarantee — Lean 4 Formalization

Root module for the pure Lean 4.33.1 formalization (zero Mathlib, zero external dependencies,
standard axioms only) of `papers/flagged-povm-quarter-threshold/`:

- `FlaggedPOVM.RatBasic`: Ordered field typeclass `OrderedField K`, exact rational field `Q`,
  canonical `ofNat`/`ofInt` embeddings, and finite-sum algebra.
- `FlaggedPOVM.OperatorModel`: Finite-dimensional Hermitian operator space, POVMs, trace-weighted
  white-noise depolarization, projective-simulation closure, elementary `1/d` native protocol
  (`d ≤ 15`), and the state-discrimination consequence.
- `FlaggedPOVM.PooledRepair`: Complete proof of Lemma 1 (`lem:repair`, `native-lower.tex` §2).
- `FlaggedPOVM.FlaggedLower`: Complete proof of `paper.tex` §2 lumped (`f ≥ 4m`) and separate
  (`f ≥ 6m`) flagged visibility calibration `v = f / (4f + 3m)` and its `1/4` limit.
- `FlaggedPOVM.BalancedCost`: Complete proof of `native-lower.tex` §3–§4: MSS admissibility,
  analytic bound `1 / ((1 + 4^{1/3})³ - 2)`, exact convexity and second-order rounding bound
  `2(L - 1)k / d²`, pure kernel-verified 2,977-case certificate for `16 ≤ d < 50`, tail bound
  `11672881 / 781250 < 15` for all `d ≥ 50`, and asymptotic bound `17500 / 259863`.
- `FlaggedPOVM.GaussianAlgebra`: Deterministic algebraic core of `paper.tex` §3–§4: exact
  concavity/Jensen tangent at `c = 1`, expected signal/leakage identities, and the
  `m = ⌊√D⌋` reduction to `limsup_D u_D ≤ 1/4`.
-/
