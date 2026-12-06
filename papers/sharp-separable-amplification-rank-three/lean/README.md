# Lean formalization — verified partial scope

Latest confirmed successful checkpoint: [CI run 47641769266](https://github.com/vexpaer/justsomepaper/actions/runs/47641769266), commit [5a2a68a](https://github.com/vexpaer/justsomepaper/commit/5a2a68aa0b560d9187fe3c64cf223488dc4dd6fc).

At that checkpoint, 146 theorem declarations were audited successfully, without sorry, admit or custom axioms.

## Verified scope

- Scalar and finite complex matrix phase tests, PSD bounds, compression and trace inequalities.
- Filtered and paired Schmidt-coordinate bounds at ranks one, two and three; general-rank r/2 bounds.
- Unnormalized paired bounds, including zero-overlap operators.
- Rank-sized matrix Schmidt decomposition and arbitrary grouped tester reduction, including rank-three and general-rank estimates.
- Rank-three saturation scalar conditions, trace equality, defect partition and two-coordinate support conditions.
- Werner–Holevo qutrit trace witness.

## Current development

Main contains 183 audit targets, including `groupedMinimumRankBound`, the complete grouped-tester upper-bound statement. [Main CI](https://github.com/vexpaer/justsomepaper/actions/runs/47648128345) must pass before these additional targets can be described as verified.

The separate [rigidity development branch](https://github.com/vexpaer/justsomepaper/tree/sharp-separable-rigidity-dev/papers/sharp-separable-amplification-rank-three/lean) contains 192 audit targets and an implementation of the saturated Werner–Holevo block-form theorem, with orthonormal bases of the three projection ranges. Its [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47648419756) is separate from main. These additional targets are not yet certified.

Remaining: validate the complete rigidity chain, connect it to arbitrary grouped-tester equality, and complete the sharpness transfer and the explicit maximum-product-overlap formulation. The full paper is not yet end-to-end Lean verified.

Run `lake build` and `lake env lean Audit.lean`.
