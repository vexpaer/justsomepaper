# Lean formalization — verified partial scope

Latest confirmed successful checkpoint: [CI run 47640690810](https://github.com/vexpaer/justsomepaper/actions/runs/47640690810), commit [ad5d558](https://github.com/vexpaer/justsomepaper/commit/ad5d55814da8b305be3386a9b9f3f1e46adb1652).

At that checkpoint, 134 theorem declarations were audited successfully, without sorry, admit or custom axioms.

## Verified scope

- Scalar and finite complex matrix phase tests, PSD bounds, compression and trace inequalities.
- Filtered and paired Schmidt-coordinate bounds at ranks one, two and three; general-rank r/2 bounds.
- Unnormalized paired bounds, including zero-overlap operators.
- Arbitrary local isometric compression and rank-three transfer given local Schmidt coordinates.
- Rank-three saturation scalar conditions, trace equality, defect partition and two-coordinate support conditions.
- Werner–Holevo qutrit trace witness.

## Work in progress

The development source contains 146 audit targets, including the rank-sized matrix Schmidt decomposition, grouped tester reduction and additional saturation support lemmas. See [development CI](https://github.com/vexpaer/justsomepaper/actions/runs/47641769266) for its build status. The last confirmed successful checkpoint is linked above; the larger target count is not a verified count.

Remaining: finish and validate the arbitrary grouped-tester reduction, complete all rank and symmetry cases and the sharpness transfer, and prove the full local-unitary Werner–Holevo rigidity classification. The full paper is not yet end-to-end Lean verified.

Run `lake build` and `lake env lean Audit.lean`.
