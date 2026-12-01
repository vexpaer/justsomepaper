# Lean completion status

Target: all finite N ≥ 2, actual real ordered coordinates with the alternating reciprocal force, existence, uniqueness and reflection symmetry. Conjecture 4.6 remains partial.

## Verified baseline

[Run 46687470212](https://github.com/vexpaer/justsomepaper/actions/runs/46687470212), commit `f41badc4761a122cb355a5a13dc5eb18c0a933b7`: both Lean build jobs passed. Twelve audited real-model declarations use only `propext`, `Classical.choice`, `Quot.sound`. In particular:
- concrete reflection covariance and symmetry from uniqueness;
- explicit adjacent-gap logarithmic collision barrier in row form;
- directional derivative of the actual log energy and stationarity from line minima;
- alternating directed-cut nonnegativity and reciprocal mixed-difference nonnegativity.

The release job on that run failed with HTTP 403. The previous v1.0.0 is published.

## End-to-end proof candidate

The proof is now organized in `real-lean/`, with no intentionally omitted proof bodies or custom axioms:
- `Hinge.lean`: finite-level clipping; unweighted directed positive-increment inequality.
- `Bridge.lean`: exact equality of the row, list and symmetric finite-sum potentials; collision estimate for actual energy.
- `Existence.lean`: explicit bounded and separated sublevels, compact minimization, equilibrium existence.
- `WeightedHinge.lean`: telescoping rectangular mixed differences and nonnegative weighted block scores.
- `Interpolation.lean`: positive-coefficient finite hinge interpolation of the ratio penalty.
- `Main.lean`: actual force antimonotonicity, all-dimensional existence/uniqueness and reflection-symmetric Conjecture 4.5.

The final targets `equilibrium_exists`, `force_antimonotone`, `uniqueEquilibria_proved`, and `conjecture45_proved` must compile and pass the explicit standard-axiom whitelist. The new end-to-end code remains a **candidate** until CI succeeds. The alternate mathematical proof is documented in [ALTERNATIVE-PROOF.md](ALTERNATIVE-PROOF.md). Release v2.0.0 is gated on successful verification of the final targets.
