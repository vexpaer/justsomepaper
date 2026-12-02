# Lean completion status

**Conjecture 4.5 is fully verified in the actual real-coordinate model for all finite N ≥ 2.** Its stronger uniqueness result is also verified. Conjecture 4.6 is not fully formalized.

## Successful final verification

[Run 46819385450](https://github.com/vexpaer/justsomepaper/actions/runs/46819385450), commit `3919d441e1ad87e02074b30b5c6a5206902deb3d`: both Lean jobs and the release job succeeded. The Mathlib build completed 18,282 jobs and audited 20 real-model declarations. In particular, each of `equilibrium_exists`, `force_antimonotone`, `uniqueEquilibria_proved`, `conjecture45_proved` depends only on `propext`, `Classical.choice`, `Quot.sound`. No sorryAx, native-evaluation axiom or custom assumption occurs in these audited results.

The verified theorem is the actual ordered reciprocal-force equation, not a conditional abstract theorem:
```lean
def Conjecture45 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x : Fin n → ℝ, Equilibrium x ∧ ReflectionSymmetric x

theorem conjecture45_proved : Conjecture45 :=
  conjecture45_of_uniqueEquilibria uniqueEquilibria_proved
```

The final proof is organized in `real-lean/`:
- `Hinge.lean`: finite-level clipping; unweighted directed positive-increment inequality.
- `Bridge.lean`: exact equality of the row, list and symmetric finite-sum potentials; collision estimate for actual energy.
- `Existence.lean`: explicit bounded and separated sublevels, compact minimization, equilibrium existence.
- `WeightedHinge.lean`: telescoping rectangular mixed differences and nonnegative weighted block scores.
- `Interpolation.lean`: positive-coefficient finite hinge interpolation of the ratio penalty.
- `Main.lean`: unconditional force antimonotonicity, all-dimensional existence/uniqueness and reflection-symmetric Conjecture 4.5.

[Release v2.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/barry-kevrekidis-collinear-vortices-v2.0.0) is published. The alternate proof is documented in [ALTERNATIVE-PROOF.md](ALTERNATIVE-PROOF.md).

## Scope of 4.6

The complete all-N mathematical proof candidate for 4.6 is now in [ALL-N-SPECTRAL-PROOF.md](ALL-N-SPECTRAL-PROOF.md) and [paper-v3.tex](paper-v3.tex). The Cauchy determinant/Hessian identification, hyperbolic-series uniform cut comparison, parity comparisons, and actual spectral-inertia argument remain paper proofs. The previously unresolved even-N analytic step is supplied in Section 5 of the proof note. No end-to-end Lean declaration for Conjecture 4.6 has been verified; the successful 4.5 CI is not validation of 4.6.

## Spectral formalization in progress (December 2)

[PROOF-AUDIT.md](PROOF-AUDIT.md) documents the internal review and remaining Lean dependencies. [Spectral.lean](real-lean/Spectral.lean) adds 17 successfully audited declarations, including the scalar exponential inequality, actual Hessian modes, folded interaction identity, summable cut comparison and finite ground-state quadratic-form lemmas. The [expanded CI](https://github.com/vexpaer/justsomepaper/actions/runs/46858833959) at commit `5e148695c6e91989e356f2a83a6287a126ce327f` passed the real-model build (18,285 jobs) and the standard-axiom whitelist for all 17 spectral declarations. The actual 4.5 declarations remain verified. The physical all-dimensional spectral theorem of 4.6 remains unformalized end to end. No v3 Release is claimed.
