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

## Second-stage spectral formalization (December 2)

[CI run 46862114434](https://github.com/vexpaer/justsomepaper/actions/runs/46862114434), commit `c3c0e7b17ce435991808eb6d62953ebb39b83030`, successfully compiled and audited 18 additional declarations in [SpectralBridge.lean](real-lean/SpectralBridge.lean). All depend only on the standard Lean axioms. This brings the verified spectral declarations to 35 (55 audited real-model declarations including the original 20).

The checked results include the actual reciprocal-force derivative, the actual Hessian quadratic-form nonnegativity for every ordered configuration, the odd exponential and logarithmic series, and boundedness and summability of finite alternating exponential tails. The Hessian PSD proof uses the previously verified force antimonotonicity directly, independently of the Cauchy determinant argument.

Further source work is present in [EvenFold.lean](real-lean/EvenFold.lean), [CutSeries.lean](real-lean/CutSeries.lean), and [CutLoss.lean](real-lean/CutLoss.lean): actual even-coordinate folding, normalized cut series, adjacent equation subtraction and A<2, cross-cut flux and prefix moment, and logarithmic loss B. These 55 further declaration targets are **not yet counted as verified**; earlier CI attempts had elaboration errors, revised versions are in [CI](https://github.com/vexpaer/justsomepaper/actions/runs/46864078237). The actual Cauchy residue weight/flux identification, determinant/SOS comparison H>=G, parity/path spectral gaps, and physical Jacobian inertia/count remain to be formalized. No all-dimensional 4.6 Lean theorem or v3 release is asserted.

## Third-stage spectral formalization (December 2)

[CI 46871628648](https://github.com/vexpaer/justsomepaper/actions/runs/46871628648), commit `7215b1c7aed071ec3cdc357534802a1b6b3ca729`, successfully built the complete CutLoss module and checked all 90 spectral declarations against the standard axiom whitelist (110 total audited declarations including the original 20). A separate full staged audit of all 110 passed in [CI 46872028421](https://github.com/vexpaer/justsomepaper/actions/runs/46872028421). The actual even equilibrium now implies the exact series cut inequality, including the A<2, prefix-moment and logarithmic loss identities, without extra analytic assumptions.

[ResidueCut.lean](real-lean/ResidueCut.lean), [CauchyGram.lean](real-lean/CauchyGram.lean), and [CauchyFractions.lean](real-lean/CauchyFractions.lean) add respectively 8, 8, and 11 new declaration targets. They connect the series bound to the rational residues, prove strict signed Cauchy Gram positivity by a Möbius-coordinate power series, and prove barycentric partial-fraction identities and column orthogonality. These new modules are pending successful full compilation and axiom audit; earlier attempts had local elaboration errors, and revisions are in CI. [DETERMINANT-FREE-SOS.md](DETERMINANT-FREE-SOS.md) supplies a new paper proof of H>=G by matching quadratic-form coefficients, reducing the remaining Cauchy determinant calculus to partial fractions and scalar differentiation. The full all-N Conjecture 4.6 Lean theorem and v3 release remain unfinished.
