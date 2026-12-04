# Symmetric four-vortex kite stability

**Vexpaer & many AI**

The revised manuscript gives a computer-assisted mathematical classification of the symmetric kite relative equilibria with circulations `(1, 1, 1, m)`, including the zero-total-circulation translating case. The nonlinear conclusions use classical Hamiltonian stability and twist theorems.

| Family | Bounded reduced linear flow | Nonlinear orbital stability |
| --- | --- | --- |
| C0 | Yes | Stable |
| C1, `m_HH < m < 0` | Yes | Stable |
| C1, `m = m_HH` | No, nonsemisimple imaginary pair | Stable |
| C1, `-2 < m < m_HH` | No | Unstable |
| C2 and A1–A3 | No | Unstable |
| Centered equilateral, `m < 1` and `m ≠ 0` | Yes | Stable |
| Centered equilateral, `m ≥ 1` | No | Unstable |

The C1 threshold satisfies `-0.133786199 < m_HH < -0.133786197`. Its simple elliptic interval has no order-three or order-four resonances and has strictly nonzero isoenergetic quartic coefficient throughout. The two quartic degeneracies of the centered equilateral family are resolved by sign-definite sextic normal forms. The centered equilateral result at `m = -3` allows perturbations that change linear impulse.

## Priority

- **Mathematics.** Provisional first located proof of the full symmetric-kite classification and of the C1 nonlinear stability interval including the Hamiltonian–Hopf point. The archived v0.1.0 already contains the proposed spectral threshold and several branch claims. [Roberts §5](https://arxiv.org/abs/1709.01242) states the research direction. [Pérez-Chavela–Santoprete–Tamayo (2015)](https://arxiv.org/abs/1407.7151) and [2020](https://doi.org/10.1007/s12346-020-00350-z) establish existence and bifurcation results. [Menezes–Roberts (2018)](https://arxiv.org/abs/1704.08647) analyze collinear configurations. [Lerman–Markova (2009)](https://doi.org/10.1134/S1560354709010109) supply the general Hamiltonian–Hopf stability theorem.
- **Prior special cases.** The symmetric zero-total-circulation shapes were previously identified. [Kurakin–Ostrovskaya (2021)](https://doi.org/10.1134/S1560354721050051) analyze the centered quadrupole resonance and establish stability of the reduced fourth-order truncation for `-3 < m < 0`. [Kurakin–Ostrovskaya–Sokolovskiy (2016)](https://doi.org/10.1134/S1560354716030059) study zero-total-intensity multipoles and the homogeneous limit. Equilateral instability at equal circulations was already reported by [Novikov–Sedov (1978)](https://www.jetp.ras.ru/cgi-bin/dn/e_048_03_0440.pdf) and addressed in [Kim (2026)](https://arxiv.org/abs/2609.15090). The earlier [Cabral–Schmidt](https://doi.org/10.1137/S0036141098302124) and [Ohsawa](https://arxiv.org/abs/2406.12144) papers overlap with centered polygons and general stability criteria.
- **Lean.** GitHub code and web searches located no earlier Lean development of this particular real kite-balance and virial calculation. The formalization priority of the stability theorem is unestablished because that theorem remains outside the Lean coverage.

## Lean coverage

The [Lean 4.36 project](lean/) defines the collision-free real point-vortex ODE and proves local conservation of the Hamiltonian, linear impulse and angular impulse, the four-vortex virial, exclusion of a stationary `m = -3` configuration, and the kite balance and curve equations. It also verifies rigid rotation and translation as solutions of the ODE, including the square, the centered triangle and rotating non-pole points on the kite curve. The [axiom audit](lean/Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. End-to-end Lean verification of the classification, including nonlinear normal-form and orbital stability arguments, remains open.

[C1Curve.lean](lean/C1Curve.lean) proves that each real `l` in `[1.19175, 1.234]` has exactly one kite-curve root `k` in `[3/2, 2]`. The proof uses exact rational inequalities for the polynomial divided differences and the intermediate value theorem, not subdivision or sampled roots. The root is strictly increasing, crosses `sqrt(3)` exactly once, and has negative circulation precisely after that crossing. Throughout the rectangle the rotation has positive angular velocity and no pole, so every such root gives a real point-vortex solution. Lean also checks the implication from `25 D - 4 T² > 0` to the strict frequency ratio bound when the two squared frequencies are positive and distinct. The quartic certificates and orbital stability remain outside this Lean result.

[C1Reciprocal.lean](lean/C1Reciprocal.lean) continues the actual rotating branch in `t = 1/k` from the bounded chart to the limiting shape at `t = 0`. It proves existence, uniqueness and continuity of the ordinate, verifies the overlap at `t = 0.527`, and proves analytically that circulation increases strictly from `m = −2` with no skipped values. The physical points have negative circulation, positive angular velocity, and no pole; each gives a solution of the real vortex ODE. The parameter `m = −1` is attained at exactly one point in this chart and is precisely where the angular impulse about the rotation center vanishes. The reciprocal spectral certificate below uses this parameterization.

[C1Intervals.lean](lean/C1Intervals.lean) proves soundness of exact rational interval enclosures and checks that division never encounters zero. [C1Spectrum.lean](lean/C1Spectrum.lean) implements the entrywise rotating-gauge formula used by the Python certificate. For that formula, Lean checks opposite discriminant signs at the two rational ordinates `1.233772654307` and `1.233772654309`, proves continuity of the root branch, and obtains a discriminant zero strictly between those endpoints.

[C1Secant.lean](lean/C1Secant.lean) uses exact rational bounds on finite differences, without taking derivatives of the implicit root. It proves that the reduced discriminant strictly decreases in the collision bracket and has exactly one zero there. This is local uniqueness for the reduced formula, not a global spectral classification. [VortexDerivative.lean](lean/VortexDerivative.lean) independently derives the directional derivative of the original velocity field along any differentiable configuration path at a collision-free point.

[C1Global.lean](lean/C1Global.lean) checks the whole closed spectral window `1.19175 ≤ l ≤ 1.234`. The [certificate generator](generate_c1_cover.py) proposes 168 rational boxes; the Lean kernel validates all leaves and their adjacent cover. On this window the reduced trace, determinant, and `25 D - 4 T²` margins are positive, and both the reduced discriminant and the actual circulation decrease strictly along the root branch. Thus the reduced discriminant has just one zero on the window. Its circulation is strictly between `−0.133786199` and `−0.133786197`. The matrix identification below gives these quantities their physical meaning on the fixed-impulse section. The far C1 branch uses a separate reciprocal certificate below.

[VortexGauge.lean](lean/VortexGauge.lean) differentiates the physical velocity on the fixed-angular-impulse section. [VortexFrame.lean](lean/VortexFrame.lean) derives that moving-frame velocity by differentiating the intrinsic base-aligned coordinates of a real solution at a horizontal configuration. [C1GaugeMatrix.lean](lean/C1GaugeMatrix.lean) identifies all 16 coordinate partial derivatives with the certified expressions. [C1PhysicalSpectrum.lean](lean/C1PhysicalSpectrum.lean) proves that the resulting matrix has characteristic polynomial `λ⁴ + T λ² + D`; [C1PhysicalHopf.lean](lean/C1PhysicalHopf.lean) proves that at the bounded-window collision it is a square with positive squared frequency, and certifies a strictly nonzero off-diagonal entry of the squared matrix. This is a linear obstruction to semisimplicity, not a nonlinear stability proof. These spectral files alone do not prove nonlinear orbital stability or instability.


[C1ReciprocalMatrix.lean](lean/C1ReciprocalMatrix.lean) removes singular powers of `t=1/k` by diagonal similarity with scaling `(1,t,t,t²)`. For every positive `t` on the reciprocal branch, the regular matrix has the characteristic polynomial of the actual fixed-impulse coordinate derivative. [C1ReciprocalParts.lean](lean/C1ReciprocalParts.lean) checks 629 adjacent rational boxes; each gives a negative trace coefficient or a negative discriminant. The [generator](generate_c1_reciprocal_cover.py) only proposes the boxes; the Lean kernel checks all bounds and coverage. [C1FarInstability.lean](lean/C1FarInstability.lean) obtains a characteristic root with strictly positive real part throughout the physical reciprocal chart, including the unique zero-impulse point. It also checks the same conclusion on the bounded chart past the collision. This is a spectral result; it does not assert orbital instability of the nonlinear flow.


[VortexTransport.lean](lean/VortexTransport.lean) proves that intrinsic shape coordinates are invariant under a common translation and rotation and that their velocity is the moving-frame field along an arbitrary collision-free solution, without requiring a horizontal reference configuration. [C1Trajectory.lean](lean/C1Trajectory.lean) proves conservation of the true angular impulse about the center of circulation, identifies the positive half-width on the reference impulse level, and proves that the four shape coordinates of every such physical trajectory solve the exact nonlinear section field. The rotating kite is an equilibrium of that field. This reduction also applies at zero impulse; it does not by itself prove nonlinear orbital instability.

[C1SectionGeometry.lean](lean/C1SectionGeometry.lean) constructs the positive-width physical configuration for each sufficiently small reduced displacement, keeping exactly the reference impulse. It proves smoothness of the actual velocity and the reduced section field, identifies all sixteen entries of the Fréchet derivative with the certified physical matrix, and uses local ODE existence and uniqueness to realize every sufficiently small reduced solution germ as the shape of a collision-free physical trajectory. The nonlinear orbital stability classification is not yet formalized.

[FlowLinearApprox.lean](lean/FlowLinearApprox.lean) uses a uniform local Picard–Lindelöf flow and a Grönwall estimate to prove that its fixed-time map has derivative `exp(TA)` at an equilibrium, where `A` is the field derivative. [C1LocalFlow.lean](lean/C1LocalFlow.lean) specializes this to the exact vortex section. [C1ConeEscape.lean](lean/C1ConeEscape.lean) proves that a nonlinear fixed-point map with a separated expanding block has arbitrarily small initial points whose actual iterates leave a fixed neighborhood. The required spectral splitting and the proof that escaping iterates concatenate into a physical trajectory are not yet supplied by these files.

[C1UniformLift.lean](lean/C1UniformLift.lean) constructs a common positive-duration local physical flow and proves that its shape coincides with a reduced solution on the whole interval for every sufficiently small initial displacement. The same interval and shape evolution work from any collision-free physical representative on the reference impulse level, by rigid transport. It also proves that sufficiently small neighborhoods of the rigid orbit have uniformly small intrinsic shape. The matched and restartable time map itself has derivative `exp(TA)` at a rotating kite.

[C1FiniteLift.lean](lean/C1FiniteLift.lean) joins collision-free trajectory segments at identical physical endpoints, verifies their common derivative at each seam, and realizes every finite sequence of reduced steps until its first exit. It proves genuine nonlinear orbital escape at fixed angular impulse if the exponential of the physical section derivative has separated expanding and complementary blocks in appropriate real coordinates.

[C1ComplexBlocks.lean](lean/C1ComplexBlocks.lean) constructs those coordinates using four distinct eigenvalues when the squared-eigenvalue discriminant is negative. It proves true nonlinear orbital instability at every point with this sign in the bounded and reciprocal charts, at fixed angular impulse. This does not by itself resolve the complementary reciprocal cases, the nonlinear stability regions, or the collision itself.

[C1MixedBlocks.lean](lean/C1MixedBlocks.lean) proves nonlinear orbital instability for every rotating kite in the reciprocal chart with a negative quartic constant coefficient. The two squared roots then have opposite signs; the exact time map has a growing real line, a contracting real line, and a rotating plane. The kernel also checks the negative sign on the exact interval `1999/10000 ≤ t ≤ 2001/10000`, where `t=1/k`. This sample does not identify the full interval with negative determinant.

[C1RealBlocks.lean](lean/C1RealBlocks.lean) proves nonlinear orbital escape in the reciprocal chart when the even quartic has four simple real roots. A real eigenbasis separates the largest positive eigenvalue from the other three, and Lean verifies the sign regime on the exact sample interval `261999/1000000 ≤ t ≤ 262001/1000000`. [C1ReciprocalOrbital.lean](lean/C1ReciprocalOrbital.lean) combines the three cases with the exact full reciprocal sign certificate to prove nonlinear instability at every point on that chart off the determinant-zero and discriminant-zero loci. The next result treats the degenerate cases; nonlinear stability remains separate.

[C1IteratedEscape.lean](lean/C1IteratedEscape.lean) permits the expanding-block estimate at a large multiple of the local restart time, while still lifting the first exit along the short, physically realizable steps. [C1NilpotentBounds.lean](lean/C1NilpotentBounds.lean) computes the exact exponential of a scalar plus a square-zero map and proves that the resulting linear norm losses are dominated by a positive spectral gap at a large multiple of the time. These estimates are independent of whether the generator is diagonalizable.

[C1RepeatedBlocks.lean](lean/C1RepeatedBlocks.lean) handles the reciprocal discriminant-zero locus using two real primary spaces and square-zero corrections. [C1ZeroDetBlocks.lean](lean/C1ZeroDetBlocks.lean) handles the determinant-zero locus with a positive block and a complementary pair of zero and negative blocks. [The resulting theorem](lean/C1ReciprocalOrbital.lean) covers every physical point of the reciprocal C1 chart at its reference impulse, including zero impulse. It does not settle the bounded elliptic region or its Hamiltonian–Hopf endpoint.

[C1FarInstability.lean](lean/C1FarInstability.lean) now links the bounded chart's unique discriminant-zero point to nonlinear orbital escape at all larger ordinates in that chart. The result uses the actual collision-free trajectory, not just the sign of an eigenvalue.

[VortexScaling.lean](lean/VortexScaling.lean) proves the exact spatial scaling and quadratic time change of the real equations. At a reference configuration with nonzero centered angular impulse, orbital stability on the reference impulse level implies the orbital estimate for unrestricted perturbations along every existing finite solution segment. This implication does not prove fixed-level stability or global existence.

[VortexHamiltonian.lean](lean/VortexHamiltonian.lean) proves that the exact nonlinear fixed-impulse section is Hamiltonian for the restriction of the logarithmic vortex energy. The centered chart pulls the two-form back to a constant block built from the three entries of the reduced impulse form; the rotating-frame correction vanishes against fixed-impulse tangents. The reduced form is nondegenerate for `m ≠ 0, −3`. This establishes the Hamiltonian structure needed for the stability proof, not the normal-form or twist theorem hypotheses themselves.

[C1EnergyAnalytic.lean](lean/C1EnergyAnalytic.lean) proves that the restricted logarithmic energy is real analytic near every collision-free point on the positive-width sheet. [C1QuarticJet.lean](lean/C1QuarticJet.lean) computes its Taylor polynomial through degree four along every line from the reference kite. The proof certifies the square-root and logarithm remainders, propagates them through the actual pair distances, and identifies the coefficients with the derivatives of the exact energy. The linear coefficient vanishes at a rotating equilibrium. This is the energy jet before any normal-form transformation; it does not certify cubic elimination, quartic twist, or stability.

[C1MultivariateJet.lean](lean/C1MultivariateJet.lean) identifies each homogeneous energy component through degree four with the verified directional Taylor coefficients, using exact polynomial substitution. It proves the physical reflection symmetry and excludes all monomials of odd horizontal parity. [C1Poisson.lean](lean/C1Poisson.lean) checks the explicit Poisson operator inverse, proves the actual section field is the operator applied to the energy gradient, and identifies its Jacobian with the Poisson operator times the exact Hessian. The homogeneous quadratic term is half that Hessian's quadratic form. These results verify the inputs to cubic elimination, not the cubic solve or the final stability test.

[C1Homological.lean](lean/C1Homological.lean) proves that the cubic homological operator uses the actual Fréchet derivative and switches horizontal parity. Any cubic solution can be replaced by its odd part. [C1CubicMatrix.lean](lean/C1CubicMatrix.lean) formally counts ten monomials on each side, checks the coefficient matrix entry rule, and proves equivalence between solving its ten equations and solving the full cubic equation. This does not yet prove matrix invertibility, a quartic twist sign, or nonlinear stability.

[C1CubicDet.lean](lean/C1CubicDet.lean) verifies the determinant of the exact coefficient matrix by sparse Laplace expansion. For linearization blocks `[0,B;C,0]`, it is `9 det(B)^3 (25 det(BC) - 4 trace(BC)^2)` in the specified order. The checked strict margins give a unique odd cubic generator along the entire certified bounded chart, including the repeated-imaginary Hamiltonian–Hopf point ([C1CubicWindow.lean](lean/C1CubicWindow.lean)). This solves the cubic polynomial equation, not yet the analytic canonical change, the quartic stability criterion, or the full classification.

## Reproduce

- [Manuscript PDF](paper.pdf) and [LaTeX source](paper.tex)
- [C1 interval certificate](c1_normal_form.py), [centered equilateral certificates](equilateral_normal_form.py), [zero-total-circulation checks](zero_total_circulation.py), and [global resultant checks](branch_resultants.py)
- [Archived source bundle](original.zip), [archived diagnostic script](verify.py), and [v0.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/roberts-kite-four-vortex-stability-v0.1.0)

```sh
python3 c1_normal_form.py --jobs 2
python3 equilateral_normal_form.py
python3 zero_total_circulation.py
python3 -m pip install sympy==1.14.0
python3 branch_resultants.py
python3 verify.py

cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[v0.2.1](https://github.com/vexpaer/justsomepaper/releases/tag/roberts-kite-four-vortex-stability-v0.2.1), [v0.2.0](https://github.com/vexpaer/justsomepaper/releases/tag/roberts-kite-four-vortex-stability-v0.2.0), and [GitHub Actions](https://github.com/vexpaer/justsomepaper/actions/workflows/roberts-kite-four-vortex-stability-lean.yml)
