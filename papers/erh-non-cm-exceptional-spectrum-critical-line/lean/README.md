# Lean 4 Formalization: Exceptional-Spectrum Level Averaging, Mollifier Length 25/107, Distinct Critical-Line Zeros, and Non-CM Number Fields

Standalone **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) of the algebraic, combinatorial, spectral-exponent, Chebyshev-certificate, Sylvester-threshold, Gabriel zero-density, and non-CM number-field core of *"Exceptional-Spectrum Level Averaging, Unconditional Mollifier Length $\frac{25}{107}$, Distinct Critical-Line Zeros, and Improved Selberg Zero-Density on $\mathrm{GL}_2$ and Non-CM Number Fields"*.

## Build & Axiom Verification

```bash
lake clean && lake build
```

All 12 Lake build jobs complete cleanly with 0 errors and 0 warnings (`lake_build.log`). `Audit.lean` runs `#print axioms` on 32 headline theorems; every check reports only standard Lean 4 kernel axioms (empty or a subset of `[propext, Classical.choice, Quot.sound]`).

## Module Structure

| File | Lines | Formalized Content |
|---|---:|---|
| `ExceptionalSpectrum/RatArith.lean` | 572 | Self-contained exact rational field `Q`, order/division equivalences, powers, finite-sum Cauchy–Schwarz inequality (`cauchy_schwarz_aux`), and `Nat` `gcd`/`lcm` square bounds (`(a,b)^2 ≤ ab`, `ab ≤ [a,b]^2`, `[a,b] c = [ac, bc]`). |
| `ExceptionalSpectrum/ExponentsAndBarriers.lean` | 351 | Kim–Sarnak specializations (`25/128 < 25/114 < 25/107 < 1/4 < 25/96 < 25/89`), gap closures (`25/57`, `75/107`, `32/107`), Selberg boost (`21/107 > 19.626%`), parametric barrier hierarchy for all `0 < θ < 1/4`, Stage 1 & Stage 2 threshold equivalences, Case 1 `H_0`-cancellation, `D`-exponent negativity (`≤ -41/32`), `θ_m`-monotonicity (`ν < 1/3`), Case 2 clearance, `UV`-dominance, and Gelbart–Jacquet abscissa `15/16 < 1`. |
| `ExceptionalSpectrum/SpectralReduction.lean` | 240 | Spectral level-averaging algebra: exact `gcd`/`lcm` reduction bounds, Taylor separation monomial factorization `(y τ)^j h^r (A_k^2)^j H^r T^j = (T H^2)^j H^(r - 2j) h^r τ^j (A_k^2)^j y^j` for all `r ≥ 2j`, and integration-by-parts decay exponents `> 1`. |
| `ExceptionalSpectrum/ChebyshevCertificates.lean` | 387 | Inductive proofs for all `k : Nat` of `T_k(1) = 1`, `T_{2k}(-x) = T_{2k}(x)`, `T_{2k+1}(-x) = -T_{2k+1}(x)`, general Levinson boundary & symmetry theorem (`Q(0) = 1`, `Q(1) = 0`, `Q(x) + Q(1-x) = 1`), odd mollifier normalization `P(0) = 0, P(1) = 1`, and exact rational kernel certification of all three published 12-decimal certificates (`chebyStage1M22`, `chebyStage2M22`, `chebyStage2M26`: `∑ a_n = 1/2`, `|a_n| < 1`). |
| `ExceptionalSpectrum/SylvesterAndZeroDensity.lean` | 309 | Exact Sylvester / Farmer–Gonek–Lee–Suriajaya threshold identity, monotonicity of `kappaStarLB`, certified 150-digit bracket propagation for `R_{1/2}^* ∈ [2.1659638503, 2.1659638504]` (Paper 4 `< κ_thresh`, Stage 1 `κ_f^* > 0.001018`, Stage 2 `κ_f^* > 0.0035938`, Stage 2 gap closure `> 70.076%`), and constructive Gabriel convexity parameter existence for Theorem D (`0 < c < 25/107`). |
| `ExceptionalSpectrum/NonCMNumberFields.lean` | 419 | Irrationality of `√2` by infinite descent, positivity of `x^4 - 2x^2 + 2 ≥ 1` (confirming `K_{1+i} = ℚ(√(1+i))` is totally imaginary and non-CM), cubic discriminants `-23` (`K_{23}`) and `-108` (`K_2`), finite groups `D_4` (order 8) and `S_3` (order 6) with exact faithful odd 2D integral representations `ρ : G → GL_2(ℤ)` (`det ρ(s) = -1`), Artin degree accounting, and exact rational certification of all Theorem E Dedekind zeta bounds (`D_4`, `S_3`, `D_5`). |
| `ExceptionalSpectrum/MainTheorems.lean` | 153 | Unified zero-axiom packaging of Theorems A–E (`theoremA_unconditional_mollifier_core` through `theoremE_non_cm_dedekind_core`). |
| `Audit.lean` | 42 | `#print axioms` audit across all 32 headline theorems. |

## Honest Scope Boundary

- **Machine-verified in Lean 4**: All rational exponent identities and parametric barrier hierarchies, spectral `gcd`/`lcm` and Taylor-separation algebraic reductions, Cauchy–Schwarz inequality, Chebyshev polynomial identities and exact certification of the three published 12-decimal Levinson certificates, Sylvester threshold crossing and interval propagation, constructive Gabriel zero-density parameter existence, exact algebraic non-CM proofs and `D_4`/`S_3` faithful odd 2D representations, and all Theorem E degree-weighted Dedekind zeta lower bounds.
- **Classical analytic & transcendental inputs (outside the pure-Lean algebraic core)**: Deshouillers–Iwaniec Kuznetsov/large-sieve spectral estimates, Kim–Sarnak `θ_KS = 7/64`, Gelbart–Jacquet / Rudnick–Sarnak Rankin–Selberg analytic continuation, Langlands–Tunnell / Deligne–Serre modularity, and the 150-digit `mpmath` evaluation of `R_{1/2}^* = (1/√2) cot(1/(2√2)) + 1/4` and Levinson–Conrey variational integrals (audited separately in `../verification.py`).
