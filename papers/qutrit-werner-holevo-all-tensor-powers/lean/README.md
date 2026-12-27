# Unconditional End-to-End Main-Norm Lean 4 Formalization — Exact All-Copy Qutrit Werner–Holevo Output Norm

**Status:** Unconditional main-norm theorems Lean Verified under Lean `v4.36.0` + Mathlib.

- **Libraries built:** 45 declared Lean libraries (`lakefile.toml`), culminating in `QutritFull.lean`.
- **Axiom audits passed:** 46 `Audit*.lean` files covering **561 unique named theorems** (including `AuditFull.lean`).
- **Verification hygiene:** 0 errors, 0 code/linter warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`/`opaque`, 0 `native_decide`/`unsafe`; every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Verified CI run:** [Run 52106686939](https://github.com/vexpaer/justsomepaper/actions/runs/52106686939) (`build_exit: 0`, `failed_libs: []`, `final_theorem_audited: true`, `failures: []`; see [`lake_build.log`](lake_build.log)).

## Final Unconditional Main Theorems (`QutritFull.lean` / `AuditFull.lean`)

1. `QutritWernerHolevo.actual_calibration_gate : ActualCalibrationGate` — discharges the calibrated SU(3) Haar moment gate unconditionally for every extremal odd-copy triple and every physical site, with no moment, orthogonality, or separability hypotheses.
2. `QutritWernerHolevo.qutrit_determinant_all_tensor_powers` — proves for every copy count $n = 2m$ or $2m+1$ that the squared injective norm of the unnormalized grouped qutrit determinant tensor is exact: `tSq (2*m) = (4/3)^m` and `tSq (2*m+1) = (4/3)^m`.
3. `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers` — proves for every copy count $n$ that the unrestricted mixed-input maximal output operator norm `whOperatorMax` of the $n$-copy qutrit Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$ equals `(1/3)^m` on $2m$ copies and `(1/3)^m / 2` on $2m+1$ copies.

The finite-copy relative-entropy equality and regularized entropy limits are not separate Lean declarations yet. See the [finite entropy bridge](../LEAN-ENTROPY-BRIDGE.md) for the remaining mathematical steps.

## Architecture (45 Libraries)

- **Concrete tensor & operational channel (`QutritCore`, `QutritTensor`, `QutritChannel`, `QutritOperator`):** concrete grouped qutrit determinant tensor on `QWord n = Fin n → Fin 3`, compactness and attainment of `tSq n`, supermultiplicativity, concrete Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$, pure-input Rayleigh equivalence, and full mixed-input PSD trace-one output operator norm equivalence `whOperatorMax n = tSq n / 2^n`.
- **Banach diagonalization & exact parity recurrence (`QutritBanach`, `QutritParity`, `QutritExtremal`, `QutritEven`):** Banach diagonal maximization for continuous symmetric complex trilinear forms on finite-dimensional Hilbert spaces, last-site splitting, exact unconditional odd-to-even recurrence `tSq (2*m+2) = (4/3) * tSq (2*m+1)`, and odd-norming triple stationarity/orthonormality.
- **Bell monogamy & good-site variance bound (`QutritMonogamy`, `QutritGram`):** elementary Bell monogamy and compactness giving uniform near-separable good-site variance bounds for pure states with maximally mixed reference, and exact identification of the centered site Gram variance with `siteVariance`.
- **Compact $U(3)$ Haar measure, Lie algebra & adjoint moments (`QutritUnitary`, `QutritLie`, `QutritHermitian`, `QutritInvariant`, `QutritLowerInvariant`, `QutritHaar`, `QutritAdjoint`, `QutritFixedCube`, `QutritHaarLower`, `QutritHaarThird`, `QutritTraceNorm`, `QutritTraceCross`):** genuine compact $U(3)$ probability Haar measure, Cayley-map conjugation-to-infinitesimal bridge, complete $\mathfrak{su}(3)$ linear/bilinear/cubic invariant classification, and exact first, second, and normalized third adjoint Haar moments.
- **Casimir bound, orthogonal frame transport, SVD & sharp third moment (`QutritCasimirTrace`, `QutritSymmetricSum`, `QutritFramePair`, `QutritFrameTransport`, `QutritFrameCasimir`, `QutritFrameRotate`, `QutritRotatedMarginals`, `QutritSVD`, `QutritSharpHaar`, `QutritMoment`):** genuine imaginary trace Casimir certificate on $\mathrm{Sym}^2(\mathfrak{su}(3))$, arbitrary orthogonal Hermitian frame transport, real 8-dimensional SVD including zero singular values, and the sharp third-moment bound `adjTest_sharp_third`.
- **Calibration residual orthogonality, pointwise bound & final assembly (`QutritCalibration`, `QutritCubicSplit`, `QutritStationarity`, `QutritActualCalibration`, `QutritCalEval`, `QutritPhase`, `QutritRowPolar`, `QutritResidual`, `QutritPointwise`, `QutritGramAdjoint`, `QutritGateIntegrals`, `QutritAssembly`, `QutritFull`):** arbitrary-site norming stationarity $M(T) = 2PG$, determinant-twisted Haar orthogonality of the symmetric cubic calibration residual to constants and quadratics, pointwise calibration inequality, discharge of `ActualCalibrationGate`, and unconditional all-copy theorem assembly.

## Reproducing Locally

```bash
cd papers/qutrit-werner-holevo-all-tensor-powers/lean
python3 audit_all.py
```
