# Unconditional End-to-End Main-Norm Lean 4 Formalization — Exact All-Copy Qutrit Werner–Holevo Output Norm

**Status:** Unconditional full-paper Lean Verified (main norm + E9 relative-entropy bridge & matrix-level spectral theorem wrapper) under Lean `v4.36.0` + Mathlib.

- **Libraries built:** 49 declared Lean libraries (`lakefile.toml`), culminating in `QutritFull.lean` and `QutritEntropyMatrix.lean`.
- **Axiom audits passed:** 50 `Audit*.lean` files covering **635 unique named theorems** (including `AuditFull.lean`, `AuditEntropy.lean`, `AuditEntropyTensor.lean`, `AuditEntropyEquiv.lean`, and `AuditEntropyMatrix.lean`).
- **Verification hygiene:** 0 errors, 0 code/linter warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`/`opaque`, 0 `native_decide`/`unsafe`; every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Verified CI run:** [Run 52310811965](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965) (`build_exit: 0`, `failed_libs: []`, `final_theorem_audited: true`, `failures: []`, [artifact 18060950279](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965/artifacts/18060950279); prior main-norm release run: [Run 52106686939](https://github.com/vexpaer/justsomepaper/actions/runs/52106686939)).

## Final Unconditional Main Theorems (`QutritFull.lean` / `AuditFull.lean`)

1. `QutritWernerHolevo.actual_calibration_gate : ActualCalibrationGate` — discharges the calibrated SU(3) Haar moment gate unconditionally for every extremal odd-copy triple and every physical site, with no moment, orthogonality, or separability hypotheses.
2. `QutritWernerHolevo.qutrit_determinant_all_tensor_powers` — proves for every copy count $n = 2m$ or $2m+1$ that the squared injective norm of the unnormalized grouped qutrit determinant tensor is exact: `tSq (2*m) = (4/3)^m` and `tSq (2*m+1) = (4/3)^m`.
3. `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers` — proves for every copy count $n$ that the unrestricted mixed-input maximal output operator norm `whOperatorMax` of the $n$-copy qutrit Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$ equals `(1/3)^m` on $2m$ copies and `(1/3)^m / 2` on $2m+1$ copies.

## E9 Relative-Entropy & Regularized Limit Theorems (`QutritEntropy*.lean`)

- `QutritEntropy.lean` (`AuditEntropy.lean`, 17 theorems): finite 48-element signed-permutation twirl, scalar Jensen relative-entropy lower bound, exact finite-copy values, and regularized limit.
- `QutritEntropyTensor.lean` (`AuditEntropyTensor.lean`, 28 theorems): `n`-copy grouped tensorization and preservation of the separable cone under the finite local-unitary average.
- `QutritEntropyEquiv.lean` (`AuditEntropyEquiv.lean`, 17 theorems): Choi contraction equivalence (`maxProdOverlap_eq_whOperatorMax`), compactness & attainment, spectral relative-entropy lower/upper bounds, exact even/odd finite-copy values, and regularized limit.
- `QutritEntropyMatrix.lean` (`AuditEntropyMatrix.lean`, 12 theorems): matrix-level `Matrix.IsHermitian.spectral_theorem` wrapper proving `e9_matrixRelEntropy_isLeast`, `e9_matrixRelEntropy_even`, `e9_matrixRelEntropy_odd`, and `e9_matrixRelEntropy_limit`.

## Architecture (49 Libraries)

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

## January 2 — scoped rigidity and equality-face Lean additions

Four libraries (`QutritRigidityGap`, `QutritMatchingPolytope`, `QutritRigidityEndToEnd`, `QutritEqualityFace`) and corresponding audits were independently checked on the exact development source [823b5fea](https://github.com/vexpaer/justsomepaper/commit/823b5fea50eb557db6b82739bdd3fa904d3c584a), [CI run 53169848186](https://github.com/vexpaer/justsomepaper/actions/runs/53169848186): 53 libraries, 670 unique audited theorem declarations, standard axioms. The scoped files are integrated without overwriting independent mathematics. Main-branch CI is pending; this does not formalize all later mathematical supplements. No change to provisional O/93.
