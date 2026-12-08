# Lean development status — 2026-12-08

**405 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

| Module | Audited theorems | Successful CI |
| --- | ---: | --- |
| Core | 51 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Monogamy | 36 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Tensor | 30 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100293) |
| Invariant | 12 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832855017/job/146675987808) |
| Calibration | 8 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828311046/job/146660267631) |
| Moment | 14 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828595879/job/146661226012) |
| Haar | 12 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47837461200/job/146692048443) |
| Banach | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100214) |
| Channel | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635214) |
| Parity | 15 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635910) |
| Extremal | 11 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832578014/job/146675015778) |
| Even | 12 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47837461200/job/146692048293) |
| Gram | 21 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47837461200/job/146692048574) |
| Unitary | 15 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47837461200/job/146692048701) |
| CubicSplit | 6 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47849517803/job/146734196807) |
| Stationarity | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47849517803/job/146734197025) |
| Assembly | 5 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47849517803/job/146734197068) |
| Hermitian | 10 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47859644481/job/146769954127) |
| Phase | 7 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47859644481/job/146769954431) |
| Operator | 15 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47863357078/job/146783052096) |
| Lie | 11 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48059363749/job/147453110844) |
| RowPolar | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48059363749/job/147453110881) |
| Adjoint | 18 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48059363749/job/147453111088) |
| TraceNorm | 18 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48060600310/job/147457366434) |
| CasimirTrace | 8 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48059879020/job/147454900445) |
| SymmetricSum | 5 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48060600310/job/147457366540) |
| FramePair | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48092431920/job/147569369345) |
| LowerInvariant | 11 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48092431920/job/147569369638) |
| Residual | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/48092431920/job/147569369043) |
| **Total** | **405** | |

## Verified scope and boundaries

- Actual grouped determinant tensor and its attained squared maximum; supermultiplicativity, parity symmetry and single-copy value.
- Uniform good-site variance bound using elementary Bell monogamy and compactness, for pure states with maximally mixed reference.
- Coordinate infinitesimal invariant classification; determinant/derivative epsilon contractions; finite sharp cubic bound conditional on the stated marginal and pair quadratic hypotheses.
- Haar averaging projections onto specified invariant spaces of dimensions zero, one and two. The actual U(3) compact probability Haar measure has been constructed; its adjoint action moment formulas remain in development.
- Banach diagonal maximization for continuous symmetric complex trilinear forms with an attained norm in a proper Hilbert space.
- Actual Werner–Holevo entrywise channel and pure-input Rayleigh maximum equal to the squared determinant maximum divided by 2^n; the spectral operator-norm connection is now separately verified by QutritOperator.
- Last-site three-column splitting, alternating six-term diagonal expansion, AM–GM upper bound, sharp lower bound, and exact odd-to-even squared recurrence conditional on diagonal attainment.

## Additional verified scope

The arbitrary-traceless-matrix invariant classification and actual odd norming triple stationarity, orthonormality, normalized reference marginal and good-site variance have passed the above independent module checkpoints.

The genuine compact U(3) probability Haar measure, left-only projection formulas, concrete centered Gram/site variance equality, and unconditional odd-to-even squared recurrence now also pass their module builds and kernel audits at the recorded checkpoint.

Additional certified scope: exact cubic contraction kernel decomposition, actual arbitrary-site norming stationarity and M(T)=2PG, all-copy tensor and Rayleigh assembly conditional only on the actual calibrated gate, normalized traceless Hermitian matrix basis, and genuine determinant-twisted single-row cubic Haar orthogonality to every quadratic matrix coefficient. The Assembly theorem remains conditional.

The actual mixed-input output L2 operator norm is now verified: the maximum over all positive semidefinite trace-one input matrices equals the pure-input Rayleigh maximum, hence `whOperatorMax n = tSq n / 2^n`. This is an unconditional equivalence, not yet the exact all-copy value.

The actual U(3) conjugation-to-infinitesimal invariance bridge, arbitrary-row Haar cancellation, and the real orthogonal eight-dimensional adjoint representation with its tensor powers and integrability have also passed their separate builds and kernel audits.

The actual symmetric residual Haar orthogonality, lower-degree conjugation invariant classification, arbitrary-frame pair identity, rational trace-cycle normalization, true trace Casimir coefficient bridge, and full symmetric coordinate contraction have passed separate module builds and kernel audits.

## End-to-end candidate (not yet verified)

`QutritFull.lean` now contains a proof candidate for `actual_calibration_gate : ActualCalibrationGate` and the unconditional statements `qutrit_determinant_all_tensor_powers` and `qutrit_werner_holevo_all_tensor_powers`. No calibration or moment hypothesis appears in the final theorem signatures. **The candidate is not a kernel-certified theorem until the complete transitive build and final axiom audit succeed.**

New candidate dependencies:
- QutritPointwise and QutritGramAdjoint: actual site reindexing, pointwise bound, and real Gram tensor/adjoint coefficient bridge.
- QutritFrameTransport, QutritFrameCasimir, QutritTraceCross, QutritFrameRotate and QutritRotatedMarginals: orthogonal frame transport, full scalar one-factor covariance and actual sharp cubic bound.
- QutritSVD and QutritSharpHaar: real singular value decomposition including zero singular values, and actual sharp third Haar integral.
- QutritGateIntegrals: first and second moments, constant and mixed residual cancellation.
- QutritActualCalibration, QutritCalEval, QutritFixedCube, QutritHaarLower and QutritHaarThird: pending complete builds; repaired versions are in CI.

Development pushes now use one shared build of every declared Lean library and an audit of every Audit*.lean file. This avoids launching dozens of redundant fresh runners per commit. The original independent module matrix is retained for main and manual runs; the development job fails if any library or audit fails. No check is waived.

## Full-paper verification acceptance criteria

1. All actual modules compile in the same final commit, with standard Lean kernel axioms only and no placeholders.
2. Prove the actual adjoint representation, its first/second/third Haar moments (including arbitrary singular bases and their sharp pair marginal bound), and calibration orthogonality for the genuine symmetric cubic residual.
3. Verify the norming-site contraction, the identification of the Haar variance with the actual Gram variance, and the pointwise cubic norm inequality. Discharge `ActualCalibrationGate` without assumptions of moment or orthogonality conclusions.
4. State and prove the unconditional full all-copy norm theorem, including the operator-norm and mixed-input equivalence for the actual channel.
5. Audit the final main theorem and all dependencies, and require green CI on the exact final commit before any full Lean Verified claim, merge or release.

Latest code checkpoint: `5e4618315036224d9b5a40aafe6c13b736716302`. [Initial end-to-end candidate CI](https://github.com/vexpaer/justsomepaper/actions/runs/48096033493). The certified count refers only to successful module checkpoints above, not to unverified candidate code or the full final commit.
