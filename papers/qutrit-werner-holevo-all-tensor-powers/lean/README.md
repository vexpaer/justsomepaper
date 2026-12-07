# Lean development status — 2026-12-08

**307 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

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
| **Total** | **307** | |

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

## Active candidates (not counted as verified)

- QutritLie and QutritAdjoint: latest repairs address the remaining linearity and finite trace sum errors; corrected commits await fresh CI.
- QutritRowPolar and QutritResidual: arbitrary-row Haar cancellation and general symmetric kernel orthogonality; fixed explicit entry conjugation, basis evaluation and finite sum order after reading failed CI.
- QutritActualCalibration: actual norming Gram marginals and symmetric contraction-kernel residual.
- QutritCalEval: exact cubic determinant evaluation, derivative via the actual unitary adjugate, and the determinant-twisted residual formula.
- QutritFixedCube, QutritTraceNorm and QutritHaarThird: genuine adjoint cube invariant classification, rational trace-cycle normalization certificates and third Haar projector.
- QutritLowerInvariant and QutritHaarLower: first and second invariant classifications via explicit commutator spanning, and corresponding genuine Haar moment formulas.
- QutritFramePair: arbitrary complete orthonormal traceless Hermitian frame trace Parseval and pair marginal relation; proof of transport to arbitrary singular bases and the zero-sum Casimir bound remain.

## Full-paper verification acceptance criteria

1. All actual modules compile in the same final commit, with standard Lean kernel axioms only and no placeholders.
2. Prove the actual adjoint representation, its first/second/third Haar moments (including arbitrary singular bases and their sharp pair marginal bound), and calibration orthogonality for the genuine symmetric cubic residual.
3. Verify the norming-site contraction, the identification of the Haar variance with the actual Gram variance, and the pointwise cubic norm inequality. Discharge `ActualCalibrationGate` without assumptions of moment or orthogonality conclusions.
4. State and prove the unconditional full all-copy norm theorem, including the operator-norm and mixed-input equivalence for the actual channel.
5. Audit the final main theorem and all dependencies, and require green CI on the exact final commit before any full Lean Verified claim, merge or release.

Latest code checkpoint: `d273c042403095bc951fe4a8e51957d69a988af0`. [Operator audit](https://github.com/vexpaer/justsomepaper/actions/runs/47863357078/job/146783052096). [Recent candidate CI](https://github.com/vexpaer/justsomepaper/actions/runs/47873107510). The certified count refers only to successful module checkpoints above, not to unverified candidate code or the full final commit.
