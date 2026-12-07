# Lean development status — 2026-12-07

**292 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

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
| **Total** | **292** | |

## Verified scope and boundaries

- Actual grouped determinant tensor and its attained squared maximum; supermultiplicativity, parity symmetry and single-copy value.
- Uniform good-site variance bound using elementary Bell monogamy and compactness, for pure states with maximally mixed reference.
- Coordinate infinitesimal invariant classification; determinant/derivative epsilon contractions; finite sharp cubic bound conditional on the stated marginal and pair quadratic hypotheses.
- Haar averaging projections onto specified invariant spaces of dimensions zero, one and two. Actual SU(3) instantiation remains necessary.
- Banach diagonal maximization for continuous symmetric complex trilinear forms with an attained norm in a proper Hilbert space.
- Actual Werner–Holevo entrywise channel and pure-input Rayleigh maximum equal to the squared determinant maximum divided by 2^n; the spectral operator-norm connection remains.
- Last-site three-column splitting, alternating six-term diagonal expansion, AM–GM upper bound, sharp lower bound, and exact odd-to-even squared recurrence conditional on diagonal attainment.

## Additional verified scope

The arbitrary-traceless-matrix invariant classification and actual odd norming triple stationarity, orthonormality, normalized reference marginal and good-site variance have passed the above independent module checkpoints.

The genuine compact U(3) probability Haar measure, left-only projection formulas, concrete centered Gram/site variance equality, and unconditional odd-to-even squared recurrence now also pass their module builds and kernel audits at the recorded checkpoint.

Additional certified scope: exact cubic contraction kernel decomposition, actual arbitrary-site norming stationarity and M(T)=2PG, all-copy tensor and Rayleigh assembly conditional only on the actual calibrated gate, normalized traceless Hermitian matrix basis, and genuine determinant-twisted single-row cubic Haar orthogonality to every quadratic matrix coefficient. The Assembly theorem remains conditional.

## Active candidates (not counted as verified)

- QutritLie: Cayley polynomial certificate for infinitesimal unitary invariance. Latest correction separates coefficient extraction and exact binomial expansion.
- QutritAdjoint: real orthogonal adjoint action and tensor-square/cube representations. Latest correction addresses the two remaining errors seen in the previous build.
- QutritRowPolar: arbitrary-row Haar cancellation via orthonormal extension and left translation.
- QutritResidual: full separately symmetric cubic kernel Haar orthogonality via polarization and finite summation, dependent on RowPolar.
- QutritFixedCube: actual adjoint cube invariant space classification via the verified traceless-matrix classification and Cayley bridge. Normalized projector and sharp arbitrary-basis moment estimates remain.
- QutritOperator: actual L2 output norm and PSD trace-one input reduction; latest repairs in CI.

## Full-paper verification acceptance criteria

1. All actual modules compile in the same final commit, with standard Lean kernel axioms only and no placeholders.
2. Prove the actual adjoint representation, its first/second/third Haar moments (including arbitrary singular bases and their sharp pair marginal bound), and calibration orthogonality for the genuine symmetric cubic residual.
3. Verify the norming-site contraction, the identification of the Haar variance with the actual Gram variance, and the pointwise cubic norm inequality. Discharge `ActualCalibrationGate` without assumptions of moment or orthogonality conclusions.
4. State and prove the unconditional full all-copy norm theorem, including the operator-norm and mixed-input equivalence for the actual channel.
5. Audit the final main theorem and all dependencies, and require green CI on the exact final commit before any full Lean Verified claim, merge or release.

Latest code checkpoint: `b11a940a9f59b5e6007ebffa3044d88a9167b7c0`. [Most recent completed audited modules](https://github.com/vexpaer/justsomepaper/actions/runs/47859644481). The certified count refers only to successful module checkpoints above. Earlier failed builds and pending corrections are not counted.
