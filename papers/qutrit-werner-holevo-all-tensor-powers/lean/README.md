# Lean development status — 2026-12-07

**255 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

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
| **Total** | **255** | |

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

## Active candidates (not counted as verified)

- QutritLie: replaced the norm-sensitive exponential calculus with an elementary unitary Cayley polynomial certificate; real-axis polynomial equality gives the infinitesimal invariance equations. Initial errors have been diagnosed and a repair committed; latest CI pending.
- QutritHermitian: explicit normalized traceless Hermitian basis and complex completeness; repaired reconstruction and adjoint coercion, awaiting CI.
- QutritCubicSplit: finite double-epsilon kernel decomposition and scalar partial-trace constraints; explicit symmetry rewrites submitted.
- QutritStationarity: actual arbitrary-site splitting and M(T)=2PG identity; latest corrections to dependent equivalence and stationary row cases awaiting CI.
- QutritAdjoint: real orthogonal adjoint monoid homomorphism and its tensor square/cube, continuity and genuine Haar integrability.
- QutritPhase: determinant-twisted one-row cubic Haar orthogonality to constants and entrywise quadratic coefficients, using a diagonal unitary phase. Extension to general separately symmetric residual remains necessary.
- QutritAssembly: exact determinant and Rayleigh conclusions conditional on `ActualCalibrationGate`. Not the unconditional main theorem.
- QutritOperator: actual L2 operator norm and all PSD trace-one inputs, using Mathlib's PSD rank-one decomposition, submitted for CI.

## Full-paper verification acceptance criteria

1. All actual modules compile in the same final commit, with standard Lean kernel axioms only and no placeholders.
2. Prove the actual adjoint representation, its first/second/third Haar moments (including arbitrary singular bases and their sharp pair marginal bound), and calibration orthogonality for the genuine symmetric cubic residual.
3. Verify the norming-site contraction, the identification of the Haar variance with the actual Gram variance, and the pointwise cubic norm inequality. Discharge `ActualCalibrationGate` without assumptions of moment or orthogonality conclusions.
4. State and prove the unconditional full all-copy norm theorem, including the operator-norm and mixed-input equivalence for the actual channel.
5. Audit the final main theorem and all dependencies, and require green CI on the exact final commit before any full Lean Verified claim, merge or release.

Latest code checkpoint: `6a7fb8839a5312167513e826b7d22a0c01e0445e`. [Latest CI](https://github.com/vexpaer/justsomepaper/actions/runs/47849517803). The certified count refers only to successful module checkpoints above. Earlier failed builds and pending corrections are not counted.
