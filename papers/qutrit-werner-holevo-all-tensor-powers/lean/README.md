# Lean development status — 2026-12-07

**204 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

| Module | Audited theorems | Successful CI |
| --- | ---: | --- |
| Core | 51 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Monogamy | 36 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Tensor | 30 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100293) |
| Invariant | 12 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832855017/job/146675987808) |
| Calibration | 8 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828311046/job/146660267631) |
| Moment | 14 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828595879/job/146661226012) |
| Haar | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100138) |
| Banach | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100214) |
| Channel | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635214) |
| Parity | 15 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635910) |
| Extremal | 11 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832578014/job/146675015778) |
| **Total** | **204** | |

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

## Active candidates (not counted as verified)

- QutritEven: concrete Euclidean trilinear map and unconditional odd-to-even squared recurrence. Earlier CI failed on dependent index transport and evaluation continuity; latest correction is queued.
- QutritGram: actual site Gram, centered partial traces and exact variance bridge. The last checked error was a redundant tactic; its removal awaits CI.
- QutritLie: derivation of infinitesimal invariance from genuine unitary conjugation via matrix exponential curves. Local norm/continuous linear-map elaboration repairs await CI.
- QutritUnitary and extended QutritHaar: genuine compact U(3) Haar probability measure and projection using left invariance alone. The old inversion-invariance typeclass scope has been narrowed; CI pending.
- QutritHermitian: explicit normalized traceless Hermitian basis and complex completeness. The latest coercion repairs await CI.
- QutritCubicSplit: finite double-epsilon kernel decomposition and scalar partial-trace constraints on symmetric cubics.
- QutritStationarity: actual arbitrary-site splitting and M(T)=2PG contraction for the norming triple.
- QutritAssembly: exact determinant and Rayleigh conclusions conditional on `ActualCalibrationGate`, using the actual extremal triple and the near-separable variance estimate. This is **not** the unconditional theorem, even if it compiles.

## Full-paper verification acceptance criteria

1. All actual modules compile in the same final commit, with standard Lean kernel axioms only and no placeholders.
2. Prove the actual adjoint representation, its first/second/third Haar moments (including arbitrary singular bases and their sharp pair marginal bound), and calibration orthogonality for the genuine symmetric cubic residual.
3. Verify the norming-site contraction, the identification of the Haar variance with the actual Gram variance, and the pointwise cubic norm inequality. Discharge `ActualCalibrationGate` without assumptions of moment or orthogonality conclusions.
4. State and prove the unconditional full all-copy norm theorem, including the operator-norm and mixed-input equivalence for the actual channel.
5. Audit the final main theorem and all dependencies, and require green CI on the exact final commit before any full Lean Verified claim, merge or release.

Latest code checkpoint: `849b3493a2d58e330d3a653f2a34a49df69e296c`. [Latest CI](https://github.com/vexpaer/justsomepaper/actions/runs/47837461200). The queue includes earlier attempts; successful checkpoints above are the only results certified in this document.
