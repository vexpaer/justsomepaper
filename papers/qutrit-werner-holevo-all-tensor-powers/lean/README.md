# Lean development status — 2026-12-07

**192 distinct named theorems have passed module builds and kernel axiom audits at successful checkpoints.** The full paper is not yet formalized, and the latest combined branch is not certified green. No change to main or the mathematical release.

| Module | Audited theorems | Successful CI |
| --- | ---: | --- |
| Core | 51 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Monogamy | 36 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| Tensor | 30 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100293) |
| Invariant | 11 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009068) |
| Calibration | 8 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828311046/job/146660267631) |
| Moment | 14 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47828595879/job/146661226012) |
| Haar | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100138) |
| Banach | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47830293744/job/146667100214) |
| Channel | 9 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635214) |
| Parity | 15 | [CI](https://github.com/vexpaer/justsomepaper/actions/runs/47832178572/job/146673635910) |
| **Total** | **192** | |

## Verified scope and boundaries

- Actual grouped determinant tensor and its attained squared maximum; supermultiplicativity, parity symmetry and single-copy value.
- Uniform good-site variance bound using elementary Bell monogamy and compactness, for pure states with maximally mixed reference.
- Coordinate infinitesimal invariant classification; determinant/derivative epsilon contractions; finite sharp cubic bound conditional on the stated marginal and pair quadratic hypotheses.
- Haar averaging projections onto specified invariant spaces of dimensions zero, one and two. Actual SU(3) instantiation remains necessary.
- Banach diagonal maximization for continuous symmetric complex trilinear forms with an attained norm in a proper Hilbert space.
- Actual Werner–Holevo entrywise channel and pure-input Rayleigh maximum equal to the squared determinant maximum divided by 2^n; the spectral operator-norm connection remains.
- Last-site three-column splitting, alternating six-term diagonal expansion, AM–GM upper bound, sharp lower bound, and exact odd-to-even squared recurrence conditional on diagonal attainment.

## Active candidates, not counted above

- QutritEven: concrete Euclidean trilinear map, application of Banach, and unconditional odd-to-even recurrence.
- QutritExtremal: stationarity and automatic orthogonality of odd norming triples; maximally mixed reference and good-site variance.
- QutritInvariant: extension of the checked coordinate classification to arbitrary traceless matrices.

## Remaining main-theorem work

Verify these active candidates; identify the calibrated Gram with the actual extremal-state marginals; instantiate the SU(3) Haar and adjoint moment estimates, including calibration orthogonality; connect the output Rayleigh maximum with the operator norm and assemble the all-copy theorem. All audited results use Lean 4.36.0 and pinned Mathlib, with only the standard kernel axioms allowed. Do not infer a percentage of proof completion from theorem counts.
