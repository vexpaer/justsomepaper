# Lean development status — 2026-12-07

**140 distinct audited theorems verified across successful module checkpoints.** This is a modular verification record, not a claim that the full paper or the current combined branch builds. The latest development includes additional proof candidates under CI. No change to the mathematical v1.0.0 release or main branch.

## Verified scope

| Module | Audited theorems | Successful CI |
| --- | ---: | --- |
| QutritCore | 51 | [Core audit in monogamy job](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| QutritMonogamy | 36 | [Monogamy](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009592) |
| QutritTensor | 13 | [Tensor](https://github.com/vexpaer/justsomepaper/actions/runs/47827258322/job/146656671332) |
| QutritInvariant | 11 | [Invariant](https://github.com/vexpaer/justsomepaper/actions/runs/47826475969/job/146654009068) |
| QutritCalibration | 8 | [Calibration](https://github.com/vexpaer/justsomepaper/actions/runs/47828311046/job/146660267631) |
| QutritMoment | 14 | [Moment](https://github.com/vexpaer/justsomepaper/actions/runs/47828595879/job/146661226012) |
| QutritHaar | 7 | [Haar](https://github.com/vexpaer/justsomepaper/actions/runs/47829469005/job/146664234896) |
| **Total** | **140** | |

- Core: exact finite identities, Casimir quadratic form, scalar centered cubic inequality, calibrated integration gate under moment hypotheses, arbitrary-copy Choi kernel and complex Gram/isometry identities, and equality of attained complex triple-product and Gram product-tester maxima.
- Monogamy: finite-subset Bell contraction bound, filtering, witness counting, compactness, actual reduced-density quadratic forms, and the variance bound `1/4+9ε/8` for a pure state with maximally mixed reference.
- Tensor: actual determinant trilinear form, attained squared injective norm, equality with the Gram maximum, grouped-copy splitting and supermultiplicativity.
- Invariant: exact root/weight elimination for cubic infinitesimal invariants in explicit complex matrix coordinates, with the two trace cycles on the basis. Extension to arbitrary traceless matrices is a candidate.
- Calibration: finite epsilon-contraction identities for the determinant and its derivative.
- Moment: weighted Cauchy–Schwarz and sharp centered signed cubic bound from the stated tensor marginal and pair quadratic hypotheses.
- Haar: entrywise averaging of an integrable real matrix group representation, and orthogonal projection onto a prescribed two-dimensional invariant space. This is a general conditional projection theorem, not an instantiated SU(3) computation.

Lean 4.36.0 and pinned Mathlib. The successful module CI jobs check listed kernel dependencies against the standard allowance (propext, Classical.choice, Quot.sound). Counts refer to distinct named audited results, not a percentage of the main theorem.

## Elementary alternative to quantum de Finetti

For a set S of physical qutrit sites, let the matching count m(a,b) be the number of j in S with b_j = a. Along the three possible matching values at a fixed site j, the sum of the matching counts is |S|+2. Weighted Cauchy–Schwarz bounds each squared Bell contraction by (|S|+2) times the squared amplitudes divided by their matching counts. Summing over j cancels the denominators. Thus the summed unnormalized Bell expectations are bounded by (|S|+2) times the global squared norm.

For reference marginal I/3, a unit tester yields filtered squared norm 1/3. Finite witness counting and compactness give a site at which all unit testers have expectation at most 1/3+ε. The actual reduced-density and purity bridge yields the variance estimate above. It remains to identify this expression with the calibrated Gram of an extremizing triple.

## Remaining work

- Finish the candidate one-copy/parity tensor lemmas and Banach diagonal maximizer proof, and derive the exact odd/even norm recurrence (not merely parity symmetry).
- Connect actual SU(3) conjugation to infinitesimal invariance; instantiate the Haar projections, second and third moment tensors, their marginals and the arbitrary-basis Casimir estimate.
- Establish calibration orthogonality and the bridge from actual maximizing triples to the calibrated Gram and verified site-variance estimate.
- Prove the operational channel maximum-output-norm equivalence and assemble an unconditional all-copy main theorem.

Run `lake build QutritCore` and the individual module targets followed by matching Audit files. Candidate modules should not be treated as verified until their specific CI build and axiom audit both pass.
