# Lean development status — 2026-12-07

This development branch has a **71-theorem verified checkpoint** (51 core and 20 Bell-monogamy theorems), on commit `c850405b31060e849807a67d834560c4fe2e9473`, verified by the [monogamy matrix job](https://github.com/vexpaer/justsomepaper/actions/runs/47821299136). The invariant job is separate and was still running at the time of this update. No full-paper formalization claim is made.

## Verified scope

- QutritCore: exact finite identities, Casimir quadratic form, scalar centered cubic inequality, calibrated integration gate under moment hypotheses, arbitrary tensor-copy Choi kernel and complex Gram/isometry identities, and the exact equality of the attained complex triple-product squared maximum and the Gram product-tester maximum.
- QutritMonogamy: the finite-subset Bell contraction inequality, filtering against a maximally mixed reference, finite witness counting, compactness of the unit tester sphere, and the uniform existence of a site with every normalized tester expectation bounded by 1/3 + epsilon.

The project uses Lean 4.36.0 and pinned Mathlib. The CI checks each listed theorem's kernel dependencies against the standard allowance (propext, Classical.choice, Quot.sound).

## New proof route: eliminate the quantum de Finetti dependency

For any set S of physical qutrit sites, define the matching count m(a,b) = number of j in S with b_j = a. For the unnormalized Bell contraction on j, fix the other coordinates of b. Along the three possible matching values a the sum of the matching counts is exactly |S|+2: the j-th site contributes 3 and each other site contributes 1. Weighted Cauchy–Schwarz bounds the squared contraction by (|S|+2) times the sum of the individual squared amplitudes divided by their matching counts. Summing over j counts each basis amplitude m times, cancelling the denominator. Thus the sum of unnormalized Bell expectations is at most (|S|+2) times the global squared norm.

If the reference marginal of Psi is I/3, filtering with a unit tester psi has squared global norm 1/3. Therefore for each fixed tester the sum of its reference–site expectations over S is at most (|S|+2)/3. For any finite tester family, the number of sites violating 1/3+epsilon for at least one family member is bounded by the family cardinality times 2/(3 epsilon). Compactness and a uniform Lipschitz estimate extend this to all unit testers. The theorem `pure_state_good_site` formalizes this conclusion.

The subsequent candidate density and purity bridge identifies these expectations with actual reduced-density quadratic forms and derives the manuscript's variance bound 1/4+9 epsilon/8. It remains subject to CI confirmation.

## Remaining work

- Verify the candidate density/purity extension and identify its variance expression with the manuscript's calibrated Gram.
- Verify QutritInvariant: exact weight-zero elimination showing the cubic infinitesimal invariants lie in the two trace-cycle span, with complex matrix commutator coordinates. Then connect SU(3) conjugation invariance to infinitesimal invariance and Haar projection; establish the sharp signed third-moment estimate and calibration.
- Define the true regrouped determinant injective norm, prove its elementary parity and supermultiplicativity properties, and connect actual maximizing triples to the calibrated Gram.
- Prove the actual operational channel maximum-output-norm equivalence and combine every step into an unconditional all-copy main theorem.

No change to the mathematical v1.0.0 release. Run `lake build QutritCore`, `lake build QutritMonogamy`, `lake build QutritInvariant` and the matching Audit files to check individual scopes.
