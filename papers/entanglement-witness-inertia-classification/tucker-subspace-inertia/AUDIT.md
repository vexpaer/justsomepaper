# Independent mathematical and finite audit

The uniform image-dimension proof uses the dense Tucker chart: core variables independent, one-outside rows independent over observed core, each multi-outside entry rationally determined by restricted subtensor contractions. A row need not be uniquely recoverable for unequal rank caps. The maximal extension preserves every single-outside profile and core, so the count formula proves the full general nested-profile law. The simpler removal/saturation proof is deliberately restricted to equal caps among modes with outside indices; the paper includes the exact counterexample to unrestricted removal.

The earlier Borel-projection theorem supplies necessity and compactness supplies sufficiency; padding the kernel attains the requested positive count. The next-rank theorem uses strict image enlargement under translating by projected product tensors and generic avoidance through one point outside the cone. All rank-two core patterns are classified analytically, with the five-cell pattern dominated by a face; the four budgets cover every case.

Reproduce in this directory with Python 3 and NumPy:
- python verify.py: 6,540 exact modular Jacobian rank checks and 82,204 equal-cap saturation checks.
- python verify_profiles.py: 43,578 additional exact modular ranks and 870,088 general profile identities, including unequal caps and four factors.
- python verify_rank2.py: 19,899 exact budget equalities for caps 0..5 in each mode.

Together: 50,118 modular ranks and 972,191 combinatorial identities (1,022,309 total). Modular ranks confirm the analytic rank upper bound at selected finite-field chart points; they are not a proof for arbitrary dimensions. No Lean or external referee review.
