# Exact additive-monoid patterns of normal unitary-orbit amplification

**Ximing Wang — South China University of Technology** · 2027-01-01

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Proof audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md)

For a fixed normal pair (A,B), let (d_h) be the operator-norm distance between their unitary similarity orbits after (h) equal direct sums. Every threshold set, with (0) adjoined, is additive. We prove the converse: **every additive submonoid of nonnegative integers is such a threshold set**. For generators (k_ige2), an order (9\sum_i k_i) diagonal pair has (d_h^2=27/13) exactly at positive monoid members and (d_h^2>27/13) elsewhere, with a nonmember gap at least (c/h) for one fixed pair.

In particular order 18 admits infinite strict odd/even alternation; this answers the first question in the Open Questions section of Esa's December 2026 preprint. Further, in an infinite UHF tail the same threshold is attained exactly when its supernatural number is divisible by the gcd of the generators. No claim is made about the infimum in nondivisible infinite UHF algebras.

The new proof uses exact scalar equalization, finite-spectral relative trace interpolation, and a global deformed trace certificate with dimension-free normalized Hilbert–Schmidt coercivity. It credits Esa's initial finite normal counterexample and reference certificate, and the preceding three-point and spectral-splitting work. A new [order-twelve supplement](order-twelve/paper.pdf) reduces the fixed-pair infinite-alternation example and the upper bound on the smallest counterexample order from 18 to 12 using a fourth exact spectral constraint. The minimum itself, full simple spectra and uniform nonmember gaps remain outside scope.

The [order-nine supplement](order-nine/paper.pdf) reduces the fixed-pair infinite-alternation construction further to order 9. A zero-leading-cross fourth spectral direction, dual color quantization and two-scale relative trace coercivity preserve the strict c/h odd gap. This is a new upper bound, not a minimality claim.

## Reproduction
Run `python trace_quotient.py` and `python monoid_tangent.py` with Python 3. Both are exact integer/rational checks of the new finite identities and constructions, not a substitute for the analytic proof. See [verification.log](verification.log) and [SHA256SUMS](SHA256SUMS). Build the TeX twice using standard LaTeX with amsmath, amsthm and hyperref. The prior exact rigidity and Gram input is available in the pinned source linked in the paper; this project does not redistribute that archive.

Mathematical proof internally reviewed, priority provisional. No external peer-review claim.

## Scoped Lean verification
The [Lean 4.36.0 development](lean/) covers the additive-monoid algebra, cyclic trace identities, finite order-nine/order-twelve matching certificates, the general integer matching model, 3-by-3 reference-matrix identities, and Phase 3 scalar square completion, quartic/commutator identities, polar scalar inequalities, conditional Schur graph residual/pullback, and conditional coercivity/nonmember-gap algebra. The exact Phase 3 source snapshot [04981500](https://github.com/vexpaer/justsomepaper/commit/049815009e1bbb99fd96311f79fb02b4b5b1d03f) passed [branch CI run 53202619616](https://github.com/vexpaer/justsomepaper/actions/runs/53202619616), auditing 64 named theorems with only standard axioms, no banned tokens or audit-output warnings; build emitted module-system migration warnings. The prior 51-theorem phases passed [main CI run 53201329831](https://github.com/vexpaer/justsomepaper/actions/runs/53201329831). Phase 3 main CI pending. These results do not formalize the complete analytic deformation, establish the hypotheses of global unitary-orbit coercivity, prove the infinite alternating-distance theorem, or formalize UHF attainment. No whole-paper verification claim.
