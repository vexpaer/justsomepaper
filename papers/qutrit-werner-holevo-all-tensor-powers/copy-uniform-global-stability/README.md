# Copy-uniform global stability of qutrit determinant and Werner–Holevo optimizer rigidity

**Ximing Wang, South China University of Technology** — January 1, 2027.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md)

The prior local stability theorem did not establish a uniform entrance threshold as copy count grows. This supplement proves one exists, through an approximate calibration, exact mean-preserving encoding composition, minimal-length compactness in dimension at most 729, and exact factorization of near-top stationary vectors.

* Every even diagonal near-optimizer enters the Bell-product neighborhood at a copy-independent (existential) threshold; the infidelity is at most (32/15) times the normalized diagonal deficit there. A global linear bound with a uniform finite constant follows.
* The two-site dichotomy is explicit: at squared diagonal deficit Δ≤10⁻⁷, each pair has either trace distance ≤40√Δ from I₉/9 or Bell expectation ≥1−10⁶Δ. Large pairs form a matching.
* All even near-maximizing triples and orthogonalized odd near-maximizing triples now obey the previously local dimension-independent conclusions at copy-independent thresholds. Arbitrary mixed even inputs enter the Bell-product neighborhood and obey the lower output deficit coefficient 127/256. Odd mixed inputs are at uniform O(√deficit) trace distance from an exact maximizing input, and separable overlap/independently twirled relative entropy have corresponding global robustness bounds.
* Explicit local constants are retained; **no numerical value of the new global entrance threshold** is claimed. No new copy norm, higher local dimension, external review, Lean theorem or release.

Run `python3 verify.py` using SymPy 1.14.0 for 5,910 exact checks. The analytic compactness and stationarity proof, not the finite checks, establishes uniformity.

## Effective entrance threshold (same day)

[Appendix PDF](effective-threshold.pdf) · [Source](effective-threshold.tex) · [Audit](EFFECTIVE-AUDIT.md). Effective-threshold appendix: a fixed-dimensional degree-four polynomial obstruction, direct Jordan-preserver classification and the explicit Jeronimo–Perrucci–Tsigaridas algebraic minimum bound give squared deficit threshold Δ*=2^(−2^43002) and diagonal deficit e₀=Δ*/4. This astronomically small bound is rigorous, not practical or sharp. 6,598 exact auxiliary checks. No new norm, Lean or O count; O/93 retained.

## January 1: elementary effective threshold

[Supplement](../elementary-global-threshold/paper.pdf) · [Audit](../elementary-global-threshold/AUDIT.md). Elementary effective threshold: the squared diagonal-deficit entrance bound improves from Δ*=2^(−2^43002) to Δ*=10^−90 (absolute entrance e₀=10^−90/4), uniformly for every even copy count. A degree-four Haar frame and quantitative product-subspace / 3×3 unitary-preserver estimates replace the semialgebraic separation step. 6,561 exact covariance entries and rational constant checks; the estimate is conservative, not sharp. No new norm, Lean, external review or O admission; O/93 retained.
