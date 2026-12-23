# Asymptotic Borcea p=1 mean deviation conjecture — proof audit

**Status (2026-12-24): Pending full proof and priority review.** The original December 8 claim for degrees n ≥ 10^3500 is preserved, with concrete mathematical repairs in the December 24 supplement. This is not withdrawal of that research route, and does not certify the full theorem.

## New verified mathematical steps
- [Analytic Repairs (PDF)](analytic-repair.pdf) · [LaTeX](analytic-repair.tex): the outer-root regime n ≥ 2000, r > n/2 via a fixed point and quadratic Rouché; quadratic geometric-median product suppression; explicit reciprocal-moment bounds; a uniform sharp small-offset kernel at both endpoints; and the exact scalar logarithmic maximum.
- [Corrected main manuscript](paper.tex): conjugate projection, zero-offset exclusion, repaired local inequalities and Case 2 ratio estimate. Remaining intermediate and large-offset contour, near-unit-root and directed interval-certificate closure steps still need independent verification.
- [Exact arithmetic replay](verify/check_analytic_repair.py): `python verify/check_analytic_repair.py`. The replay checks constants, not the full analytic argument.

## Historical record and formalization
- [December 8 public commit](https://github.com/vexpaer/justsomepaper/commit/91e824fa69072b936d1edff4b1932caebfd85c03), [original Lean release](https://github.com/vexpaer/justsomepaper/releases/tag/borcea-p1-asymptotic-mean-deviation-lean-v1.0.0), [Zenodo archive](https://doi.org/10.5281/zenodo.25126306) (unchanged).
- [Lean library](lean/README.md): 357 declarations, 68 audited in the historical v1.0.0 library. Its regime assembly is conditional on the analytic certificates; the new repairs are not Lean-formalized. The CI badge is not evidence of unconditional full proof.
- [Later full-range claim by Teng Zhang](https://hexagonmath.org/2612.04066v1), posted December 18. The publication sequence establishes chronology of claims, not priority of a correct proof.
- [Priority audit](PRIORITY.md) · [Rating audit](RATING.md) · [Historical numerical replay](verify/verify_all.sh). Historical replay does not establish the remaining analytic assumptions.

## Complete small-offset regime (December 24)

[Proof PDF](small-offset.pdf) · [TeX](small-offset.tex) · [exact rational certificate](verify/gaussian_grid.py). No normalized counterexample is possible for n ≥ 10^3500 and 0 < |a−b| ≤ 1/2000. This replaces Theorem 54's incomplete log-decay references and 4D hardware-rounded Gaussian test with a self-contained argument and 734 outward integer complex polynomial enclosures, plus exact scalar margin checks. The previous outer-root theorem also remains valid. Other regimes and actual proof priority are Pending; the new small-offset argument is not Lean-formalized. The original release and Zenodo remain unchanged.

## Uniform large-offset range (December 24)

[Proof PDF](large-offset.pdf) · [TeX](large-offset.tex) · [exact scalar replay](verify/check_large.py). The entire interval 40 ≤ |a−b| ≤ (n−1)/10^8 is now excluded uniformly, via a global exponential tail, log derivative and second-moment estimates, and reuse of the rigorous small-offset Gaussian certificate. The older test on a finite set of offsets does not establish the rest of the interval. Together with previous outer-root and small-offset closures, the remaining ranges are (1/2000,40) and ((n−1)/10^8,n/2]. No full proof or Lean claim; historical archives unchanged.

## Entire large-offset regime now closed (December 24)

[Macroscopic closure PDF](macroscopic-offset.pdf) · [TeX](macroscopic-offset.tex) · [exact scalar replay](verify/check_macro.py). The remaining (n−1)/10^8 ≤ r ≤ n/2 regime is proved by a quantitative falling-factorial Laplace nonvanishing lemma and uniform approximation via the Grace–Walsh–Szegő coincidence theorem. Combined with the previous large-offset range and outer-root theorem, **all r ≥ 40 are now excluded**. The only remaining range for the original asymptotic claim is 1/2000 < r < 40; the full proof and priority remain Pending. No new Lean claim.
