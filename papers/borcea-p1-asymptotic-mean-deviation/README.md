# Asymptotic Borcea p=1 mean deviation conjecture

**Proof status (December 24, 2026): repaired mathematical proof for every degree n ≥ 10^3500, all offsets covered.** [Consolidated 14-page proof](paper.pdf) · [TeX](paper.tex). Author: Ximing Wang. **Provisional O.W.L. A/73 for the independent repaired asymptotic proof**, not a first-proof or full all-degree claim; [assessment](RATING.md) and [priority record](PRIORITY.md).

The December 8 draft contained gaps. The final [intermediate-offset proof](medium-offset.pdf) now closes 1/2000 ≤ r ≤ 40, including the singular near-unit regime. A loss-sensitive centered-product estimate compares an error proportional to L/m with the exact upper loss L, rather than using a fixed absolute tolerance that fails as L tends to zero. Together the five companion proofs cover every normalized offset:

- [Analytic repairs / outer root](analytic-repair.pdf) · [TeX](analytic-repair.tex) — geometric median, reciprocal estimates, scalar logarithmic maximum, outer r>n/2.
- [Small-offset proof](small-offset.pdf) · [TeX](small-offset.tex) — 0<r≤1/2000, exact 734-center Gaussian certificate; r=0 by convex majorization.
- [Uniform large offset](large-offset.pdf) · [TeX](large-offset.tex) — 40≤r≤(n−1)/10^8.
- [Macroscopic proof](macroscopic-offset.pdf) · [TeX](macroscopic-offset.tex) — (n−1)/10^8≤r≤n/2.
- [Intermediate closure](medium-offset.pdf) · [TeX](medium-offset.tex) — 1/2000≤r≤40. New endpoint tail, Gaussian and linear dichotomy, exact loss comparison.

Reproduction: run `python verify/check_analytic_repair.py`, `python verify/gaussian_grid.py`, `python verify/check_large.py`, `python verify/check_macro.py`, and `python verify/check_medium.py`. All five replays passed; final checker contains 758 exact rational comparisons including 360 centered-product identities and 360 zero-linear-term checks. These check the constants and algebra, not an empirical proof. The five rigorous arguments are assembled in the current paper.

## Historical record and formalization

- [December 8 public claim](https://github.com/vexpaer/justsomepaper/commit/91e824fa69072b936d1edff4b1932caebfd85c03), [historical Lean v1.0.0 release](https://github.com/vexpaer/justsomepaper/releases/tag/borcea-p1-asymptotic-mean-deviation-lean-v1.0.0), [historical Zenodo archive](https://doi.org/10.5281/zenodo.25126306), unchanged.
- [Lean library](lean/README.md): historical assembly conditional on analytic inputs; newly repaired proof **not fully Lean-formalized**. No new release or Zenodo modification.
- [Teng Zhang's later all-degree claim](https://hexagonmath.org/2612.04066v1), December 18. Stronger scope; full proof priority is not established by the earlier date of our incomplete draft. The proof here is for asymptotic degree only and is not an assertion of the stronger all-degree theorem or external peer-review acceptance.
