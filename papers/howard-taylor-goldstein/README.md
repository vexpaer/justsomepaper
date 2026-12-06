# Howard's Conjecture for General Stratified Parallel Shear Flows

**Author:** Ximing Wang.

**Mathematical status:** the full classical finite-interval Taylor–Goldstein high-wavenumber decay theorem under the stated profile hypotheses is proved by the alternative direct finite-cover argument and checked in Lean. The original manuscript is preserved; global priority and peer-reviewed acceptance are not established.

**Lean status: end-to-end Lean verified (2026-12-06).** The theorem `HowardContinuum.howard_end_to_end (P : Profile) : HowardStatement P` is compiled without placeholders, with only `propext`, `Classical.choice` and `Quot.sound`. [Successful full build and enforced axiom audit, edfd0d56](https://github.com/vexpaer/justsomepaper/actions/runs/47646459893).

- [Howard (1961), Note on a paper of John W. Miles](https://doi.org/10.1017/S0022112061000317), p. 511.
- Prior special-flow work: [arXiv:physics/0510114](https://arxiv.org/abs/physics/0510114); [Subbiah–Ganesh (2009)](https://doi.org/10.1007/S12044-009-0012-5).
- [Original PDF](paper.pdf), [TeX](paper.tex), [unaltered original delivery](original.zip).
- [Complete Lean source](continuum/HowardContinuum.lean), [direct finite-cover proof](continuum/direct-finite-cover-proof.md), [build instructions](continuum/README.md).

## Verified statement

For every profile with positive depth, twice continuously differentiable velocity and positive density on the closed physical interval, and continuous nonnegative stratification, for every epsilon > 0 there is a threshold K such that every classical unstable mode of wavenumber k >= K satisfies k * Im(c) < epsilon. The mode is defined by the actual second-order Taylor–Goldstein residual, closed-interval regularity, homogeneous boundary values, and interior nontriviality. This quantifier formulation avoids the supremum of an empty mode set.

## Proof route

The checked proof derives the physical Howard energy identity and positive mass, uniform phase-gap bounds, arbitrary real-power transformations, rotated-sector coercivity, local cutoff energy inequalities, and a finite cover of the active set. It concludes directly from the original unstable-mode assumptions. No critical-layer compactness, Bessel exclusion, or extra spectral hypothesis is required.

The historical [direct integral critical-layer supplement](critical-layer-exclusion.md) and [sector-positive limiting exclusion](continuum/sector-positive-exclusion.md) are independent alternative arguments; their complete original routes are not claimed to be formalized. The parent pure-Lean finite-sum package remains separate.

Imported on 2026-12-03; full continuum proof verified on 2026-12-06.
