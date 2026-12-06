# Howard's Conjecture for General Stratified Parallel Shear Flows

**Author:** Ximing Wang.

**Mathematical status:** provisional proof candidate for high-wavenumber decay of unstable growth rates in the general finite-interval stably stratified Taylor–Goldstein problem, under the manuscript hypotheses. Prior review identified potential priority for the general scope; neither global priority nor peer-reviewed correctness is established. **Lean status: partial formalization only.** Present code covers finite-sum algebraic and variational bounds. Continuous equation, Sobolev compactness, critical-layer blow-up and Bessel exclusion are not formalized.

- [Howard (1961), Note on a paper of John W. Miles](https://doi.org/10.1017/S0022112061000317), p. 511.
- Prior special-flow work: [arXiv:physics/0510114](https://arxiv.org/abs/physics/0510114); [Subbiah–Ganesh (2009)](https://doi.org/10.1007/S12044-009-0012-5).
- [PDF](paper.pdf), [TeX](paper.tex), [unaltered original delivery](original.zip).
- Run `lake build` and `python3 verify_howard_conjecture.py` (Lean 4.36.0). The [CI build and independent finite checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/47043984922).

## Mathematical progress (2026-12-06)

[Direct integral proof of critical-layer exclusion](critical-layer-exclusion.md): constructs a zero-free decaying solution using a principal-power integral and ordinary ODE reduction of order. It handles the full line, both half-lines with arbitrary endpoint, and the unstratified limiting case, without Bessel connection or zero theorems. The supplement also clarifies the empty-mode supremum and finite-endpoint trace argument. The original PDF and provisional mathematical status are unchanged; this supplement is not yet formalized.

## Remaining Lean work

1. Define the continuous Taylor–Goldstein boundary value problem and unstable eigenmodes.
2. Establish transformed identities and uniform energy/localization estimates.
3. Prove compactness, nontrivial critical-layer limits and limiting equation.
4. Formalize the direct integral exclusion (or the original Bessel route) on the full line and half-lines, derive the growth-rate limit, and audit the main theorem's axioms.

Imported on 2026-12-03 by explicit author request before completion of Lean. Original claims retained in the archive; this README states reviewed scope.
