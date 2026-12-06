# Howard's Conjecture for General Stratified Parallel Shear Flows

**Author:** Ximing Wang.

**Mathematical status:** provisional proof candidate for high-wavenumber decay of unstable growth rates in the general finite-interval stably stratified Taylor–Goldstein problem, under the manuscript hypotheses. Prior review identified potential priority for the general scope; neither global priority nor peer-reviewed correctness is established. **Lean status: substantial partial continuum formalization on this development branch; not end-to-end verified.** The classical eigenmode model, physical Howard energy identity, arbitrary real-power jet identities, rotated-sector positivity, real tail obstruction and local cutoff energy inequality pass the continuum build at [f4ea362](https://github.com/vexpaer/justsomepaper/actions/runs/47641288665), with only standard Lean axioms. Newer extensions must be checked against their own CI runs. The final high-wavenumber theorem is not yet derived.

- [Howard (1961), Note on a paper of John W. Miles](https://doi.org/10.1017/S0022112061000317), p. 511.
- Prior special-flow work: [arXiv:physics/0510114](https://arxiv.org/abs/physics/0510114); [Subbiah–Ganesh (2009)](https://doi.org/10.1007/S12044-009-0012-5).
- [PDF](paper.pdf), [TeX](paper.tex), [unaltered original delivery](original.zip).
- Run `lake build` and `python3 verify_howard_conjecture.py` (Lean 4.36.0). The [CI build and independent finite checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/47043984922).

## Mathematical progress (2026-12-06)

[Direct integral proof of critical-layer exclusion](critical-layer-exclusion.md): constructs a zero-free decaying solution using a principal-power integral and ordinary ODE reduction of order. It handles the full line, both half-lines with arbitrary endpoint, and the unstratified limiting case, without Bessel connection or zero theorems. The supplement also clarifies the empty-mode supremum and finite-endpoint trace argument. The original PDF and provisional mathematical status are unchanged; this supplement is not yet formalized.

## Alternative direct proof and remaining Lean work

The [sector-positive limiting exclusion](continuum/sector-positive-exclusion.md) avoids Bessel functions. More substantially, the [direct finite-cover proof](continuum/direct-finite-cover-proof.md) avoids the entire critical-layer limit, using local real powers, rotated coercivity, cutoffs, and compact finite covers. These are analytical proof candidates, not new priority or end-to-end verification claims.

The development code is [HowardContinuum.lean](continuum/HowardContinuum.lean). Remaining tasks:

1. Complete and audit the physical arbitrary-power flux and complex-to-real coercivity bridge.
2. Instantiate the local cutoff estimate using the profile-dependent local exponent, residual smallness, and continuous closed-interval extensions.
3. Derive the uniform gap and energy bounds; construct a finite family of cutoffs from compactness of the active set.
4. Instantiate the finite-cover assembly and derive the full high-wavenumber decay theorem directly from `UnstableMode`. Audit its axioms and CI before marking complete.

Imported on 2026-12-03 by explicit author request before completion of Lean. Original claims retained in the archive; this README states reviewed scope.
