# Geodesic three-vortex relative equilibria on the hyperbolic plane (Round 91)

**Status:** provisional first located proof candidate; scoped algebraic Lean formalization.

## Contribution
- Universal bipartite tangent Jacobian and characteristic polynomial factorization.
- Corrected isosceles threshold and fixed-equilibrium condition, with exact counterexample to Montaldi–Nava-Gaxiola Theorem 14 at cosh(u)=7/6, strengths (1,-1,1). Independently evaluated from the tangent blocks: Lambda=4111488/405769 > 0, while their A=83319845/314928 > 0.
- Claimed universal fixed-equilibrium instability and general rotating-family spectral interval/resonance law.

## Priority and scope
[Montaldi & Nava-Gaxiola (2014), §3.2](https://arxiv.org/abs/1403.2138v2) leaves the general three-length case open; Eq. (23) and Theorem 14 are prior claims addressed here. [Nava-Gaxiola (2013), thesis](https://eprints.maths.manchester.ac.uk/2022/) and [Borisov, Mamaev & Bizyaev (2018)](https://doi.org/10.1134/S1560354718050106) are relevant prior work. The full 2018 paper was not accessible in this review; priority remains provisional. Hwang & Kim (2009, 2013) previously classified configurations.

No matching public Lean project located by GitHub/web keyword searches (Hyp3VGeodesic, hyperbolic three-vortex geodesic stability). The manuscript reports Lean 4.36.0, 16/16 build jobs, 49 theorems/lemmas, no sorry/admit, core axioms only. No independent recompilation at import.

Lean proves rational/integer algebraic statements. The real hyperboloid ODE, Jacobian derivation and actual spectrum-to-orbital stability bridge are not formalized; Theorem 4's completed-square form is defined in Lean rather than derived from the physical trace. The manuscript omits a full derivation of that identity. Treat the general classification as a proof candidate; purely imaginary eigenvalues alone do not establish bounded linear or nonlinear orbital stability at resonances.

## Reproduction
Original PDF, TeX, Python check and Lean tarball are preserved. Unpack the tarball, enter lean/, and run `lake build`. CI replays the build and axiom audit. No Mathlib dependency.
