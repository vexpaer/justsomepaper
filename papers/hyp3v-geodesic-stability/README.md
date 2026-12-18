# Geodesic three-vortex relative equilibria on the hyperbolic plane (Round 91)

**Status:** exact physical spectral identities with a symbolic certificate; publication priority remains provisional. Scoped algebraic Lean formalization.

## Contribution
- Universal bipartite tangent Jacobian and characteristic polynomial factorization.
- Corrected isosceles threshold and fixed-equilibrium condition, with exact counterexample to Montaldi–Nava-Gaxiola Theorem 14 at cosh(u)=7/6, strengths (1,-1,1). Independently evaluated from the tangent blocks: Lambda=92160/8281 > 0, while their A=83319845/314928 > 0.
- Universal fixed-equilibrium instability and a rotating-family spectral interval. The exact square has its vertex at zero momentum. All nine rank minors vanish there, proving semisimplicity of the repeated nonzero imaginary eigenvalues.

- At the degenerate isosceles threshold, the reduced energy has positive quartic confinement along the geodesic direction and positive quadratic transverse growth, proving nonlinear orbital stability.

- At both asymmetric degenerate endpoints the reduced energy has a nonzero geodesic cubic and nonzero transverse quadratic term, giving a cusp with an outgoing branch. All admissible degenerate endpoints are now classified.

- Complete ambient zero-eigenvalue Jordan classification, distinct from the reduced nonlinear analysis. At asymmetric degenerate endpoints the zero block is $J_4$; at the admissible isosceles endpoint it is $J_2\oplus J_2$.
- At strengths $(1,-1,1)$, the discrepancy with the 2014 criterion extends to the whole interval $1<c<c_*$, with $1.201807546810<c_*<1.201807546811$.

- Exact reduced critical timing: the period at equal spacing scales as energy to the power −1/4 with an explicit coefficient. At unequal spacing both cusp passage times scale as energy to the power −1/6, with positive-to-negative signed-energy leading ratio $\sqrt3$.

- Two physical circulation parameters unfold the equal-spacing quartic endpoint into an exact local cusp. Explicit fold curves separate a sector of two stable shapes and a saddle from the sector of one stable shape. The symmetric energy barrier is quadratic in the departure from threshold, with limiting frequency-to-saddle-rate ratio $\sqrt2$.

## Priority and scope
[Montaldi & Nava-Gaxiola (2014), §3.2](https://arxiv.org/abs/1403.2138v2) leaves the general three-length case open; Eq. (23) and Theorem 14 are prior claims addressed here. [Nava-Gaxiola (2013), thesis](https://eprints.maths.manchester.ac.uk/2022/) and [Borisov, Mamaev & Bizyaev (2018)](https://doi.org/10.1134/S1560354718050106) are relevant prior work. The full 2018 paper was not accessible in this review; priority remains provisional. Hwang & Kim (2009, 2013) previously classified configurations.

No matching public Lean project located by GitHub/web keyword searches (Hyp3VGeodesic, hyperbolic three-vortex geodesic stability). The corrected algebraic package independently built on the pinned Lean 4.36.0 (16 jobs), and its axiom audit lists only the standard Lean axioms.

Lean proves selected rational and integer identities, not the real hyperboloid ODE, physical trace, rank certificate, ambient zero-mode classification, critical-time asymptotics, the physical circulation cusp, or nonlinear orbital stability, including the degenerate threshold. The physical trace missing at intake is now derived from the tangent blocks, with rational-function coefficient checks in [physical_resonance.py](physical_resonance.py). The 2014 paper already discusses nonlinear stability at zero momentum; that is not a new claim here.

## Reproduction
The revised PDF and TeX are accompanied by the original Python check and Lean tarball. Run `python physical_resonance.py` with SymPy to replay the new identities. Run `python check_asymmetric_endpoints.py` with SymPy for exact verification of the cubic norm. Run `python check_zero_modes.py` with SymPy to replay the ambient Jordan-block certificate and the rational brackets on $c_*$. Run `python check_critical_times.py` with SymPy and mpmath to check the time normalization, exact shape brackets, and beta ratio. Run `python check_circulation_cusp.py` with SymPy for the physical unfolding coefficients and barrier. Unpack the tarball, enter lean/, and run `lake build`. CI replays the build and axiom audit. No Mathlib dependency.

## Main-branch correction
The old v0.1.0 artifact used the opposite rotation sign for the isosceles block calculation. The corrected threshold is `-c-1/(4c)`, and the isosceles counterexample still has a real unstable pair. The archival release is unchanged and is superseded on these points by main. The revised paper also identifies the two-dimensional reduced Hamiltonian spectrum: at nonzero momentum, the open elliptic interval gives nonlinear orbital stability, and outside its closure there is reduced instability. The degenerate isosceles threshold is now proved nonlinearly stable. Both asymmetric endpoints are now proved unstable. The ambient zero-eigenvalue Jordan classification is now included on main, separate from the fixed-momentum nonlinear conclusions.
