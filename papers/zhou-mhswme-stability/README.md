# MHSWME equilibrium stability — Round 42

By Ximing Wang, with AI assistance. Provisional first scoped result for the effective wall closure of Zhou–Huang–Christlieb (arXiv:2506.14785v3).

[Original manuscript](round42_mhswme_stability.pdf) · [Lean source ZIP](Round42_MHSWME_Stability_Lean.zip) · [Numerical verification](verify_mhswme_stability.py) · [Priority and scope corrections](PRIORITY.md)

For N≥1, the stiffness matrix is positive definite and the equilibrium is water-at-rest. The exact trace is 1/3 for N≥2 and 1/4 for N=1, yielding sharp weighted dissipation thresholds 12ν and 16ν respectively; the effective traction is below 3ν. The frozen 2D Fourier spectrum lies in the closed left half-plane. See PRIORITY.md for the 1/h0 source Jacobian correction, nonlinear Yong scope limitation, and prior work.

The supplied Lean 4.36.0 archive was reported to build with 0 sorry (24/24), not independently compiled locally. It contains all source modules and lake configuration. Extract the ZIP and run lake build. CI uses the supplied archive unchanged. Original PDF preserved for provenance; audit governs interpretation.
