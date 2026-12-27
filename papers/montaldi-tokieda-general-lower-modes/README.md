# Universal quartic normal forms for vortex polygons (Round 85)

**Status:** Provisional first mathematical result for the new lower-mode families; provisional first scoped Lean formalization. Manuscript attributed to Fluid Mechanics Open Problems Formalization Project (Round 85), archived in Ximing Wang's research collection. AI-assisted research.

The submission derives a general quartic coefficient for 2 ≤ l < n/2 with n ≠ 3l, 4l, plus the D4 branch formulas and sign classifications for l=2, n=2l+2, and n=3l±1. The odd primary family n=2l+1 overlaps prior stability results; no novelty is claimed for that family or for the Round 84 finite examples as such.

## Priority and scope

- Montaldi and Tokieda, [Deformation of geometry and bifurcations of vortex rings](https://arxiv.org/abs/1210.5662), §3.3, Fig. 3.3 explicitly leaves lower-mode branch directions and the (8,2) D4 question open. The Hessian and bifurcation parameters are prior.
- [Vortex stability papers](https://github.com/speagleg/vortex-stability-papers) treats Conjecture 13, the primary stability boundary, with its own quartic formulas and Lean certificates; not the general lower-mode classification claimed here. Its odd-primary coefficients match the incoming expression after normalization by n²/4.
- [Relative periodic solutions of the n-vortex problem on the sphere](https://doi.org/10.3934/jgm.2019021) is related work. No equivalent full lower-mode result or scoped Lean package was found in the searches performed.

The manuscript's physical reduction to the stated coefficients and D4 coefficient derivation need further independent review. The novelty determination is provisional, not a claim of independently established end-to-end correctness.

## Verification

Gemini reports Lean 4.36.0, pure Init, 7 files, 802 lines, 59 public theorems, lake build 14/14, zero sorry, zero warnings, standard kernel axioms only. The actual Lean source verifies polynomial identities and fraction sign certificates, not the analytic Hamiltonian-to-normal-form bridge. No independent local build was performed. CI extracts the original archive and builds it.

- `mt_general_bifurcations.pdf`: manuscript
- `mt_general_bifurcations_raw.tex`: original TeX
- `verify_mt_general_raw.py`: original numerical verification script
- `round85_mt_general_lean.tar.gz`: original Lean package

To reproduce: extract the archive, enter `round85_mt_general`, and run `lake build` with the included toolchain.
