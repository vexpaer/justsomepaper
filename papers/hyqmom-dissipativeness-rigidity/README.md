# Dissipativeness Rigidity and Universal High-Mach Linear Instability for Generalized HyQMOM

**Priority: provisional first proof of the necessity direction and high-Mach instability.** The 2024 preprint of Zhang, Chen, Huang and Yong (Theorem 3.3) proves structural stability only for gamma=1; Proposition 3.5 establishes affine invariance iff gamma=1, a different property. Their Proposition 4.1 supplies the characteristic polynomial. The final journal article (2026-10-09) is subscription-only and its full text was not available for priority comparison. No earlier matching proof or Lean implementation was located in the searches on 2026-12-06.

- [Original 2024 preprint](https://arxiv.org/abs/2406.13931)
- [Final journal version](https://doi.org/10.1007/s10955-026-03706-y)
- [Fox–Laurent 2022](https://doi.org/10.1137/21M1406143)
- [Related EQMOM paper](https://doi.org/10.1137/23M157911X)
- [Existing numerical HyQMOM solver](https://github.com/comp-physics/HyQMOM.jl)
- [Manuscript](hyqmom_rigidity.pdf)
- [Original complete source bundle](round23_hyqmom_rigidity_complete.zip)

For n>=2, theta>0 and gamma>−2n, the manuscript shows that block diagonality of the symmetrized BGK source forces E[(X−U)F]=−n! theta^(n+1)(gamma−1)=0. Sufficiency at gamma=1 is credited to Zhang et al. The algebraic high-frequency growth formula yields a positive limiting real part at sufficiently large |U|/sqrt(theta); n=2 has the exact Q2-branch threshold 2/|gamma−1|.

## Lean scope

Gemini reports Lean 4.36.0, 14/14 lake build jobs, 3865 lines, 261 lemmas/theorems, zero sorry/admit/native_decide, core axioms only. This reported build is accepted; repository CI is separately configured. The archive was inspected. The formalization uses an abstract CompleteOrderedField, assumes polynomial roots and RawBlockDiag, proves the necessary gamma=1 direction, and proves positivity of the algebraically defined highFreqGrowthRate. It does not formalize the gamma=1 sufficiency theorem, the actual symmetric matrix inequality equivalence, a concrete real-field instance, or the complex Fourier-matrix eigenvalue perturbation limit. Thus **algebraic core formalization, not end-to-end PDE verification**; provisional Lean priority only for the represented algebraic statements. Original package retained unchanged; its broader coverage claims are qualified here. For n=1 the algebraic block condition is vacuous; the structural stability definition in the cited paper explicitly requires a nonzero relaxation rank, so treat this as a degenerate case.

Reproduce: unzip the bundle, cd round23_hyqmom_rigidity/lean_hyqmom, run lake build. The bundle also contains the TeX manuscript and Python verifier.
