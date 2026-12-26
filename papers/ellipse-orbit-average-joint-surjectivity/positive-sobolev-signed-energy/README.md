# Positive-order joint Sobolev surjectivity and finite-order reflection

For every fixed real s>1, simultaneous triangular and quadrilateral orbit-average surjectivity on ordinary H^s with bounded right inverse O_s(κ⁻¹), order-dependent κ interval. Signed negative-order energy, corrected low-frequency edges, Fourier second-variation control. For each fixed N,k and sufficiently small κ(N,k), normal graphs with nonzero first displacement transverse to the local ellipse family give simultaneous reflection defects O(ε^(N+1)) in C^(k−1). Cyclic mean-phase constraint ensures exact invariance of Taylor residuals. Prior individual-resonance work credited; no exact nonlinear caustics, fixed-κ all-order or s=1 claim. Independent exact checks pass; no Lean.

[PDF](paper.pdf) · [TeX](paper.tex) · [Verification files](./)


## Reproduction and expert-review scope

Run `python verify_signed_energy.py` and `python verify_finite_order.py` from this directory (Python 3, exact integer/rational arithmetic). The former verifies the signed-energy Fourier and rational inequalities, the latter the finite-order cyclic indexing, Hessian and regularity checks. Logs `root-signed.log` and `root-finite.log` record the independent executed Python checks. The written proof is the primary evidence, not a numerical billiard simulation. PC-007649 asks for exact simultaneous rational caustics; this manuscript provides a finite-order approximate reflection construction at prescribed q=3,4 only, with order-dependent small eccentricity. Exact invariant circles, fixed-eccentricity all-order convergence, a common smooth perturbation for all orders, and the global conjecture remain open here. The finite-order construction has finite boundary regularity. No platform executable checker or Lean certificate is claimed.

## Physics Commons review

[PC-7649, issue #8418](https://github.com/OpenRSI-Foundation/physics-commons/issues/8418) was accepted on December 26, 2026 as AI-checked, grade B, for the finite-order partial result. The public review reports eight of eight verified claims, five literature sources, and no human/expert confirmation. Theorem 2 now explicitly states the first-order transversality already proved by the displayed frequency-five displacement. Neither acceptance nor this clarification establishes exact rational caustics or smooth all-order coexistence. The archived submission remains at its original pinned commit.
