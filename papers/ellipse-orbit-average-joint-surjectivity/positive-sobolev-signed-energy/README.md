# Positive-order joint Sobolev surjectivity and finite-order reflection

For every fixed real s>1, simultaneous triangular and quadrilateral orbit-average surjectivity on ordinary H^s with bounded right inverse O_s(κ⁻¹), order-dependent κ interval. Signed negative-order energy, corrected low-frequency edges, Fourier second-variation control. For each fixed N,k and sufficiently small κ(N,k), genuinely nonelliptic normal graphs give simultaneous reflection defects O(ε^(N+1)) in C^(k−1). Cyclic mean-phase constraint ensures exact invariance of Taylor residuals. Prior individual-resonance work credited; no exact nonlinear caustics, fixed-κ all-order or s=1 claim. Independent exact checks pass; no Lean.

[PDF](paper.pdf) · [TeX](paper.tex) · [Verification files](./)


## Reproduction and expert-review scope

Run `python verify_signed_energy.py` and `python verify_finite_order.py` from this directory (Python 3, exact integer/rational arithmetic). The former verifies the signed-energy Fourier and rational inequalities, the latter the finite-order cyclic indexing, Hessian and regularity checks. Logs `root-signed.log` and `root-finite.log` record the independent executed Python checks. The written proof is the primary evidence, not a numerical billiard simulation. PC-007649 asks for exact simultaneous rational caustics; this manuscript provides a finite-order approximate reflection construction at prescribed q=3,4 only, with order-dependent small eccentricity. Exact invariant circles, fixed-eccentricity all-order convergence and global conjecture remain open here. No checker or Lean certificate is claimed.
