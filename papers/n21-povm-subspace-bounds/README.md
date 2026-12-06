# Improved POVM steering bounds by rank-two subspace reduction

**Author:** Ximing Wang.

**Scope and priority:** Provisional for the explicit improved analytic lower bounds on [N21](https://openquantumproblems.com/p/N21), not the full threshold question. The prior qubit LHS theorems (Zhang–Chitambar, PRL 132, 250201 and Renner, PRL 132, 250202, 2024), and the prior qutrit bounds 8/27 and 43/108, are credited. No full Lean formalization of the LHS model is claimed.

## Theorem and proof
For isotropic states in d>=3, all finite POVMs admit an LHS model at visibility (59d^2-72d+16)(3d-4)^(d-1)/(4(d^2-1)(3d)^d). For Werner states the unthresholded construction yields (d+4)/(4(d+1)). In d=3 these give respectively 8275/23328 and 7/16, both improvements over the cited bounds.

Choose a Haar-random rank-two subspace Q by transporting a fixed qubit LHS ensemble with a Haar-random unitary, independently of the measurement. The qubit LHS assemblages for compressed F are F/4+tr(F)Q/8 and 3tr(F)Q/8-F/4, respectively. For isotropic states transpose the original POVM. Refine to rank-one E_a=alpha_a P_a. Let X_a=tr(P_a Q), choose G_a=f(X_a)QE_aQ with 0<=f<=1, and include G_0=Q-sum G_a. These are a POVM; redistribute outcome 0 with probability alpha_a/d. Coarse graining covers all finite POVMs.

For rank-one P, X has Beta(2,d-2) law. The isotropic map on P has form A P+B I by covariance; its trace is E[X f(X)]/2 and its matrix element on P is 3E[X^2 f(X)]/8. Thus A=(d times the latter minus the former)/(d-1). Since sum alpha_a P_a=I, redistribution changes only the identity term and eta=dA. Therefore eta=d E[f(X) X(3dX-4)]/[8(d-1)]. Select f as the indicator of X>=4/(3d), maximizing the integral; direct integration against (d-1)(d-2)x(1-x)^(d-3) yields the formula. For f=1 the first two moments are 2/d and 6/[d(d+1)]. In the Werner case the matrix element is E[X^2]/8 and the trace 1/d, giving (d+4)/(4(d+1)). Convex mixing covers smaller visibilities. This proves the stated lower bounds, not the exact threshold.

The original Python verification was rerun successfully (symbolic Hesse-SIC identities, integrals d=2..10 and Monte Carlo checks). The exported Lean source only addresses algebraic certificates; no independent Lean build was run. The original document exports may contain formatting changes and are preserved as provenance. AI-assisted research (Gemini) and scoped review (ChatGPT).

[Original Drive archive](https://drive.google.com/drive/folders/1Jw5KwMboXVOy78ANjHxAuNI3JSEANZG_).
