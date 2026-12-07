# PN6 — Three-copy SLD precision attainability

Provisional first complete affirmative mathematical resolution, subject to external review. Original Gemini manuscript and Lean certificate source preserved. See [PN6](https://openquantumproblems.com/np/PN6), proposed 2026-11-27, [Conlon et al. v4](https://arxiv.org/abs/2208.07386v4) (two-copy example), and [Conlon et al.](https://arxiv.org/abs/2609.35975v1) (separability characterization). Searches for PN6 and the exact certificate identifiers found no earlier equivalent solution or Lean certificate on 2026-12-07.

The same rank-4, dimension-16 model has J=19/20 I, negative witness values -6/5 and -3/10 at n=1,2, and exact separability at n=3 via 81- and 729-entry certificates. Python verification was independently executed successfully. Gemini reports Lean 4.36.0, zero sorry and no native_decide; CI replays the supplied algebraic certificates. This is not an end-to-end formalization of the quantum statistical model, separability theorem, or POVM.

## Manuscript corrections and scope
- With the displayed generator G, take U(theta)=exp(+i sum theta_j G_j), so the derivative is +i[G_j,rho_0], giving the displayed positive off-diagonal blocks. Equivalently negate G with the -i convention.
- For n=3 use the support-to-complement blocks of the summed SLD; the complement-to-complement block need not vanish and does not enter the Gram operator or probability derivatives.
- In the Douglas lift take K=B^+ X; KK^T is the row-space projection of B (and K^T K <= I). Rescale v_m by a common sufficiently small positive t, and u_m by 1/t, **leaving k_m unchanged**, so B_j k_m=u_mj v_m and both POVM block sums are bounded by identity. The +/- outcomes then have the claimed covariance. The original manuscript's instruction to rescale k_m as well is unnecessary and would generally break this identity.
- Python's final test checks the covariance arithmetic, not a numerically constructed POVM. Lean's final theorem is likewise arithmetic. The exact finite separability certificate suffices for the affirmative answer by the cited characterization.
