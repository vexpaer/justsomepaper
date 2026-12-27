# PN6 — Three-copy SLD precision attainability


Complete affirmative mathematical resolution (priority provisional). OQP awarded its **Lean verified** badge on 2026-12-17, for finite POVMs at $\theta=0$, and closed the proposal to further proofs of the same statement. Original Gemini manuscript and Lean certificate source preserved. See [PN6](https://openquantumproblems.com/np/PN6), proposed 2026-11-27, [Conlon et al. v4](https://arxiv.org/abs/2208.07386v4) (two-copy example), and [Conlon et al.](https://arxiv.org/abs/2609.35975v1) (separability characterization). Searches for PN6 and the exact certificate identifiers found no earlier equivalent solution or Lean certificate on 2026-12-07.


The same rank-4, dimension-16 model has $J = \frac{19}{20} I_3$, negative Choi witness values $-\frac{6}{5}$ and $-\frac{3}{10}$ at $n = 1, 2$, and exact separability at $n = 3$ via 81- and 729-entry rational certificates.


## Lean 4 + Mathlib: end-to-end finite-POVM theorem

The unified theorem [`PN6ThreeCopySLD.StatisticalBridge.pn6_physical_main`](https://github.com/vexpaer/justsomepaper/blob/9afaf29b2a5b531676beb0aca12056dc463f6004/papers/pn6-three-copy-sld/PN6_StatisticalBridge.lean) proves the following for one explicit smooth rank-four density family on a 16-dimensional complex Hilbert space, at the zero parameter:
- Positive semidefiniteness, trace one and constant rank; the two- and three-copy states are reindexed Kronecker powers.
- Hermitian SLDs satisfy the actual parameter derivative equations, with Fisher matrices $J_n=(19n/20)I_3$ for $n=1,2,3$.
- No finite complex POVM and locally unbiased estimator can attain the SLD covariance trace at one or two copies.
- A complete finite complex POVM with paired outcomes and a zero-estimator residual outcome attains covariance $V_3=(20/57)I_3$ at three copies, using the actual Born probabilities and derivatives.

The [successful CI run 50077999740](https://github.com/vexpaer/justsomepaper/actions/runs/50077999740) on commit [9afaf29](https://github.com/vexpaer/justsomepaper/commit/9afaf29b2a5b531676beb0aca12056dc463f6004) built all modules under Lean 4.36.0 and pinned Mathlib, passed the 148-entry axiom audit and independent exact rational/numerical checks. The master theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The dependency lockfile is committed. The earlier model-bridge gap identified in [OQP issue #128](https://github.com/jpbruneton/open_quantum_problems/issues/128#issuecomment-7690859041) is addressed by `PN6_StatisticalBridge.lean`. The [OQP maintainer review in issue #148](https://github.com/jpbruneton/open_quantum_problems/issues/148#issuecomment-7814384613) confirms the bridge and awards the [Lean verified badge](https://openquantumproblems.com/np/PN6). The maintainers read the source, reran the Python checker and independently replayed the model numerically; they relied on the cited CI for Lean compilation rather than rebuilding it themselves. See the [2026-12-17 review report](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-17-literature-update.md).

Developed with AI assistance including Gemini and ChatGPT.

## Manuscript corrections and scope
- With the displayed generator G, take U(theta)=exp(+i sum theta_j G_j), so the derivative is +i[G_j,rho_0], giving the displayed positive off-diagonal blocks. Equivalently negate G with the -i convention.
- For n=3 use the support-to-complement blocks of the summed SLD; the complement-to-complement block need not vanish and does not enter the Gram operator or probability derivatives.
- In the Douglas lift take K=B^+ X; KK^T is the row-space projection of B (and K^T K <= I). Rescale v_m by a common sufficiently small positive t, and u_m by 1/t, **leaving k_m unchanged**, so B_j k_m=u_mj v_m and both POVM block sums are bounded by identity. The +/- outcomes then have the claimed covariance. The original manuscript's instruction to rescale k_m as well is unnecessary and would generally break this identity.
- Python's final test checks the covariance arithmetic independently. The Lean statistical bridge now connects the paired POVM to the smooth tensor-power family and actual Born statistics.

