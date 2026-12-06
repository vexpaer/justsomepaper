# Equality characterization for the (4,3) refined BMV trace-power bound

**Author:** Ximing Wang.

The all-dimensional inequality is not new: see [TruReTuring's result](https://www.trureturing.org/research/hagele-2026-refined-bmv-43-all-dimensions/) and [formalization](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Quantum/Analysis/RefinedBMV43.html). Hägele [arXiv:2611.00129](https://arxiv.org/abs/2611.00129) treated dimension three. The admitted contribution is the exact equality characterization (provisional priority), not a solution of general [M14](https://openquantumproblems.com/p/M14).

## Theorem
For finite positive semidefinite complex matrices A,B, equality in the (4,3) trace-power inequality (the mean trace of 35 words with four A and three B is at least Tr((A^(4/3) B)^3)) holds iff AB=BA. Consequently equality in the corresponding exponential lower bound for Hermitian H,K holds iff HK=KH.

## Proof
Use the explicit kernel decomposition of the source manuscript (equations 3–6), whose polynomial identity was independently reproduced with SymPy. Diagonalize A, write u_i=a_i^(1/3), b_j=B^(1/2)e_j, and B_jk=b_j* b_k. For u=u_i>0 and each distinct cube-root eigenvalue r, define w_r=(r-u) sum_{j:u_j=r} B_ji b_j. The gap times 15 equals a sum of nonnegative quadratic forms with factor 3, each including the rank-one q_1 term and the positive Cauchy kernel term. For i with u_i>0 these terms bound the gap below, up to factor 3, by

||sum_r q_1(u,r) w_r||^2 + 20 u^3 integral_0^infty ||sum_{r>0} r^5/(u+r) w_r exp(-rt)||^2 dt.

For singular A use A+epsilon I and Fatou's lemma for the nonnegative integrals; the zero-eigenvalue terms converge pointwise to zero. Equality forces both terms to vanish. Linear independence of distinct positive-rate exponentials implies w_r=0 for r>0. Then q_1(u,0)=u^5 implies w_0=0. Taking inner product with b_i yields (r-u) sum_{j:u_j=r}|B_ji|^2=0. Hence all entries linking distinct eigenspaces vanish (for zero/positive pairs use the positive eigenvalue as i), so AB=BA. The converse is immediate by commuting factors. For exponential matrices the dyadic trace comparison bounds Tr exp(4H+3K) by the trace-power expression, which is in turn bounded by the word average. Equality of endpoints forces commutation of e^H,e^K; functional calculus gives HK=KH.

Original Python verification rerun successfully: polynomial identity and finite matrix tests passed. The source Lean addresses polynomial identities, not the equality theorem; no new verified Lean result is claimed. Document exports are preserved as provenance and their original priority claims are superseded. AI-assisted research (Gemini) and scoped review (ChatGPT).
[Original archive](https://drive.google.com/drive/folders/1yHaSa5rqvWrmudJf9RB1cdwz_JjMxNEH).
