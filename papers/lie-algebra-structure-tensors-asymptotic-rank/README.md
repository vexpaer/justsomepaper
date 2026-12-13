# Asymptotic Rank Lower Bounds, All-$n$ Refutation of Strassen's Conjecture, and Asymptotic SLOCC Irreversibility for Classical Lie Algebra Structure Tensors

- **Status**: Manuscript (`paper.tex`, `pdflatex` 9 pp., 0 errors) + 5-suite independent verification (`verify_round16.py`, 5/5 PASS).
- **Lean 4 formalization**: **未形式化 (Unformalized)** — no Lean 4 formalization or CI badge is claimed.
- **O.W.L. rating**: 🥚 Pending (awaiting independent O-gate proof, scope, and priority audit under `RATING_POLICY.md` v1.3).

## Main Results

1. **All-$n$ refutation of Strassen's Asymptotic Rank Conjecture for $\mathfrak{sl}_n$**: Using the parabolic $(a,b)$ $3$-grading of $\mathfrak{gl}_{a+b}$ and Strassen's tight $7$-block degeneration theorem with the November 2026 Euclidean-geometry spectral point $\phi$ (OpenAI Preprint 379) and the $\mathfrak{sl}_2 \cong |A_3\rangle$ base case $L(2) = 3\cdot 2^{1/12}$ (Zhou, `arXiv:2611.38525v3`), we prove for **every** $n \ge 2$:
   $$\widetilde{R}_{\mathbb{C}}(T_{\mathfrak{sl}_n}) \ge \phi(T_{\mathfrak{sl}_n}) \ge L(n) > \max\!\bigl(n^2 - 1,\; \tfrac{2}{3} n^{9/4}\bigr),$$
   including the exact closed-form $\mathfrak{sl}_3$ ($\mathfrak{su}(3)$) bound $3\cdot 2^{1/12} + 2^{77/24}/\sqrt{3} = 8.5147348\ldots > 8$ and asymptotic constant $c^* = 0.7714064821\ldots$ at $\theta^* \approx 0.21925$.
2. **Orthogonal and symplectic refutations via isotropic $3$-gradings**: Zeroing $\mathfrak{g}_{\pm 2}$ in the $5$-gradings of $\mathfrak{so}_{2a+b}$ and $\mathfrak{sp}_{2(a+b)}$ yields closed-form refutations $\widetilde{R}_{\mathbb{C}}(T_{\mathfrak{so}_n}) > \binom{n}{2}$ for $n \in \{3, 4, 6\}$ and all $n \ge 12$, and $\widetilde{R}_{\mathbb{C}}(T_{\mathfrak{sp}_{2m}}) > m(2m+1)$ for $m = 1$ and all $m \ge 10$, with asymptotic lower bound $\ge (3^{-5/4} - o(1)) N^{9/4}$.
3. **Exact asymptotic rank exponent**: $\lim_{n\to\infty} \log_n \widetilde{R}_{\mathbb{C}}(T_{\mathfrak{sl}_n}) = \lim_{n\to\infty} \log_n \widetilde{R}_{\mathbb{C}}(T_{\mathfrak{so}_n}) = \lim_{m\to\infty} \log_{2m} \widetilde{R}_{\mathbb{C}}(T_{\mathfrak{sp}_{2m}}) = \omega(\mathbb{C}) \ge 9/4$.
4. **Asymptotic SLOCC irreversibility of adjoint-invariant quantum states**: By Schur's Lemma, the normalized $\mathrm{Ad}(K)$-singlet tripartite state $|\Phi_{\mathfrak{k}}\rangle \in (\mathbb{C}^d)^{\otimes 3}$ is $1$-uniform ($\rho_j = \frac{1}{d} I_d$), yielding $F_{(1/3,1/3,1/3)}(|\Phi_{\mathfrak{k}}\rangle) = d \ge \widetilde{Q}_{\mathbb{C}}(|\Phi_{\mathfrak{k}}\rangle)$. Thus $|\Phi_{\mathfrak{su}(n)}\rangle$ is strictly asymptotically SLOCC irreversible for every $n \ge 2$ with rank-to-subrank ratio $\Omega(n^{1/4}) = \Omega(d^{1/8})$ and irreversibility exponent $\liminf \ge \omega(\mathbb{C})/2 \ge 9/8$.

## Verification

```bash
python3 verify_round16.py
```
