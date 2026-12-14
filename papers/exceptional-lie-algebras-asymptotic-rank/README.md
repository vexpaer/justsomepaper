# Asymptotic Rank and Asymptotic SLOCC Irreversibility for All Exceptional Simple Lie Algebras via Long-Root Parabolic Tight-Block Geometry

**Status**: Preprint (`main`) · **Formalization**: 未形式化 (Unformalized; no Lean 4 proof or CI badge) · **O.W.L.**: 🥚 Pending

## Main Result

Using the single-long-root parabolic $\mathbb{Z}^{r-1}$-grading $\mathfrak{g} = \bigoplus_{\mathbf{m} \in M} \mathfrak{g}_{\mathbf{m}}$ together with Strassen's tight-block spectral inequality and the Euclidean-geometry spectral point $\phi_* \in \Delta(\mathcal{T}_3(\mathbb{C}))$ of OpenAI Preprint 379 (Nov. 24, 2026) satisfying $\omega_{\phi_*} \ge 9/4$, we prove unconditional super-flattening asymptotic rank lower bounds for **all five exceptional complex simple Lie algebras** ($\mathfrak{g}_2, \mathfrak{f}_4, \mathfrak{e}_6, \mathfrak{e}_7, \mathfrak{e}_8$) without using $\phi_*(|A_3\rangle)$:

| $\mathfrak{g}$ | $r$ | $h^\vee$ | $\dim \mathfrak{g}$ | $N_1$ | $N_2$ | Closed-form $\phi_*(T_{\mathfrak{g}})$ lower bound | Margin $+\Delta$ |
| --- | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| $\mathfrak{g}_2$ | 2 | 4 | 14 | 2 | 4 | $3\cdot 2^{7/4}(1 + 2^{5/4})^{1/3} = 15.1412377789\ldots$ | $+1.141238$ |
| $\mathfrak{f}_4$ | 4 | 9 | 52 | 18 | 14 | $2^{9/4} + 18 + 14\cdot 2^{9/8} = 53.2910449746\ldots$ | $+1.291045$ |
| $\mathfrak{e}_6$ | 6 | 12 | 78 | 30 | 20 | $2^{9/4} + 30 + 20\cdot 2^{9/8} = 78.3771377666\ldots$ | $+0.377138$ |
| $\mathfrak{e}_7$ | 7 | 18 | 133 | 60 | 32 | $2^{9/4} + 60 + 32\cdot 2^{9/8} = 134.5493233505\ldots$ | $+1.549323$ |
| $\mathfrak{e}_8$ | 8 | 30 | 248 | 126 | 56 | $2^{9/4} + 126 + 56\cdot 2^{9/8} = 252.8936945185\ldots$ | $+4.893695$ |

For every $\mathfrak{g} \in \{\mathfrak{g}_2, \mathfrak{f}_4, \mathfrak{e}_6, \mathfrak{e}_7, \mathfrak{e}_8\}$, the canonical $\mathrm{Aut}(\mathfrak{g})$-invariant adjoint fermionic tripartite singlet state $|\Psi_{\mathfrak{g}}\rangle \in (\mathbb{C}^{\dim\mathfrak{g}})^{\otimes 3}$ has maximally mixed single-party reduced density matrices $\rho_A = \rho_B = \rho_C = (\dim\mathfrak{g})^{-1} I_{\dim\mathfrak{g}}$, all flattening ranks and Christandl–Vrana–Zuiddam quantum functionals equal to $\dim\mathfrak{g}$, and satisfies
$$\widetilde{Q}_{\mathbb{C}}(|\Psi_{\mathfrak{g}}\rangle) \le \dim\mathfrak{g} < \phi_*(|\Psi_{\mathfrak{g}}\rangle) \le \widetilde{R}_{\mathbb{C}}(|\Psi_{\mathfrak{g}}\rangle),$$
establishing strict asymptotic SLOCC irreversibility and refuting Strassen's asymptotic rank conjecture across all five exceptional simple Lie algebras and all their direct sums.

## Verification

- **Manuscript**: `paper.tex` compiles cleanly with `pdflatex` (9 pages, 0 errors).
- **Independent Python Verification**: `python3 verify_round18.py` constructs all five root systems from scratch, checks every long-root parabolic grading, verifies exact $(1,1,1)$ and $(1,2,2)$ orbit counts and balancing identities to 60 decimal digits in `mpmath`, and independently verifies $\|\rho_A - \frac{1}{14}I_{14}\|_\infty = 2.78 \times 10^{-17}$ for $\mathfrak{g}_2 = \mathrm{Der}(\mathbb{O})$ from the Fano 3-form.
- **Lean 4**: 未形式化 (not formalized in Lean 4).
