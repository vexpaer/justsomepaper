# Asymptotic Rank and Asymptotic SLOCC Irreversibility of Simple Euclidean Jordan Observable Algebras, the Exceptional Albert Algebra, and Bosonic Symmetric Quantum States

**Status:** Unformalized (`未形式化`; no Lean 4 formalization or CI badge is claimed). Independent O.W.L. rating: `🥚 Pending`.

## Overview

This paper applies the Euclidean asymptotic spectral point $\phi \in \Phi_{3,\mathbb{C}}$ from OpenAI's asymptotic tensor geometry framework (Nov. 24, 2026) and Zhou (`arXiv:2611.38525v3`, Dec. 8, 2026) to all five classes of the Jordan–von Neumann–Wigner (1934) classification of simple Euclidean Jordan observable algebras, the $27$-dimensional $E_6$-invariant Cartan cubic (Freudenthal determinant), and the associated totally symmetric (bosonic) tripartite quantum states.

### Main Results

1. **Spin Factors & Low-Rank Base Cases (Theorem 3.1):**
   - Exact $1$-step degeneration $cw_q \trianglelefteq T_{\mathcal{J}_{\mathrm{spin}}(q)} = e_0^{\otimes 3} + cw_q$, lifting the balanced $cw_q$ bound (explicitly crediting Tomar for $cw_q$, $2 \le q \le 7$, and $|D_{(1,1,1)}\rangle \cong_{\mathrm{SLOCC}} |cw_2\rangle$) to all spin factors $\mathcal{J}_{\mathrm{spin}}(q)$ ($2 \le q \le 7$) and supplying the $n=2$ base cases for $\mathrm{Sym}_2(\mathbb{C})$, $M_2(\mathbb{C})^+$, and $\mathrm{Herm}_2(\mathbb{H})_{\mathbb{C}}$.
2. **All Three Infinite Matrix Jordan Families (Theorems 4.1 & 4.2):**
   - Complex Hermitian observable algebra $M_n(\mathbb{C})^+$ ($\dim = n^2$): $\widetilde{R}_{\mathbb{C}}(T_{M_n(\mathbb{C})^+}) > n^2$ for **every** $n \ge 2$ ($n=2: 4.307998 > 4$, $n=3: 9.437352 > 9$, $n=4: 17.769946 > 16$, all $n \ge 5$ non-recursively via Peirce $3$-gradings).
   - Real-symmetric (bosonic VBS) Jordan algebra $\mathrm{Sym}_n(\mathbb{C})$ ($\dim = \binom{n+1}{2}$): $\widetilde{R}_{\mathbb{C}}(T_{\mathrm{Sym}_n(\mathbb{C})}) > \binom{n+1}{2}$ at $n=2$ and for **every** $n \ge 20$ via isotropic $3$-gradings.
   - Quaternionic Hermitian Jordan algebra $\mathrm{Herm}_n(\mathbb{H})_{\mathbb{C}}$ ($\dim = n(2n-1)$): $\widetilde{R}_{\mathbb{C}}(T_{\mathrm{Herm}_n(\mathbb{H})_{\mathbb{C}}}) > n(2n-1)$ at $n=2$ and for **every** $n \ge 6$ via symplectic-isotropic $3$-gradings.
   - All three families satisfy the exact asymptotic rank exponent $\lim_{n\to\infty}\log_n \widetilde{R}_{\mathbb{C}}(T_{\mathcal{J}_n}) = \omega(\mathbb{C}) \ge 9/4$.
3. **Exceptional $27$-Dimensional Albert Algebra $\mathfrak{h}_3(\mathbb{O})_{\mathbb{C}}$ and $E_6$ Cartan Cubic (Proposition 5.1 & Theorem 5.2):**
   - Using the $\mathrm{Spin}(10)\times \mathbb{C}^*$ tight $6$-block grading $27 = \mathbf{1}_4 \oplus \mathbf{16}_1 \oplus \mathbf{10}_{-2}$ and a three-level nested $\mathrm{Spin}(10) \supset \mathrm{GL}_5(\mathbb{C}) \supset \mathrm{GL}_2(\mathbb{C})\times \mathrm{GL}_3(\mathbb{C})$ tight-block bound on the chiral spinor tensor $\Gamma_{16,16,10}$ ($\phi(\Gamma_{16,16,10}) \ge 14.632165\ldots$), explicit rational probability witnesses establish:
     - $\widetilde{R}_{\mathbb{C}}(\det_{\mathfrak{h}_3(\mathbb{O})_{\mathbb{C}}}) \ge 29.340928\ldots > 27$;
     - $\widetilde{R}_{\mathbb{C}}(T_{\mathfrak{h}_3(\mathbb{O})_{\mathbb{C}}}) \ge \widetilde{R}_{\mathbb{C}}(T_{\mathfrak{h}_3(\mathbb{O})_{\mathbb{C}}^0}) \ge 27.653059\ldots > 27 > 26$.
4. **Asymptotic Waring Rank and Bosonic SLOCC Irreversibility (Corollary 6.1):**
   - Super-dimensional asymptotic Waring rank $\widetilde{R}_S(F_T) \ge \widetilde{R}_{\mathbb{C}}(T) > d$ across all five Jordan–von Neumann–Wigner classes.
   - Strict asymptotic SLOCC irreversibility for the corresponding bosonic tripartite quantum states, including states with maximally mixed single-party marginals $\rho_A = \frac{1}{D}I_D$ (e.g., $|\Psi_{E_6}\rangle$, $F_4$-invariant $|\Psi_{\mathfrak{h}_3(\mathbb{O})^0}\rangle$, and $\mathrm{SU}(n)$ $d$-symbol states $|\Psi_{M_n^+,0}\rangle$) where all flattening ranks and CVZ quantum functionals equal $D$.

## Files

- `paper.tex` — Complete LaTeX manuscript (compiles cleanly with `pdflatex`, 11 pages, 0 errors).
- `verify_round17.py` — Independent 5-suite Python / 60-digit `mpmath` verification script (5/5 PASS; residual errors $\le 1.1 \times 10^{-14}$).
- `CITATION.cff` — Citation metadata.

## Verification

Run the standalone verification script:

```bash
python3 verify_round17.py
```
