# Non-Monotonicity and Sharp Operational Boundaries of Hilbert–Schmidt Entanglement under LOCC

**Author:** Ximing Wang (with AI assistance)  
**Date:** 2026-12-12  
**Status:** Complete analytic proof (`paper.tex`, `pdflatex` 0 errors) + independent symbolic/numerical verification (`verify_all.py`, 4/4 suites PASS)  
**Lean Formalization:** 未形式化 (not Lean-formalized; no CI badge)  
**Provisional O.W.L. Rating:** `E` (`77`, v1.3 independent reassessment)

## Main Results

Resolves the 27-year-old open problem of Witte–Trucks (1999) and Ozawa (2000) — explicitly listed as open in Bengtsson–Życzkowski (2006), Streltsov–Kampermann–Bruß (2014), Consiglio et al. (2022), Yu Guo (`arXiv:2512.21992`, Dec 2025, §2.2.20), and Palash Pandya (`arXiv:2308.06245v3`, Nov 2026) — concerning whether the Hilbert–Schmidt entanglement $E_{\mathrm{HS}}(\rho) = \min_{\sigma\in\mathcal{S}_{\mathrm{sep}}}\|\rho-\sigma\|_2^2$ and its unsquared metric $D_{\mathrm{HS}}(\rho) = \sqrt{E_{\mathrm{HS}}(\rho)}$ are entanglement monotones under LOCC:

1. **Theorem 1 (Unbounded failure of weak deterministic LOCC monotonicity on $\mathbb{C}^{2d}\otimes\mathbb{C}^2$, $d\ge 2$):** Resetting Alice's local maximally mixed ancilla on $\rho_d = |\Phi^+\rangle\langle\Phi^+|_{A_1B}\otimes \frac{I_d}{d}_{A_2}$ via a single-party deterministic local CPTP map increases $D_{\mathrm{HS}}$ by the exact factor $\sqrt{d}$ and $E_{\mathrm{HS}}$ by $d$ (both $\to\infty$ as $d\to\infty$).
2. **Theorem 2 (Minimal-dimension $\mathbb{C}^3\otimes\mathbb{C}^2$ failure of both weak deterministic and strong projective LOCC monotonicity):** For $\rho_p = p|\Phi^+\rangle\langle\Phi^+| + (1-p)|20\rangle\langle 20|$ ($p\in(0,8/9]$), exact decomposable KKT witnesses certify $E_{\mathrm{HS}}(\rho_p) = \frac{5}{16}p^2$. The deterministic single-party local channel ($K_0=|0\rangle\langle 0|+|1\rangle\langle 1|$, $K_1=|0\rangle\langle 2|$) increases $D_{\mathrm{HS}}$ by the exact factor $4/\sqrt{15}$ and $E_{\mathrm{HS}}$ by $16/15$. Alice's two-outcome local projective measurement $\{P_{01}, P_2\}$ violates on-average monotonicity for both $D_{\mathrm{HS}}$ (exact ratio $4/\sqrt{15}$) and $E_{\mathrm{HS}}$ (exact ratio $16/(15p)\to\infty$).
3. **Theorem 3 (Unbounded selective-LOCC failure of $E_{\mathrm{HS}}$ even on two qubits $\mathbb{C}^2\otimes\mathbb{C}^2$):** For $\rho_p = p|\Phi^+\rangle\langle\Phi^+| + (1-p)|10\rangle\langle 10|$ under local filtering $M_0=\mathrm{diag}(1,\sqrt{p})$, $M_1=\mathrm{diag}(0,\sqrt{1-p})$, elementary closed-form bounds prove $\sum_k p_k E_{\mathrm{HS}}(\rho_k)/E_{\mathrm{HS}}(\rho_p) \gtrsim 1/(12p) \to \infty$ as $p\to 0^+$ (already $>1.649$ analytically at $p=1/20$).
4. **Theorem 4 (Sharp positive operational boundaries):** Both $D_{\mathrm{HS}}$ and $E_{\mathrm{HS}}$ are non-increasing under every *unital* separable channel in all dimensions (identifying non-unitality as the exact mechanism of deterministic failure), and on pure states of Schmidt rank $\le 2$ in arbitrary local dimensions both $D_{\mathrm{HS}}$ and $E_{\mathrm{HS}}$ are *strong (on-average selective)* LOCC monotones, proved analytically via strict concavity across both branches of the golden-ratio threshold $x^*=(3-\sqrt{5})/6$ (strictly strengthening Pandya 2026).

## Files

- `paper.tex` — Complete self-contained LaTeX manuscript (compiles with `pdflatex`, 0 errors).
- `verify_all.py` — Independent symbolic (SymPy) and numerical (Dykstra alternating projections) verification script covering all four theorems (4/4 suites PASS).
- `PRIORITY.md` — Multi-channel priority and novelty audit.
