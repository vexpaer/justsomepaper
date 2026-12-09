# Breaking the CM-Core Critical-Line Ceiling and Sharp Distinct-Zero Proportions for Non-CM Dedekind Zeta Functions and $\mathrm{GL}_2$ $L$-Functions

**Author:** Ximing Wang.

**Author:** Ximing Wang  
**Date:** December 1, 2026  
**Status:** Mathematical manuscript with standalone pure [Lean 4.33.1](lean/) formalization (8 library modules, 152 theorems/lemmas, 52 axiom-audited, 0 errors, 0 warnings, 0 `sorry`), standalone stdlib-only Python verification, and 9-point proof audit. Full ERH ($\operatorname{Re} s = \frac{1}{2}$) for individual non-CM number fields remains open.

## Overview and Main Results

Following the November 2026 proofs of GRH for Dirichlet $L$-functions (Alpöge–Claude) and ERH for totally real and CM number fields (Axiom Math `2611.01389v1`; Baiying Liu `2611.01371v3`), this paper proves four unconditional advances on critical-line zeros and zero distinctness for non-CM Dedekind zeta functions and $\mathrm{GL}_m$ automorphic $L$-functions:

1. **Exact Universal $50\%$ CM-Core Ceiling & Galois-Equivariant Coupling (Theorem 1.1 & Proposition 2.1):** Pure CM/totally real ERH places an exact fraction $\alpha_{\mathrm{CM}}(K) = [K : K_{\mathrm{cm}}]^{-1} \le \frac{1}{2}$ of the nontrivial zeros of $\zeta_K(s)$ on $\operatorname{Re} s = \frac{1}{2}$ for every non-CM field $K$, with equality iff $[K : K_{\mathrm{cm}}] = 2$. A one-line Galois-equivariance identity $h(B_{g,g'}) = B_{hg,\, c h c g'}$ explains why Hermitian resolution-of-the-identity Gram matrices force off-diagonal couplings across every $N_c$-coset whenever $c \notin Z(G)$.
2. **Unconditional $>7\%$ Levinson Bound for Arbitrary-Weight, Arbitrary-Nebentypus $\mathrm{GL}_2$ Newforms & Breaking the $50\%$ Ceiling (Theorem 1.2 & Corollary 1.3):** Extends Andersen–Thorner (2021) to every primitive holomorphic newform $f \in S_k(\Gamma_0(N_f), \xi)$ of arbitrary weight $k \ge 1$ (crucially including weight $k = 1$ Artin forms) and every primitive Hecke–Maaß newform of weight $0$ or $1$, arbitrary level $N_f \ge 1$, and arbitrary unitary nebentypus $\xi$ (real or complex). Via a well-conditioned $22$-term exact odd Chebyshev certificate verified in $150$-digit arithmetic (with an explicit degree-$25$ mollifier polynomial $P$):
   - Unconditionally: **$\kappa_f \ge 0.070052 > 7\%$** (improving Andersen–Thorner's `0.0696` while removing the $k \ge 2$ and $\xi = 1$ restrictions).
   - Under GRC for $\mathrm{GL}_2(\mathbb{Q})$ Maaß forms: **$\kappa_f \ge 0.089686$** (improving `0.0896`).
   - **Breaking the $50\%$ CM-core ceiling unconditionally:** For $K_1 = \mathbb{Q}(2^{1/4})$ and every non-CM $D_4$-quartic field (and its degree-$8$ Galois closure), **$\kappa(K) > 53.50\%$** ($> 54.48\%$ under GRC). For $K_{23} = \mathbb{Q}(\alpha^3-\alpha-1)$, $K_2 = \mathbb{Q}(2^{1/3})$, and every mixed-signature $S_3$-cubic field, **$\kappa(K) > 38.00\%$** ($> 39.31\%$ under GRC).
3. **Generalized Two-Parameter Rank–Trace Inequality & Unconditional Sharp Distinct-Zero Proportions on $\mathrm{GL}_m$ (Theorem 1.4 & Corollary 1.5):** Generalizes Alpöge–Furman (`arXiv:2608.13637v2`) from $\zeta(s)$ to arbitrary primitive cuspidal $\mathrm{GL}_m(\mathbb{Q})$ $L$-functions ($m \le 4$ unconditionally via a new Cauchy-root prime-power control, plus all Ramanujan-tempered / automorphic Artin $L$-functions of arbitrary degree $m$), using the closed-form optimal window constant $R_\lambda^* = \frac{1}{\sqrt{2}}\cot(\frac{\lambda}{\sqrt{2}}) + \frac{\lambda}{2}$:
   - $\mathrm{GL}_2$ ($m=2$): **$> 47.23\%$** distinct zeros unconditionally ($94.47\%$ of the $50\%$ bandwidth-rank ceiling, beating Cauchy–Schwarz by $>1.06\%$).
   - $\mathrm{GL}_3$ ($m=3$): **$> 32.40\%$** distinct zeros unconditionally ($97.23\%$ of the $1/3$ ceiling).
   - $\mathrm{GL}_4$ ($m=4$): **$> 24.58\%$** distinct zeros unconditionally ($98.34\%$ of the $1/4$ ceiling).
   - Non-CM Dedekind zeta functions: $> 31.48\%$ distinct zeros for mixed-signature $S_3$-cubics ($K_{23}, K_2$), $> 24.30\%$ for $A_4/S_4$-quartics, $> 23.61\%$ for non-CM $D_4$-quartics ($K_1$).
4. **Sharpness, Sylvester–Levinson Threshold, and Product Weil Forms (Theorem 1.6):** Proves exact sharpness of $(2m+1-R_{1/m}^*)/(m(m+1))$ for all $m \ge 1$; derives the exact threshold $\kappa_f > 1 - 2/R_{1/2}^* \approx 0.0766236$ forcing positive-proportion distinct critical-line zeros (crossed under GRC without RH, giving $> 0.653\%$ distinct critical-line zeros); and establishes Cauchy–Schwarz optimality of degree-weighted Weil matrices.

## Files in This Directory

- `paper.tex` — Complete AMS-style LaTeX source.
- `paper.pdf` — Compiled manuscript (zero LaTeX warnings, zero overfull hboxes, visually audited page by page).
- `references.bib` — 100%-verified BibTeX bibliography.
- `verification.py` — Standalone Python 3 stdlib-only verification suite covering all 7 computational and algebraic verification modules.
- `proof_audit.md` — 9-point adversarial proof audit.
- `novelty_check.md` — Literature novelty assessment (`provisional novelty`) and AI-assistance disclosure.

## Reproduction

Run the standalone verification script (requires only Python 3.8+ standard library):

```bash
python3 verification.py
```

Compile the manuscript from source:

```bash
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```
