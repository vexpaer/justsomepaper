# Breaking the Abstract Weil Sharpness Barrier on $\mathrm{GL}_m$: Clipped-Energy Distinct-Zero Bounds, Unconditional Multiplicity--Critical-Line Rigidity, Degree-Weighted Non-CM Dedekind Records, and Truncation Barriers

**Author:** Ximing Wang.

**Author:** Ximing Wang  
**Date:** December 2, 2026  
**Status:** Pure mathematical manuscript with standalone stdlib-only exact integer-interval Python verification (`Q = 10^24`) and 9-point adversarial proof audit (no Lean 4 formalization). Full ERH ($\operatorname{Re} s = \frac{1}{2}$) and global zero-free half-planes beyond Baiying Liu's $\theta_G = 0.8733326\ldots$ remain open for every individual non-CM number field.

## Overview and Main Results

Paper 4 (`erh-non-cm-critical-line-distinct-zeros`) proved unconditional distinct-zero proportions $B_m^{\mathrm{P4}} = (2m+1-R_{1/m}^*)/(m(m+1))$ for cuspidal $\mathrm{GL}_m$ $L$-functions ($47.2339\%$ on $\mathrm{GL}_2$, $32.4091\%$ on $\mathrm{GL}_3$, $24.5838\%$ on $\mathrm{GL}_4$) and proved that these constants are *strictly sharp* from $(\operatorname{tr} A, \|A\|_{\mathrm{HS}}^2)$ alone. This paper shatters that abstract sharpness barrier unconditionally on $\mathrm{GL}_2, \mathrm{GL}_3, \mathrm{GL}_4$, sets new unconditional non-CM Dedekind distinct-zero records beating both Paper 4 and Kintali (2026), establishes the first unconditional $\mathrm{GL}_m$ multiplicity--critical-line rigidity theorems breaking $60\%$ and $70\%$ on $\mathrm{GL}_2$, and proves exact truncation, Sylvester--Levinson, and QRH barriers:

1. **Unconditional Strict-Support $\mathrm{GL}_m$ & Product Pair Correlation (Theorem 1.1 & Lemma 2.1):** Resolvent--Plancherel + polarized Wiener--Ikehara orthogonality (requiring only Jacquet--Shalika/Shahidi nonvanishing on $\operatorname{Re} s = 1$ and the Cauchy-root prime-power lemma) establishes the exact unweighted pair-correlation energy asymptotic for every primitive unitary cuspidal $\mathrm{GL}_m(\mathbb{A}_\mathbb{Q})$ representation ($m \le 4$ or tempered, self-dual or non-self-dual) and integer-weighted products, with no Gabor discretization.
2. **$m$-Weighted Clipped Gram Inequality, Selberg-Majorant Obstruction, & Close-Pair Hybrid (Theorem 1.2 & Proposition 3.2):** Proves $\operatorname{tr}\varphi_c(D^{1/2}UD^{1/2}) - \operatorname{tr} D^2 \ge m^2\operatorname{tr}\Psi_\tau(U)$ for all $m \le d_i \le m+1$ and $c \ge \max(m+m\tau,\, m+1+\frac{m^2}{m+1}\tau)$ (extending Knausgård's $m=1$ inequality with an $m^2$ amplification factor); proves via Poisson summation why unclipped Selberg-majorant separation fails on $\mathrm{GL}_m$ ($m \ge 2$); and introduces a close-pair/clipped-block hybrid nearly doubling admissible block lengths without a Selberg majorant.
3. **Breaking Paper 4's Abstract Sharpness Barrier on $\mathrm{GL}_2, \mathrm{GL}_3, \mathrm{GL}_4$ (Theorem 1.3):** Certified by $100\%$ exact fixed-point integer interval arithmetic (`Q = 10^24`, `H = 1024`, zero floating-point trust):
   - $\mathrm{GL}_2$: $\liminf N_{d,\pi}(T)/N_\pi(T) \ge \mathbf{0.47242107} > 47.242\%$ (beats Paper 4 ceiling `0.47233936`).
   - $\mathrm{GL}_3$: $\liminf N_{d,\pi}(T)/N_\pi(T) \ge \mathbf{0.32410979} > 32.410\%$ (beats Paper 4 ceiling `0.32409131`).
   - $\mathrm{GL}_4$: $\liminf N_{d,\pi}(T)/N_\pi(T) \ge \mathbf{0.24584112} > 24.584\%$ (beats Paper 4 ceiling `0.24583769`).
4. **Multiplicity-Flattened Degree-Weighted Operators & Non-CM Dedekind Records (Theorem 1.4):** Strictly beats both Paper 4 and Kintali (2026) unconditionally across benchmark non-CM fields:
   - $K_1 = \mathbb{Q}(2^{1/4})$ and all non-CM $D_4$-quartics ($M = 6$): **$\ge 23.8140\%$** (vs. Kintali `23.7539%`, Paper 4 `23.6170%`).
   - $K_{23} = \mathbb{Q}(\alpha^3-\alpha-1)$, $K_2 = \mathbb{Q}(2^{1/3})$, and all mixed $S_3$-cubics: **$\ge 31.4947\%$** (vs. Paper 4 `31.4892%`, Kintali `31.4884%`).
   - All $A_4/S_4$-quartics: **$\ge 24.3082\%$** (vs. Paper 4 `24.3068%`, Kintali `24.1684%`).
   - Galois $S_3$-sextics $\widetilde{K}_{23}$ ($M = 6$): **$\ge 15.8760\%$** (vs. Kintali `15.8752%`, Paper 4 `15.7446%`).
   - All $D_5$-quintics: **$\ge 19.3347\%$** (vs. Kintali `19.3346%`).
5. **Unconditional $\mathrm{GL}_m$ Multiplicity--Critical-Line Rigidity Breaking $60\%$ & $70\%$ on $\mathrm{GL}_2$ (Theorem 1.5 & Corollary 1.6):**
   - Exact optimal-threshold transition $t^* = \max(2+\sqrt{2}, R_{1/m}^*)$ (upgrading $\mathrm{GL}_4$'s $N_{\le 2\cup 0}/N_\pi$ from `20.65%` to `23.47%`) and closed-form average rigidity $(N_{\le r,\pi}+N_{0,\pi})/(2N_\pi) \ge \frac{r+1}{rR_{1/m}^*} - \frac{1}{2r}$ ($> 42.337\%$ for $r=1$ on $\mathrm{GL}_2$).
   - Exact-certified $2$-point Selberg-majorant interaction on $P_1$ breaks $60\%$ and $70\%$ unconditionally on $\mathrm{GL}_2$: **$N_{s\cup 0}/N_\pi \ge 60.0263\% > 3/5$**, **$N_{\le 3}/N_\pi \ge 60.0263\% > 3/5$**, **$N_{\le 2\cup 0}/N_\pi \ge 70.0191\% > 7/10$**, and $N_{\le 3\cup 0}/N_\pi \ge 73.3502\%$.
   - Coupling with CM-core ERH (zero off-line collisions): **$K_1$ / non-CM $D_4$-quartics** satisfy $N_{s\cup 0}/N_K \ge \mathbf{80.013\%} > 4/5$ and $N_{\le 2\cup 0}/N_K \ge \mathbf{85.009\%}$; **$K_{23}, K_2$ / mixed $S_3$-cubics** satisfy $N_{s\cup 0}/N_K \ge \mathbf{73.350\%}$ and $N_{\le 2\cup 0}/N_K \ge \mathbf{80.012\%} > 4/5$.
6. **Exact Truncation Equivalence, Sylvester--Levinson Sharpness, & QRH Barriers (Theorem 1.7):** Derives conditional $X = T^\alpha$ thresholds ($\alpha_{\mathrm{SL}} = 1.00841\ldots$, $\alpha_0 = 1.10039\ldots$, $> 67.3538\%$ simple on-line at $\alpha = 2$), Gallagher short-interval prime-variance equivalence for $X = T^{1+\delta}$, an explicit trace-$2$ pair-by-pair witness proving abstract sharpness of Paper 4's threshold $1 - 2/R_{1/2}^* \approx 0.0766236$, and three structural barriers obstructing global QRH below $\theta_G$ on $K_1$ and $K_2$.

## Files in This Directory

- `paper.tex` — Complete AMS-style LaTeX source.
- `paper.pdf` — Compiled 20-page manuscript (zero LaTeX warnings, zero overfull hboxes, visually audited page by page).
- `references.bib` — 100%-verified BibTeX bibliography.
- `verification.py` — Standalone Python 3.8+ stdlib-only exact integer-interval verification suite covering all 7 modules (runs in $\approx 11$ seconds, zero failures).
- `proof_audit.md` — 9-point adversarial proof audit.
- `novelty_check.md` — Primary-source literature novelty assessment (`provisional novelty`) and AI-assistance disclosure.

## Reproduction

Run the standalone exact integer-interval verification script (requires only Python 3.8+ standard library):

```bash
python3 verification.py
```

Compile the manuscript from source:

```bash
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```
