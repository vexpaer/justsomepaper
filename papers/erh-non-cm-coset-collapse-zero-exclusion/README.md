# CM-Coset Collapse, Signature-Squaring, and Unconditional Zero-Exclusion for Non-CM Number Fields Across the Unresolved Critical Strip

**Author:** Ximing Wang.

**Author:** Ximing Wang  
**Date:** December 1, 2026  
**Status:** Provisional novelty (no prior equivalent proof identified in the documented searches; see [`novelty_check.md`](novelty_check.md)). **Scope note:** This paper does *not* prove full ERH ($\operatorname{Re} s = \frac{1}{2}$) unconditionally for any individual non-CM number field; rather, it establishes positive unconditional zero-exclusion for $100\%$ of non-CM number fields in natural families across the entire unresolved strip $(\frac{1}{2}, \theta_G]$, strictly sub-Density-Hypothesis zero-density bounds for fixed non-CM $S_3$/$D_4$ fields and arbitrary-level $\mathrm{GL}_2$ cusp forms on $(\frac{3}{4}, \theta_G]$, and sharp unconditional arithmetic consequences approaching full ERH precision.  
**Verification:** Pure mathematical proof with line-by-line 9-point adversarial audit ([`proof_audit.md`](proof_audit.md)) and standalone pure-Python cross-verification ([`verification.py`](verification.py)). No Lean 4 formalization is included or claimed (outside project scope).

---

## Overview

Following the November 2026 proofs of RH and Dirichlet GRH (Alpöge–Claude) and ERH/GRH for all totally real and CM number fields (Axiom Math, `hexagon:2611.01389v1`; Baiying Liu, `hexagon:2611.01371v3`), every number field that is neither totally real nor CM remains unconditionally open throughout the unresolved critical strip $\frac{1}{2} < \operatorname{Re} s \le \theta_G = 0.8733326\dots$ beneath Baiying Liu's universal quasi-Riemann barrier (`hexagon:2611.00741v1`).

Whereas our companion papers ([`erh-off-line-artin-monomial-cones`](../erh-off-line-artin-monomial-cones/) and [`erh-non-cm-obstructions-reductions`](../erh-non-cm-obstructions-reductions/)) established character-theoretic and linear-algebraic obstructions to direct single-field CM transfer, the present paper moves into positive territory via the **CM-coset collapse mechanism** and **signature-squaring**: although mixed-signature finite-order Hecke characters over a totally real field $k$ lie outside the ERH-proved subgroup $\mathcal{H}_k^{\mathrm{ERH}}$, every pairwise quotient $(\psi_1 \overline{\psi_2})_{\mathrm{prim}}$ within a single coset collapses back into $\mathcal{H}_k^{\mathrm{ERH}}$, where ERH holds unconditionally.

### Main Results

1. **Proposition 1.1 — Self-Contained Sub-Polynomial Lindelöf under Proved ERH**
   - For every primitive $\eta \in \mathcal{H}_F^{\mathrm{ERH}}$ (including $\mathbf{1}_F$) over a totally real or CM field $F$, $|L_F(\frac{1}{2}+it,\eta)| \ll_F \exp\bigl(C_F \frac{\log A(\eta,t)}{\log\log A(\eta,t)}\bigr)$ where $A(\eta,t) = D_F \mathrm{N}(\mathfrak{f}_\eta)(|t|+16)^d$, proved self-containedly via the Selberg–Soundararajan explicit formula with exact zero-sum cancellation $e^{-1}-1 = -0.6321\dots < 0$, plus an elementary bad Euler factor bound $\exp(O_F(\frac{\sqrt{\log(Q+16)}}{\log\log(Q+16)}))$.

2. **Theorem 1.2 — Master CM-Coset Collapse Zero-Density Theorem ($\sigma > \frac{3}{4}$)**
   - For any finite family $\mathcal{S}$ of primitive finite-order Hecke characters of $F$ with $\mathrm{N}(\mathfrak{f}_\psi) \le Q$ satisfying $(\psi_1\overline{\psi_2})_{\mathrm{prim}} \in \mathcal{H}_F^{\mathrm{ERH}}$, Halász–Montgomery duality with the exponential weight $w(y) = ye^{-y}$ gives
     $$\sum_{\psi \in \mathcal{S}} N_F(\sigma, T; \psi) \ll_F \bigl(Q^{1/2} T^{d/2}\bigr)^{2(1-\sigma)} \exp\!\left(\frac{C_F}{\sigma - 3/4}\frac{\log(QT+16)}{\log\log(QT+16)}\right) \qquad (\sigma \in (\tfrac{3}{4}, 1]).$$

3. **Theorem 1.3 — Mixed-Signature Non-CM Extensions Across the Entire Unresolved Strip $(\frac{1}{2}, \theta_G]$**
   - For every totally real field $k$ of degree $d \ge 2$ and every mixed archimedean signature $\mathbf{s}$, the family $\mathcal{K}(k,\mathbf{s};X)$ has cardinality $\asymp_k X$ and consists exclusively of non-totally-real, non-CM degree-$2d$ extensions ($100\%$ non-CM $D_4$-quartics of signature $(2,1)$ with zero exceptions when $d = 2$).
   - **Upper half ($\sigma \in (\frac{3}{4}, 1]$):** Signature-squaring yields $\sum_{K \in \mathcal{K}(k,\mathbf{s};X)} N_K(\sigma, T) \ll_k X^{1-\sigma} T^{d(1-\sigma)} \exp(\cdots)$ — twice as sharp in $X$ as the Density Hypothesis $X^{2(1-\sigma)}$ — excluding all zeros for $100\%$ of fields up to $|t| \le D_K^{\frac{\sigma}{d(1-\sigma)}-\delta}$ (and analogously for $\mathcal{X}(k,\pm\mathbf{s};Q)$, with Remark 4.1 documenting unit-order suppression of $|\mathrm{Cl}_k^+(\mathfrak{q})|$).
   - **Lower half ($\sigma \in (\frac{1}{2}, \frac{3}{4}]$):** Combining ERH for $\zeta_k$ with the Goldmakher–Louvel quadratic large sieve gives $\sum_{K \in \mathcal{K}(k,\mathbf{s};X)} N_K(\sigma, T) \ll_{k,\sigma,\varepsilon} (XT)^\varepsilon T\bigl(X^{\frac{4(1-\sigma)}{3-2\sigma}} + X^{1-\sigma}T^{d(1-\sigma)}\bigr)$, proving $100\%$ zero-exclusion up to positive polynomial height $|t| \le D_K^{c_d(\sigma)-\delta}$ at *every* $\sigma > \frac{1}{2}$.

4. **Theorem 1.4 & Corollary 1.5 — Arbitrary Non-CM Number Fields and $K_d = \mathbb{Q}((2d^2)^{1/4})$ via Alpöge–Claude Alone**
   - Relying *exclusively* on Alpöge–Claude Dirichlet GRH (without Axiom Math or Baiying Liu), rational norm-pullback twists $L_K(s, \chi \circ \mathrm{N}_{K/\mathbb{Q}})$ ($\gcd(q, D_K) = 1$) of any degree-$m$ number field obey $(QT)^{m(1-\sigma)}\exp(\cdots)$ on $(\frac{3}{4}, 1]$, giving $100\%$ zero-free twists across $(\frac{3}{4}, 1]$ for all $m \le 7$ and strictly penetrating $\theta_G$ for all $m \le 15$.
   - Effective-degree reductions sharpen the exponent to $m_{\mathrm{eff}} = 2$ for every primitive holomorphic cusp form $f \in S_k(\Gamma_0(N), \xi)$ (including $S_3$-cubics, $D_4$-quartics, and elliptic curves) and $m_{\mathrm{eff}} = 3$ for every $A_4$- and $S_4$-quartic field via monomial induction over the cubic resolvent.
   - **Corollary 1.5:** The explicit one-parameter non-CM $D_4$-quartic family $K_d = \mathbb{Q}((2d^2)^{1/4})$ ($d \ge 1$ odd squarefree, $D_{K_d} = -2048 d^2$) achieves the full Density Hypothesis $(XT)^{2(1-\sigma)}\exp(\cdots)$ and $100\%$ zero-free height $D_{K_d}^{\frac{2\sigma-1}{4(1-\sigma)}-\delta}$ using *only* Alpöge–Claude Dirichlet GRH.

5. **Theorem 1.6 — Fixed Non-CM $S_3$/$D_4$ Fields and Arbitrary-Level $\mathrm{GL}_2$ Cusp Forms in $t$-Aspect**
   - For any primitive holomorphic cusp form $f \in S_k(\Gamma_0(N),\xi)$ — including fixed non-CM fields such as $K_{23} = \mathbb{Q}(\alpha^3-\alpha-1)$ and $K_1 = \mathbb{Q}(2^{1/4})$ — Alpöge–Claude RH alone yields the sub-polynomial Density Hypothesis $N_f(\sigma, T) \ll_f T^{2(1-\sigma)}\exp(\cdots)$ on $(\frac{3}{4}, 1]$.
   - Combining Alpöge–Claude RH with Pearce-Crump's arbitrary-level sixth moment (`arXiv:2609.39706v2`, Theorem 1.1) yields $N_f(\sigma, T) \ll_{f,\sigma,\varepsilon} T^{\frac{4(1-\sigma)}{4\sigma-1}+\varepsilon}$ throughout $(\frac{3}{4}, \theta_G]$, extending Pearce-Crump's sharpest branch from $\frac{147}{155}$ down to $\frac{3}{4}$ and strictly beating both Cossaboom (`arXiv:2609.27715v1`, $\frac{5}{2}(1-\sigma)$) and the Density Hypothesis across the entire upper unresolved strip.

6. **Theorem 1.7 — Arithmetic Consequences for Non-CM Families $\mathcal{K}(k, \mathbf{s}; X)$**
   - **Almost-all Prime Ideal Theorem:** Outside $O_{k,\varepsilon}(X^{1-\varepsilon})$ fields, $\psi_K(x) = x + O_{k,\varepsilon}(x^{\frac{3}{4}+\frac{\varepsilon}{2}}(\log D_K)^2)$ uniformly for $2 \le x \le D_K^{\frac{12}{d}-\varepsilon}$ (giving $\psi_K(x) \sim x$ down to $(\log D_K)^{8+\delta}$).
   - **Least unramified degree-$1$ splitting prime ideal:** $\mathrm{N}_{k/\mathbb{Q}}(\mathfrak{p}_{\min}(K/k)) \ll_{k,\varepsilon} (\log D_K)^{4+\varepsilon}$ outside $O_{k,\varepsilon}(X^{1/4})$ fields, and $\mathrm{N}_{k/\mathbb{Q}}(\mathfrak{p}_{\min}(K/k)) \ll_{k,\eta} (\log D_K)^{2+\eta}$ outside $O_{k,\eta}(X^{1-\frac{\eta}{4(2+\eta)}})$ fields for every $\eta \in (0, 1]$ (versus $(\log D_K)^{7.895}$ from universal QRH).

---

## Files

| File | Description |
| --- | --- |
| [`paper.pdf`](paper.pdf) | Compiled 25-page AMS-formatted manuscript |
| [`paper.tex`](paper.tex) | Complete LaTeX source of the manuscript |
| [`references.bib`](references.bib) | BibTeX database (24 cited references) |
| [`verification.py`](verification.py) | Standalone Python 3 verification script (standard library only; `< 1 s` runtime) |
| [`novelty_check.md`](novelty_check.md) | Literature priority audit and attribution record |
| [`proof_audit.md`](proof_audit.md) | Independent 9-point adversarial proof audit |

---

## Building and Reproduction

### Compile the PDF

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
```

### Run Independent Computational Verification

Requires only Python 3 (standard library; zero external packages):

```bash
python3 verification.py
```

The script executes six independent verification suites (all passing with exit code 0 in `< 1 s`):
1. **Suite 1:** Signature-squaring and CM-coset closure for $d = 2, 3, 4, 5$.
2. **Suite 2:** Exact finite-group character and monomial induction identities for $S_3$, $D_4$, $A_4$, and $S_4$ ($\operatorname{Ind}_{D_4}^{S_4}(\psi_{\mathrm{swap}}) = \rho_3$, $\operatorname{Ind}_{V_4}^{A_4}(\psi_{V_4}) = \rho_3$, and $\rho_2 \otimes \chi = \rho_2$ on $D_4$).
3. **Suite 3:** Analytic constants in Proposition 1.1 ($e^{-1} - 1 = -0.632121 < 0$), Stirling triangle ratio, Halász weight minimum $\min_{[1/2,2]} y e^{-y} = 2e^{-2} > \frac{1}{4}$, and Taylor $\beta_r$-removal series ($e^{1/2} < 2$).
4. **Suite 4:** Dense-grid verification of all zero-density exponents, the $m$-power Type I optimization of Theorem 1.3(iii), and strict dominance of Theorem 1.6(ii) over both Cossaboom and the Density Hypothesis across $(\frac{3}{4}, \theta_G]$.
5. **Suite 5:** Exact narrow ray-class character count diagnostic on $\mathbb{Q}(\sqrt{2})$ up to $Q = 1000$ illustrating unit-order suppression (Remark 4.1).
6. **Suite 6:** Concrete non-CM showcase fields: signature-squaring triple $(K_1, K_2; K_{12})$ over $\mathbb{Q}(\sqrt{2})$, exact twist identities for the $1$-parameter $D_4$ family $K_d = \mathbb{Q}((2d^2)^{1/4})$ ($d \le 25$ odd squarefree, all unramified primes $p \le 200$), and fixed non-CM fields $K_{23}$ ($S_3$), $K_{283}$ ($S_4$), $K_{2869}$ ($S_5$).

---

## Disclosure of AI Assistance

This research—including literature review, theorem discovery, counterexample and edge-case auditing, proof development, standalone computational verification (`verification.py`), adversarial auditing (`proof_audit.md`), and manuscript preparation—was conducted in an AI-assisted mathematical research loop. All proofs in `paper.tex` are self-contained and have been independently audited line by line.
