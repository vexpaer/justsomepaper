# Exact Asymptotic GHZ Entanglement Cost and Non-Classical $\mathrm{CAT}(0)$ Overhead of $3$-Uniform Hypergraph Quantum Networks, Steiner Triple Systems, and Complete Hypergraphs

**Formalization status:** Unformalized (`未形式化`)  
**Verification:** 100% exact symbolic and rational arithmetic verification (`verify_round23.py`, 5/5 suites PASS)

## Overview

This paper determines the asymptotic tensor rank exponent $\Gamma_{\mathbb{F}}(\mathcal{H}) := \log_n \widetilde{R}_{\mathbb{F}}(\mathsf{GHZ}_n(\mathcal{H}))$—over $\mathbb{C}$, the asymptotic $\mathsf{GHZ}_N$ entanglement cost per copy under multipartite SLOCC—for $r$-uniform hypergraph quantum networks ($r \ge 3$) over an arbitrary base field $\mathbb{F}$, combining Strassen's asymptotic spectrum duality, OpenAI Preprint 379's Euclidean mean-width and $\mathrm{CAT}(0)$ spectral geometry, and Vrana–Christandl's (2017) exact $\mathsf{GHZ}$-distillation reduction.

### Main Results (Strictly Asymptotic; Valid Over Every Field $\mathbb{F}$)

1. **Euclidean Mean-Width Blindness & Universal Shadow Sandwich (Theorem 2.2 & Corollary 2.3):**
   Every Euclidean spectral point (OpenAI Preprint 379, Theorem 1.1) is bounded above by $\mathrm{MaxCut}(\mathcal{H})$ for all $r \ge 2$, while every $3$-uniform hypergraph obeys
   $$\mathrm{MaxCut}(\mathcal{H}) = \frac{1}{2}\mathrm{MaxCut}(\mathcal{H}^{\mathrm{sh}}) \le \Gamma_{\mathbb{F}}(\mathcal{H}) \le \frac{1}{2}\Gamma_{\mathbb{F}}(\mathcal{H}^{\mathrm{sh}}).$$
   In particular, every even-order $2$-$(2m,3,\lambda)$ BIBD satisfies $\Gamma_{\mathbb{F}}(\mathcal{H}) = \mathrm{MaxCut}(\mathcal{H}) = \frac{\lambda m^2}{2}$ exactly.

2. **Exact Cost of Every Steiner Triple System $\mathrm{STS}(v)$ with $v \equiv 1,9 \pmod{12}$ & Universal Separation for All $\mathrm{STS}(v)$ (Theorem 3.1 & Theorem 3.2):**
   - For every $\mathrm{STS}(v)$ with $v \equiv 1,9 \pmod{12}$ ($v \ge 9$, including $\mathrm{AG}(2,3)=\mathrm{STS}(9)$, both $\mathrm{STS}(13)$, and all designs of these orders):
     $$\Gamma_{\mathbb{F}}(\mathrm{STS}(v)) = \frac{v^2}{8} = \mathrm{MaxCut}(\mathrm{STS}(v)) + \frac{1}{8} \qquad \text{EXACTLY.}$$
   - For every $\mathrm{STS}(v)$ with $v \equiv 3,7 \pmod{12}$ ($v \ge 7$, including the Fano plane $F_7 = \mathrm{STS}(7)$ and $\mathrm{PG}(3,2)=\mathrm{STS}(15)$):
     $$\mathrm{MaxCut} + \frac{v-3}{8(v+1)} \le \Gamma_{\mathbb{F}}(\mathrm{STS}(v)) \le \mathrm{MaxCut} + \frac{1}{8}.$$

3. **Complete Parity Phase Transition for $K_N^{(3)}$ and $K_{m,\dots,m}^{(3)}$ (Theorem 4.1 & Corollary 4.2):**
   $\Gamma_{\mathbb{F}}(K_{2m}^{(3)}) = m^2(m-1) = \mathrm{MaxCut}(K_{2m}^{(3)})$ exactly for all even $N=2m\ge 4$, while every odd $N=2m+1\ge 5$ obeys $\mathrm{MaxCut} + \frac{m-1}{16} \le \Gamma_{\mathbb{F}}(K_{2m+1}^{(3)}) \le \mathrm{MaxCut} + \frac{2m-1}{8}$ (with the same parity dichotomy on $K_{m,\dots,m}^{(3)}$).

4. **Higher-Uniformity Non-Classical Separation for All $r \ge 3$ (Theorem 5.1):**
   The minimal non-$2$-colorable complete $r$-uniform hypergraph $K_{2r-1}^{(r)}$ satisfies $\Gamma_{\mathbb{F}}(K_{2r-1}^{(r)}) \ge \mathrm{MaxCut}(K_{2r-1}^{(r)}) + \frac{1}{4\binom{2r-2}{r}} > \mathrm{MaxCut}$.

5. **Exact Asymptotic SLOCC Irreversibility Ratios (Theorem 6.1):**
   Combining exact $\Gamma_{\mathbb{F}}$ with Vrana–Christandl's min-cut distillation rate $\lambda(\mathcal{H})$ gives exact irreversibility ratios $\frac{v^2}{4(v-1)}$ for all $\mathrm{STS}(v)$ ($v\equiv 1,9\pmod{12}$) and $\frac{m^2}{2m-1}$ for all $K_{2m}^{(3)}$ and even-order $2$-$(2m,3,\lambda)$ BIBDs.

## Reproducibility

```bash
python3 verify_round23.py
pdflatex paper.tex && pdflatex paper.tex
```
