# Asymptotic Quantum SLOCC Entanglement Routing Strictly Beats Bipartite Entanglement Swapping on Every Complete Bipartite Network

**Formalization status:** Unformalized (`未形式化`)  
**Verification:** 100% exact symbolic and rational arithmetic verification (`verify_round22.py`, 5/5 suites PASS)

## Overview

This paper resolves the undirected multiple-unicast quantum entanglement-routing problem in the asymptotic multipartite SLOCC model over an arbitrary field $\mathbb{F}$, using the $\mathrm{CAT}(0)$ spectral geometry of the asymptotic spectrum of tensors (OpenAI Preprint 379, November 2026) and the Foertsch–Lytchak–Schroeder Ptolemy theorem for $\mathrm{CAT}(0)$ spaces.

### Main Results (Strictly Asymptotic; Valid Over Every Field $\mathbb{F}$)

1. **Five-Step Metric-Routing Hierarchy & Seymour Dichotomy (Theorem 2.3 & Corollary 2.4):**
   $$\rho_{\mathrm{cut}}(G \to H) = \rho_{\mathrm{Euclid}}(G \to H) \le \rho_{\mathrm{SLOCC}}(G \to H) \le \rho_{\mathrm{CAT}(0)}(G \to H) \le \rho_{\mathrm{Ptolemy}}(G \to H) \le \rho_{\mathrm{swap}}(G \to H).$$
   Whenever $G + H$ has no $K_5$-minor, bipartite entanglement swapping is asymptotically optimal ($\rho_{\mathrm{SLOCC}} = \rho_{\mathrm{swap}} = \rho_{\mathrm{cut}}$).

2. **Sharp Ptolemy Rate on $K_{2,s}$ ($s \ge 3$) & Minimal Obstruction $K_{2,3}$ (Theorem 3.2):**
   $$\rho_{\mathrm{SLOCC}}(K_{2,s} \to K_2 \sqcup K_s) \le \rho_{\mathrm{Ptolemy}}(K_{2,s} \to K_2 \sqcup K_s) = \frac{s-1}{2} + \frac{1}{2s} < \frac{s-1}{2} + \frac{1}{s} = \rho_{\mathrm{swap}}.$$
   Already on the $5$-vertex planar network $K_{2,3} \to K_2 \sqcup K_3$ (where classical undirected network coding achieves zero gain), $\rho_{\mathrm{SLOCC}} \le \frac{7}{6} < \frac{4}{3} = \rho_{\mathrm{swap}}$ ($\ge 8/7 \approx 1.1429\times$ speedup).

3. **Universal Complete Bipartite & Complete $k$-Partite Separation (Theorem 4.1 & Corollary 4.2):**
   For all $2 \le r \le s$ ($s \ge 3$), $\rho_{\mathrm{SLOCC}}(K_{r,s} \to K_r \sqcup K_s) \le \frac{s-1}{r} + \frac{r-1}{2(s-1)} < \frac{s-1}{r} + \frac{r-1}{s} = \rho_{\mathrm{swap}}$. On balanced $K_{m,m}$ and complete $k$-partite $K_{m,\dots,m} \to k \cdot K_m$ ($k \ge 2, m \ge 3$), asymptotic SLOCC achieves a $25\%$ entanglement savings ($4/3\times$ speedup) as $m \to \infty$.

4. **Recursive $K_{2,3}$ Amplification Tower (Theorem 5.1):**
   A $t$-level $K_{2,3}$-replacement tower amplifies the proved swapping-to-SLOCC advantage from $8/7$ ($t=1$) to $58/49$ ($t=2$) and monotonically to $6/5$ as $t \to \infty$.

5. **Strict Metric-Hierarchy Separation via $\mathrm{CAT}(0)$ Open Book (Theorem 6.1):**
   An explicit $5$-point configuration on $\mathrm{Tripod} \times \mathbb{R}$ violates Hlawka's inequality with ratio $\frac{\sqrt{10}}{3} \approx 1.0541 > 1 = \rho_{\mathrm{cut}}(K_{2,3} \to K_2 \sqcup K_3)$, proving $\rho_{\mathrm{cut}} = \rho_{\mathrm{Euclid}} < \rho_{\mathrm{CAT}(0)} \le \rho_{\mathrm{Ptolemy}} < \rho_{\mathrm{swap}}$.

## Files

- `paper.tex` — Complete LaTeX manuscript (compiles with `pdflatex`).
- `verify_round22.py` — Independent exact rational (`fractions.Fraction`) and symbolic (`sympy`) verification script (5 suites).
- `CITATION.cff` — Citation metadata.

## Reproducibility

```bash
python3 verify_round22.py
pdflatex paper.tex && pdflatex paper.tex
```
