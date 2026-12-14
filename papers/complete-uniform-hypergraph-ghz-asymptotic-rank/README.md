# Super-Exponential Improvement on the Asymptotic Rank Exponent of Complete Uniform Hypergraphs and Multipartite GHZ Network Tensors

**Formalization Status:** Unformalized (`未形式化` — exact integer/rational verification in `verify_round24.py`; no Lean 4 formalization is claimed or included).

## Overview

In the *"Euclidean geometry in the asymptotic spectrum of tensors"* program (OpenAI Preprint 379; H. Zhou, `arXiv:2611.38525v3`, Dec. 7, 2026), Zhou's **Corollary 5.11** established the first strictly nontrivial upper bound on the asymptotic rank exponent $\Gamma_{\mathbb{F}}(K_k^{(r)})$ of complete $r$-uniform hypergraph tensors for $r \ge 4$ and $k \ge 2r - 1$:
$$\sigma_r(k) := 1 - \frac{\Gamma_{\mathbb{F}}(K_k^{(r)})}{\binom{k}{r}} \ge \frac{1}{(2r - 1)!} = \exp(-2r \ln r + O(r)).$$

This paper proves a **super-exponential improvement** over every field $\mathbb{F}$, for every $r \ge 4$ and every $k \ge 2r - 1$:
$$\sigma_r(k) \ge \sigma_r(2r - 1) \ge \frac{4}{11 r \binom{2r - 1}{r} \prod_{j=5}^{r} \log_2(32 j)} \ge \frac{8}{11 r \cdot 4^r \prod_{j=5}^{r} \log_2(32 j)} = \exp\!\big(-r \ln\ln r - (\ln 4 + o(1)) r\big).$$

### Highlights
- **Main Theorem (Theorem 1.1):** Telescoping closed-form saving for all $r \ge 4$, $k \ge 2r - 1$, and all fields $\mathbb{F}$, eliminating the factorial loss in Zhou Corollary 5.11 by pairing the $\mathrm{CAT}(0)$/shadow-graph exact base cases ($\Gamma_{\mathbb{F}}(K_4) = 4$, $\Gamma_{\mathbb{F}}(K_6^{(3)}) = 18$) with binomial-weighted $q$-optimization in Zhou's two-block shared-label restriction (Lemma 5.9).
- **Exact Integer-$q$ Certificates (Section 5, Table 1):**
  - $r = 4$ ($q = 5$): $\delta_4(7) > 1/11$, $\sigma_4(k) \ge 1/385 \approx 2.597 \times 10^{-3}$ (**$13.09\times$** Zhou's $1/7!$).
  - $r = 5$ ($q = 870$): $\delta_5(9) > 1/60$, $\sigma_5(k) \ge 1/7560 \approx 1.323 \times 10^{-4}$ (**$48.00\times$** Zhou's $1/9!$).
  - $r = 10$ ($q = 2^{29861}$): $\sigma_{10}(k) \ge 2.900 \times 10^{-11}$ (**$3.53 \times 10^6\times$** Zhou's $1/19!$).
  - $r = 12$ ($q = 2^{959963}$): $\sigma_{12}(k) \ge 5.586 \times 10^{-14}$ (**$1.44 \times 10^9\times$** Zhou's $1/23!$).
- **Mid-Cut Exactness (Proposition 5.1):** Proves that for the $m = 1$ complement pairing on $K_{2r}^{(r)}$, every retained hyperedge of $H_S$ at $|S| = r$ crosses $(S, [2r]\setminus S)$, so $\Gamma_{\mathbb{F}}(H_S) = \binom{2r}{r} - 1$ ($\Delta(r, r) = 1$ exactly), explaining why the odd-vertex involution on $K_{2r-1}^{(r)}$ removes the mid-cut bottleneck.
- **Quantum Information Corollary (Corollary 6.1):** Over $\mathbb{F} = \mathbb{C}$, gives a super-exponentially sharper guaranteed asymptotic $\mathsf{GHZ}_k$ entanglement compression rate for complete $r$-body $\mathsf{GHZ}$ quantum networks $|\mathsf{HT}_q(K_k^{(r)})\rangle = \bigotimes_{e \in \binom{[k]}{r}} |\mathsf{GHZ}_r(q)\rangle_e$ under asymptotic SLOCC. Strictly asymptotic ($n \to \infty$); makes no claim about finite-copy tensor rank or single-copy LOCC.

## Files
- `paper.tex` — Complete self-contained LaTeX manuscript (8 pages, compiles cleanly with `pdflatex` with 0 errors and 0 warnings).
- `verify_round24.py` — Exact integer / `fractions.Fraction` verification script (4 suites: combinatorial involutions & mid-cut bipartiteness, $r=4$ integer-power certificate, telescoping induction for $r=5\dots 30$, and integer-$q$ certificates for $r=4\dots 12$).

## Running Verification
```bash
python3 verify_round24.py
```
