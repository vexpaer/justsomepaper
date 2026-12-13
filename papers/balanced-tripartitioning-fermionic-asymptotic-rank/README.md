# Unconditional Super-Dimensional Asymptotic Rank of Balanced Tripartitioning Tensors and Tripartite Fermionic Slater States

- **Author**: Ximing Wang (with AI assistance)
- **Date**: 2026-12-13
- **Status**: Complete analytic proof (`paper.tex`, `pdflatex` 9 pages, 0 errors) + independent 50-digit & exact combinatorial verification (`verify_bounds.py`, 5/5 checks PASS)
- **Lean 4 formalization**: **未形式化** (Unformalized; no Lean CI badge)
- **Provisional O.W.L. Rating**: 🐦‍🔥 **O** (provisional 92 pts; independent O-gate review recorded in `ratings.json`)

## Main Results

Over **every** field $\mathbb{F}$, using the matrix multiplication exponent $\omega_{\mathbb{F}} = 9/4$ established via Euclidean geometry in the asymptotic spectrum of tensors (OpenAI, November 24, 2026), we prove via a two-level zero-penalty block-Laser decomposition that both:

1. the **balanced tripartitioning tensors** $P_m(x,y,z) = \sum_{A\sqcup B\sqcup C=[3m],\,|A|=|B|=|C|=m} x_A y_B z_C$ of shape $D_m \times D_m \times D_m$ ($D_m = \binom{3m}{m}$; Pratt, STOC 2024; Björklund–Kaski–Koana–Nederlof, ICALP 2026), and
2. the **tripartite $m$-fermion Slater determinant states** (exterior multiplication tensors) $P_m^{\mathrm{skew}} = |\mathcal{A}_{3m}\rangle_{(A,B,C)} \in \Lambda^m(\mathbb{F}^{3m})^{\otimes 3}$

satisfy:
$$\widetilde{\mathrm{R}}_{\mathbb{F}}(P_m),\; \widetilde{\mathrm{R}}_{\mathbb{F}}(P_m^{\mathrm{skew}}) \;\ge\; 2^{(c_4 - o(1))\cdot 3m} \;=\; \binom{3m}{m}^{\sigma_4 - o(1)},$$
with $c_4 = 0.9581846771\ldots$ ($2^{c_4} = 1.9428636781\ldots$) and $\sigma_4 = c_4 / H(1/3) = \mathbf{1.0434379005\ldots} > 1$.

### Consequences
- **Balanced tripartitioning exponent & permanent circuit barrier**: $\sigma_{\mathbb{F}}(P_{\mathbb{N}}) \ge 1.0434379\ldots > 1$ over every field $\mathbb{F}$, closing **48.82%** of the open gap $[1,\; H(1/3)^{-1} \approx 1.088974]$ between flattening and Ryser's $2^n$ upper bound, and ruling out BKKN Kronecker-scaling uniform permanent circuits below $2^{0.9581846\,n} \approx 1.94286^n$.
- **Simultaneous fixed-$d$ refutation of Strassen's Asymptotic Rank Conjecture**: Combined with BKKN's Kronecker scaling theorem (ICALP 2026, Theorems 1.1 & 3.3), $\widetilde{\mathrm{R}}_{\mathbb{F}}(P_d) \ge \binom{3d}{d}^{1.0434379\ldots}$ for **every fixed** $d \ge 1$.
- **Quantum entanglement**: For $\mathbb{F} = \mathbb{C}$, the asymptotic SLOCC entanglement cost of the tripartite $m$-fermion Slater state $|\mathcal{A}_{3m}\rangle_{(A,B,C)} = P_m^{\mathrm{skew}}$ exceeds its flattening rank $D_m = \binom{3m}{m}$ by an exponential factor $\ge (1.02803 - o(1))^{3m}$.
- **Exact $\omega=2$ threshold**: Our one-level ($s=2$) bound satisfies $\sigma_2(2) = 1$ identically ($2^{3c_2(2)} = 27/4$) and $\sigma_2(\omega) > 1$ iff $\omega > 2$, explaining why super-dimensional lower bounds were inaccessible prior to $\omega_{\mathbb{F}} = 9/4$.

## Reproduction

```bash
python3 verify_bounds.py
pdflatex paper.tex && pdflatex paper.tex
```
