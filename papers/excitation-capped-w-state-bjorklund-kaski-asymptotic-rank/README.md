# Asymptotic Rank Lower Bounds, Quantum Functionals, and SLOCC Irreversibility of Excitation-Capped $W$-States and the Björklund–Kaski Set-Partitioning Tensors

- **Manuscript**: [`paper.tex`](paper.tex) (source; revised proof in § Exact asymptotic subrank and finite cap loss)
- **Independent verification**: [`verify_round15.py`](verify_round15.py) (5/5 suites PASS: combinatorial supports, SymPy symbolic stationarity/concavity, 60-digit `mpmath`, zero-entropy-penalty rank/Lagrange certificates, and exact rational witness)
- **Lean 4 formalization status**: **未形式化** (not formalized in Lean 4; no CI badge)
- **O.W.L. grade**: 🥚 Pending independent O-gate proof, scope, and priority audit

## Main Results

For integers $k \ge 3$ and $\lceil k/3\rceil \le t \le k-1$, let $Q_{k,t} = \Pi_{\le t}^{\otimes 3}|W_3\rangle^{\otimes k} \in (\mathbb{F}^{d_{k,t}})^{\otimes 3}$ be the $t$-excitation-capped $k$-copy $W$-state (equivalently, the $t$-capped $3$-way set-partitioning tensor) over an arbitrary field $\mathbb{F}$. Using the equilateral Euclidean spectral point $\phi \in \Delta(\mathcal{T}_3)$ with profile $P(\phi) = (\frac{3}{4},\frac{3}{4},\frac{3}{4}) \in \mathcal{E}_3$ (OpenAI Mathematics, Nov. 24, 2026) and nested zero-entropy-penalty laser decompositions certified by a Kullback–Leibler uniqueness lemma:

1. **Refutation of ARC for Björklund–Kaski's $7\times 7\times 7$ tensor $Q_3 = Q_{3,2}$ (STOC 2024)**:
   $$\widetilde{Q}_{\mathbb{F}}(Q_3) = F_{(1/3,1/3,1/3)}(Q_3) = 3 + 2\sqrt{3} \approx 6.464102 < 7 < 3\cdot 2^{1/12} + 2^{23/24}\cdot 3^{5/8} \approx 7.039283 \le \widetilde{R}_{\mathbb{F}}(Q_3) \le 8,$$
   giving $\sigma(Q_3) = \log_7 \widetilde{R}_{\mathbb{F}}(Q_3) \ge 1.00287587 > 1$ and strict asymptotic SLOCC irreversibility $\eta(Q_3) \ge 1.04567537 > 1$ over every field $\mathbb{F}$.
2. **Exact algebraic bounds for $Q_{4,2}$ ($11\times 11\times 11$) and $Q_{5,2}$ ($15\times 15\times 15$)**:
   - $\phi(T(4;1,1,2)) \ge 2^{7/4}(1+2^{5/4})^{1/3} \approx 5.047079$, yielding $\widetilde{Q}_{\mathbb{F}}(Q_{4,2}) = F(Q_{4,2}) \approx 10.821568 < 11 < 12.182650 \le \widetilde{R}_{\mathbb{F}}(Q_{4,2}) \le 16$.
   - $\widetilde{Q}_{\mathbb{F}}(Q_{5,2}) = F(Q_{5,2}) = 15 < 16.993830 \le \widetilde{R}_{\mathbb{F}}(Q_{5,2}) \le 32$, and exact identity $F_{(1/3,1/3,1/3)}(Q_{3m-1,m}) = \binom{3m}{m} = d_{3m-1,m}$ for all $m \ge 1$.
3. **Infinite-family phase transition and exponential three-way separation**:
   - Explicit rational witness on $|W_3\rangle^{\otimes 4}$ gives $\phi(|W_3\rangle) \ge 1.94366832 = 2^{r_*}$ ($r_* \ge 0.95878205 > h(1/3)$) and critical threshold $\alpha_* = h^{-1}(r_*) \ge 0.38105260$.
   - For every $\alpha \in (\frac{1}{3}, \alpha_*)$ and sufficiently large $k$, $\widetilde{Q}_{\mathbb{F}}(Q_{k,\lfloor \alpha k\rfloor}) \le 2^{h(1/3)k} \ll d_{k,\lfloor \alpha k\rfloor} = 2^{h(\alpha)k+o(k)} \ll 2^{r_* k - o(k)} \le \widetilde{R}_{\mathbb{F}}(Q_{k,\lfloor \alpha k\rfloor}) \le 2^k$, contrasting with $\lim_{k\to\infty}\sigma(Q_{k,\lfloor \alpha k\rfloor}) = 1$ for $\alpha \in [\frac{1}{2}, 1]$.

4. **Exact asymptotic subrank and cap loss:** the three displayed entropy values are exact subranks by Strassen's tight-tensor theorem and symmetry. For every feasible cap the normalized subrank lies between the probability that all three random color counts pass the cap and the probability that one count lies in the active size range. At any fixed cap ratio above $1/3$, the normalized subrank approaches one exponentially. For deficits $s=3t-k\le4$ (with $s\le t$), its exact algebraic value comes from a single binomial tilt; see the new proof and [independent check](verify_subrank.py).

## Attribution & Scope Boundaries

- Does **not** claim first refutation of the general Asymptotic Rank Conjecture (OpenAI Mathematics, Nov. 24, 2026) or of the Set Cover Conjecture (Chen–Mao–Zhang, Dec. 3, 2026).
- Explicitly credits our companion balanced-tripartitioning paper (`papers/balanced-tripartitioning-fermionic-asymptotic-rank/`) for the endpoint $\alpha = \frac{1}{3}$ exponent $1.04408843$.
- Strictly separates asymptotic invariants ($\widetilde{R}_{\mathbb{F}}, \widetilde{Q}_{\mathbb{F}}$) from finite-copy rank.

- The rank bound for the Björklund–Kaski tensor rules out its rank-7 asymptotic decomposition, not a lower bound on Set Cover running time. The intermediate cap/rank transition is not determined by the uncapped W rank.
