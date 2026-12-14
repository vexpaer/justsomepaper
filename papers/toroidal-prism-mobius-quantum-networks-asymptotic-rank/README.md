# Exact Asymptotic GHZ Entanglement Cost of Toroidal, Prism, and Möbius Quantum Networks: Sharp Parity Transitions via Euclidean Spectral Geometry

> **Formalization status**: Unformalized (`未形式化`, no Lean 4 proof in this directory; independent exact rational verification script included in `verify_round21.py`).
> **OWL Rating**: 🥚 Pending. The main cycle/prism, toroidal-grid, and Möbius-ladder families overlap with OpenAI Preprint 379; isolate the genuinely incremental bipartite-product, antiprism, and icosahedron results before scoring.

## Problem & Main Results

We study the asymptotic rank exponent $\Gamma_{\mathbb{F}}(G) := \log_n \widetilde{R}_{\mathbb{F}}(\mathsf{GT}_n(G))$ of the EPR-network tensor $\mathsf{GT}_n(G)$ (over any field $\mathbb{F}$, with $\mathbb{F} = \mathbb{C}$ giving the asymptotic GHZ entanglement cost per copy of the quantum network state $|G\rangle$ under SLOCC) for structured families of 2D quantum repeater lattices, prism networks, Möbius ladders, antiprisms, and the icosahedron. All results sit strictly in the **asymptotic** regime $\widetilde{R}_{\mathbb{F}}(\mathsf{GT}_n(G)) = \lim_{k \to \infty} R_{\mathbb{F}}(\mathsf{GT}_n(G)^{\otimes k})^{1/k}$ and are strictly distinguished from finite-copy tensor rank $R_{\mathbb{F}}(\mathsf{GT}_n(G))$.

1. **Balanced-Defect Recoloring Criterion (Proposition 2.2)**: If $G$ has a maximum cut $(U,W)$ of size $M$ and a nonempty independent set $S \subseteq V(G)$ in which every vertex has $t$ neighbors in $U \setminus S$ and $t$ neighbors in $W \setminus S$, with $b = t|S| \le M/2$, then
   $$\Gamma_{\mathbb{F}}(G) \ge \omega_{\mathbb{F}}(M-b,\, b,\, b) = M + \frac{b^2}{4(M-b)} > \mathrm{MaxCut}(G).$$
2. **Exact Formula for Odd Prisms & Bipartite-Matched Products (Theorem 3.1 & Corollary 3.2)**: For every odd $m = 2h+1 \ge 3$ and every bipartite graph $H = (V_H, E_H)$ admitting a perfect matching (including $K_2$, even cycles $C_{2\ell}$, hypercubes $Q_r$, $K_{a,a}$, even paths $P_{2a}$, and all $r$-regular bipartite graphs),
   $$\Gamma_{\mathbb{F}}(C_m \mathbin{\square} H) = |V_H|(m-1) + m|E_H| = \mathrm{MaxCut}(C_m \mathbin{\square} H).$$
   For general bipartite $H$ with matching number $\nu(H)$, $\mathrm{MaxCut}(C_m \mathbin{\square} H) \le \Gamma_{\mathbb{F}}(C_m \mathbin{\square} H) \le \mathrm{MaxCut}(C_m \mathbin{\square} H) + \frac{|V(H)| - 2\nu(H)}{4(m-2)}$.
3. **Complete Parity Phase Transition for 2D Toroidal Quantum Lattices (Theorem 4.1)**: For all $m, n \ge 3$,
   $$\Gamma_{\mathbb{F}}(C_m \mathbin{\square} C_n) = \mathrm{MaxCut}(C_m \mathbin{\square} C_n) \iff \text{at least one of } m, n \text{ is even}.$$
   Specifically: $2mn$ if both even; $2mn - n$ if $m$ odd and $n$ even; strictly above $\mathrm{MaxCut} = 2mn - m - n$ by at least $\frac{4}{2mn - m - n - 4}$ when both $m,n$ are odd; and for square odd tori $C_m \mathbin{\square} C_m$ ($m \ge 3$ odd), an explicit diagonal-seam 3-coloring certifies $\Gamma_{\mathbb{F}}(C_m \mathbin{\square} C_m) \ge 2m^2 - 2m + \frac{m}{2(m-2)} > \mathrm{MaxCut} + \frac{1}{2}$ (exact value $27/2$ at $m=3$).
4. **All Möbius Ladders & Bipartite Products (Theorem 5.1 & Corollary 5.2)**: For every $k \ge 2$, $\Gamma_{\mathbb{F}}(M_{2k}) = \mathrm{MaxCut}(M_{2k})$ ($3k$ if $k$ odd; $3k-2$ if $k$ even, including the Wagner graph $M_8$ with $\Gamma_{\mathbb{F}}(M_8) = 10$), and $\Gamma_{\mathbb{F}}(M_{2k} \mathbin{\square} H) = \mathrm{MaxCut}(M_{2k} \mathbin{\square} H)$ for every bipartite $H$.
5. **Antiprisms & the Icosahedron (Theorem 6.1)**: $\Gamma_{\mathbb{F}}(A_4) = 12 = \mathrm{MaxCut}(A_4)$ (exact); every odd antiprism $A_m$ ($m \ge 3$ odd) satisfies $\Gamma_{\mathbb{F}}(A_m) \ge 3m - 1 + \frac{4}{3m-5} > \mathrm{MaxCut}(A_m)$ (sharpened to $289/20 = 14.45 > 14$ at $A_5$); and the icosahedron $I_{12}$ satisfies $\frac{81}{4} = 20.25 \le \Gamma_{\mathbb{F}}(I_{12}) \le \frac{45}{2} = 22.5$ (strictly exceeding $\mathrm{MaxCut}(I_{12}) = 20$).

## Explicit 5-Step Reduction Chain

1. **Strassen Duality**: Express $\Gamma_{\mathbb{F}}(G) = \sup_{\phi \in \Delta(\mathcal{T}_N)} \sum_{\{u,v\} \in E(G)} d_\phi(u,v)$.
2. **Metric & Global Copositive Constraints**: Every $d_\phi$ is a pseudometric bounded by $1$ satisfying Zhou's complete-graph copositive bound $\sum_{\{u,v\} \in \binom{S}{2}} d_\phi(u,v) \le |S|^2 / 4$.
3. **Explicit Metric-Flow Dual Certificates**: Nonnegative rational multipliers on triangle inequalities, edge caps, and subset copositive inequalities yielding exact edge weight $1$ and non-edge weight $0$.
4. **Matching-Lifted Decomposition**: Lift the odd-prism certificate ($C_m \mathbin{\square} K_2$) across a perfect (or maximum) matching of any bipartite factor $H$.
5. **Lower Bounds & Independent Verification**: Match upper bounds via explicit bipartitions or beat $\mathrm{MaxCut}$ strictly via 3-party $\omega_{\mathbb{F}}(a,b,c)$ contractions; all certificates and combinatorics are verified in exact rational arithmetic by `verify_round21.py`.

## Files

- `paper.tex` — Complete LaTeX manuscript (verified with `pdflatex`: 10 pages, 0 errors).
- `verify_round21.py` — Independent exact rational verification script (4/4 test suites PASS).
- `CITATION.cff` — Citation metadata.
- `README.md` — Project overview and reproducibility guide.

## Reproducibility

```bash
python3 verify_round21.py
pdflatex paper.tex && pdflatex paper.tex
```
