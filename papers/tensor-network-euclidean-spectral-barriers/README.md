# Euclidean Spectral Barriers in the Resource Theory of Tensor Networks

**Status:** Provisional original manuscript · **Lean 4:** 未形式化 (unformalized; no Lean artifacts or CI badges) · **O.W.L.:** 🥚 Pending

## Overview

This paper applies the Euclidean tensor-network spectrahedron $\mathcal{E}_3 \subset \mathcal{P}_{3,\mathbb{F}}$ (OpenAI Preprint 379, Nov. 24, 2026) and Zhou's antisymmetric tensor bound $\widetilde{R}_{\mathbb{F}}(|A_3\rangle) \ge 3\cdot 2^{1/12}$ (`arXiv:2611.38525v3`, Dec. 2026) to resolve open asymptotic, border, and finite-copy conversion obstructions in the resource theory of tensor networks (Christandl–Lucia–Vrana–Werner, *SciPost Phys.* 9, 042, 2020; Christandl–Lysikov–Steffan–Werner–Witteveen, *Quantum* 8, 1560, 2024, `arXiv:2307.07394v3`).

### Main Results

1. **Closed-Surface Topological Blindness & Four-Color Defect Law (Theorem 3.1):** On every closed surface triangulation $T=(V,E,F)$ ($2|E|=3|F|$), every bipartition $A\sqcup B$ satisfies $e(A,B)\equiv f(A,B)$ identically, so all $2^{|V|-1}-1$ cuts and all quantum functionals $F_\theta$ yield only $r \ge D$. Crediting our companion paper [`papers/hypergraph-slocc-irreversibility-cat0/`](../hypergraph-slocc-irreversibility-cat0/) for the random-$3$-coloring $26/27$ shadow-hypergraph averaging bound (which yields $r\ge D^{27/26}$ on arbitrary-genus triangulations), we prove that every $4$-colorable closed surface triangulation—in particular every planar triangulation by the Four-Color Theorem—satisfies the exact defect law $\frac{\log_2 r}{\log_2 D} \ge \frac{9(1-\delta)}{8-6\delta} \ge \frac{15}{14}$ ($\delta \le 1/6$). On the non-foldable $4$-chromatic icosahedron $I_{12}$, exhaustive verification over all $2047$ cuts and $3^{11}$ tripartitions gives $\operatorname{MaxCut}=20$, $\operatorname{Max3Cut}=27$, $\delta=1/10$, $\log_D\widetilde{R}_{\mathbb{F}}(|\mathrm{EPR}_D\rangle_{I_{12}})\ge 81/4$, and $r \ge D^{81/74}$.
2. **Frustrated 2D Lattices, Anisotropic Phase Transition & Koszul Dominance (Theorem 4.1):** On any $3$-colorable edge-disjoint triangle hypergraph (including kagome), we determine the exact forward rate $\omega(|\mathrm{EPR}_{\mathbf{D}}\rangle_{\triangle,G}, |\mathrm{GHZ}_D(3)\rangle_G) = (b+c)^{-1}$ and the reverse spectrahedral bound $\omega(|\mathrm{GHZ}_D(3)\rangle_G, |\mathrm{EPR}_{\mathbf{D}}\rangle_{\triangle,G}) = \omega(\mathbb{F};a,b,c) \ge \Psi(a,b,c)$, revealing a sharp phase transition at $c^* = ab/(a+b)$ ($t^*=1/2$ for $(1,1,t)$) and round-trip irreversibility $\ge 9/8$ (isotropic). The isotropic bound $r \ge D^{9/4}$ (finite-copy, border, and asymptotic) strictly beats Christandl et al. (*Quantum* 2024, Theorem 11) Koszul flattenings at the integer-ceiling level for every $D \ge 5$ (kagome) and $D \ge 3$ (triangular), and for all $D \ge 2$ asymptotically.
3. **RVB Spin-Liquid Obstruction (Theorem 5.1):** The frustrated-lattice RVB tensor $|\lambda\rangle = \sum \epsilon_{ijk}|ijk\rangle + |222\rangle$ admits the exact diagonal border degeneration $|\lambda\rangle \trianglerighteq |A_3\rangle$, yielding $3 = \widetilde{Q}_{\mathbb{F}}(|\lambda\rangle) = F_\theta(|\lambda\rangle) < 3\cdot 2^{1/12} \le \widetilde{R}_{\mathbb{F}}(|\lambda\rangle) \le 5$, ruling out $|\mathrm{GHZ}_3(3)\rangle_G \gtrsim |\lambda\rangle_G$ even asymptotically (forcing $r \ge 4$) with irreversibility $\ge 1 + \frac{1}{12\log_2 3} \approx 1.052577$.
4. **General $\operatorname{Max3Cut}/\operatorname{MaxCut} > 4/3$ Phase Transition & Crofton Blindness (Theorem 6.1 & Proposition 6.2):** For any graph $G$, $\log_D\widetilde{R}_{\mathbb{F}}(|\mathrm{EPR}_D\rangle_G) \ge \frac{3}{4}\operatorname{Max3Cut}(G)$, beating all cuts and $F_\theta$ whenever $\operatorname{Max3Cut}(G)/\operatorname{MaxCut}(G) > 4/3$. Conversely, Crofton's integral-geometry formula proves that linear $k$-site mean-width functionals alone can never beat the best bipartition cut on pure $\mathrm{GHZ}/\mathrm{EPR}$ hypergraphs.

## Files

- `paper.tex` — Self-contained LaTeX manuscript (compiles cleanly with `pdflatex`, 11 pages, 0 errors).
- `verify_round14.py` — Independent SymPy + 55-digit `mpmath` + exhaustive $I_{12}$ verification script (5/5 suites PASS).
- `CITATION.cff` — Citation metadata.

## Verification

```bash
python3 verify_round14.py
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```
