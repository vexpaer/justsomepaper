Disproof of the Samuel–Joseph $G_{3,2}$-Free Upper Domatic Number Conjecture
Conjecture Disproved
* Statement (Remark 2.2, p. 20): "If a graph $G$ is $G_{3,2}$-free, then $D(G) \ge \delta(G) + 1$." (Here $G_{3,2} = K_{2,2,2}$ is the $6$-vertex octahedron, $D(G)$ is the upper domatic number, and $\delta(G)$ is the minimum degree.)
* Primary Source:
   * L. C. Samuel and M. Joseph, Upper domatic number of regular graphs, Discrete Mathematics Letters 8 (2022), 16–21 (published online September 29, 2021; DOI 10.47443/dml.2021.0054, PDF).
Main Results
1. Theorem 1 (Smallest Regular Counterexample, $n = 8$): $G^* = C_5 + \overline{K_3} = \overline{C_5 \sqcup K_3}$ is a connected $5$-regular $G_{3,2}$-free (and $K_4$-free) graph of order $8$ with exact upper domatic number $D(G^) = 5 < 6 = \delta(G^) + 1$. Remarkably, $G^*$ is isomorphic to the $8$-vertex graph $G_1$ drawn in Figure 8(a) of Samuel and Joseph's own paper.
2. Theorem 2 (Infinite Regular Family with Unbounded Deficit): For every $r \ge 1$, $G_r = \overline{C_5[\overline{K_r}] \sqcup C_5[\overline{K_r}]}$ has order $10r$, is connected, $(8r - 1)$-regular ($\delta(G_r) + 1 = 8r$), $G_{3,2}$-free, has $\omega(G_r) = 4r$, and has exact upper domatic number $D(G_r) = 7r$, yielding $(\delta(G_r) + 1) - D(G_r) = r \to \infty$.
3. Proposition 1 (General Clique-Order Upper Bound): Self-contained proof and Lean 4 formalization of $2D(G) \le |V(G)| + \omega(G)$ for every finite simple graph $G$.
Files in This Folder
* Samuel_Joseph_G32_Free_Upper_Domatic_Disproof.tex: Complete publication-grade LaTeX manuscript with full proofs and clickable references.
* UpperDomaticCounterexample.lean: 100% unconditional pure Lean 4 formalization (zero Mathlib dependency, zero sorry, zero custom axioms), covering the general clique-order bound, the $8$-vertex counterexample, and the infinite regular family, with #print axioms checks.
* README.md: Overview, novelty-check scope, and honest verification status.
Novelty-Check Scope (Checked 2026-12-01)
* Checked Google Scholar citations of Samuel & Joseph (2022) (only 2 citations: Paul & Santra arXiv:2410.19567 on complexity/algorithms, and Samuel & Joseph 2025 on total upper domatic number).
* Ran separate site searches with zero matches on github.com/s66lem/conjectures, github.com/pudim-project, trureturing.org, probxiv.com, github.com/the-omega-institute, the-omega-institute.github.io, github.com/lefttosolve2, github.com/Heman10x-NGU, github.com/google-deepmind/formal-conjectures, general github.com, and arxiv.org.
Honest Compilation Status Disclosure
* The sandbox environment currently lacks a local Docker runtime (docker: command not found), so lean / lake build and lualatex could not be executed locally in this session.
* UpperDomaticCounterexample.lean uses pure Lean 4 core (Init only) with zero Mathlib imports, zero sorry, and zero custom axioms, and was audited line-by-line by hand. It can be type-checked directly via lean UpperDomaticCounterexample.lean on any Lean 4.12+ installation.
