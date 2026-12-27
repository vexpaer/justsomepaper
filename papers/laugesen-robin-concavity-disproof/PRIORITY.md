# Priority and Prior-Art Verification — Laugesen's Conjecture C

**Audit date:** 2026-12-11  
**Provisional priority status:** Provisional first complete disproof (no prior disproof or proof located across checked public venues; no claim of global exhaustiveness).  
**Lean 4 formalization status:** 未形式化 (Not formalized in Lean 4).

## Original Problem Source
- Richard S. Laugesen, *The Robin Laplacian—Spectral conjectures, rectangular theorems*, *Journal of Mathematical Physics* **60** (2019), no. 12, 121507, 31 pp. ([arXiv:1905.07658](https://arxiv.org/abs/1905.07658); DOI: [10.1063/1.5116253](https://doi.org/10.1063/1.5116253)), **Conjecture C** (Section II.B, p. 7 of preprint):
  > *For convex bounded domains $\Omega$, the second eigenvalue $\lambda_2(\Omega; \alpha)$ is a concave function of $\alpha > 0$.*

## Multi-Channel Novelty Search Log (2026-12-11)
Searched across arXiv, AIP / Journal of Mathematical Physics, Google Scholar, ResearchGate, Semantic Scholar, MathOverflow, Zenodo, viXra, Cambridge Open Engage, TruReturing, MathDB, and GitHub (including `formal-conjectures`, `trureturing`, `atlas-lean`, `s66lem/conjectures`, `umaia1234/agentic-conjectures`, `kolinhuang0427/open-math-results`, and general GitHub search) using queries combining `"Laugesen"`, `"Conjecture C"`, `"1905.07658"`, `"10.1063/1.5116253"`, `"Concavity of the second eigenvalue with respect to the Robin parameter"`, `"second Robin eigenvalue"`, `"concave"`, `"not concave"`, `"counterexample"`, and `"Kielty"`.

## Closest Precedents and Exact Distinctions
1. **R. S. Laugesen (2019), *J. Math. Phys.* 60, 121507 (`arXiv:1905.07658`):** Proves strict concavity of $\lambda_2(B; \alpha)$ for all $\alpha \in \mathbb{R}$ on rectangular boxes (Theorem II.3), remarks that concavity holds whenever a symmetry hyperplane forces $u_2$ to be odd, cites private numerical communication of D. Kielty showing non-concavity can occur on convex domains for **negative** $\alpha < 0$, and leaves the positive regime $\alpha > 0$ open as **Conjecture C**.
2. **D. Kielty (private communication cited in Laugesen 2019; *J. Math. Phys.* 61 (2020), 091507; UIUC PhD thesis):** Observed numerically that $\lambda_2(\Omega; \alpha)$ can fail to be concave on convex domains for some **negative** $\alpha < 0$, which motivated restricting Conjecture C to $\alpha > 0$. Did not address or refute $\alpha > 0$.
3. **G. Dai and Y. Sun (Sep. 20, 2026), *Robin eigenvalue ratios: monotonicity on boxes and counterexamples* ([arXiv:2609.23544](https://arxiv.org/abs/2609.23544)):** Disproves **Conjecture B** from the same Laugesen (2019) paper (monotonicity of the eigenvalue ratio $\lambda_2(\Omega; \alpha)/\lambda_1(\Omega; \alpha)$ on connected polyhedral / simply connected planar domains). Does **not** address Conjecture C (concavity of $\lambda_2(\Omega; \alpha)$ on convex domains), and its counterexamples are non-convex connected polyhedral / simply connected polygons.

## Conclusion
Based on all checked sources as of 2026-12-11, no prior proof or disproof of Laugesen's Conjecture C ($\alpha > 0$, convex bounded domains) was found. Our purely analytic disproof via thin convex tapered frustums and smooth strictly convex approximations in all dimensions $n \ge 2$ is recorded as a provisional first resolution.
