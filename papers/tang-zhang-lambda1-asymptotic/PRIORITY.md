# Priority and Prior Work Assessment

> **Priority correction (2026-12-12):** An earlier, broader public proof claim has been identified: https://hexagonmath.org/2612.00883v1. The first-resolution claim below is historical and superseded; independent analytic-method novelty is unresolved. The original assessment is preserved for traceability. See [independent reassessment](RATING.md). No independent validity determination is made here.


- **Project**: `papers/tang-zhang-lambda1-asymptotic`
- **Mathematical priority**: 🟡 **Provisional first** purely analytic asymptotic proof ($n \ge N_0$) of the Tang–Zhang Conjecture at the strongest endpoint $\lambda = 1$ (and hence all $\lambda \ge 1$, closing $\lambda \in [1, 2)$ asymptotically, and establishing Tao's weak-majorization conjecture for $n \ge N_0$).
- **Lean formalization priority**: None (**未形式化** — not formalized in Lean 4; no Lean priority claim).
- **Last checked**: 2026-12-11.

> **Disclaimer**: *Provisional* means no earlier equivalent result was identified in the documented multi-channel searches below; it does not certify exhaustive worldwide priority or peer review.

## Closest Prior Work Credited

1. **Q. Tang & T. Zhang (Dec. 5, 2025)**, *Sharp Schoenberg type inequalities and the de Bruin–Sharma problem*, `arXiv:2508.10341v3`: Formulated Conjecture 1.10 ($\frac{1}{n-1}\sum_{j=1}^{n-1} |a-\zeta_j|^{-\lambda} \ge 1$ for all $\lambda \ge 1$).
2. **T. Tao (2022)**, *Sendov's conjecture for sufficiently-high-degree polynomials*, Acta Math. 229(2), 347–392 (`arXiv:2012.04125v2`): Asymptotic resolution of Sendov's Conjecture ($\lambda = \infty$) with ineffective $N_0$.
3. **T. Tao (Aug. 12, 2026)**, *A digestion of the proof of Sendov's conjecture* ([blog post](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/)): Highlighted the $\lambda = 1$ case as Conjecture 19 and noted its equivalence to weak majorization $(1,\dots,1) \prec_w (|a-\zeta_1|^{-1},\dots,|a-\zeta_{n-1}|^{-1})$.
4. **T. Zhang (Sep. 16, 2026)**, *Beyond Sendov's conjecture: the quadratic Tang–Zhang inequality*, `arXiv:2609.19126v1` (with Lean 4 formalization at `zhangteng2000/quadratic-tang-zhang-lean4`): Proved $\lambda = 2$ (and hence all $\lambda \ge 2$, including Sendov's Conjecture) for all $n \ge 2$, explicitly leaving $\lambda \in [1, 2)$ and $\lambda = 1$ (Conjecture 1.2) open.
5. **T. Zhang (Dec. 4, 2026)**, *A proof of Schmeisser's conjecture and its refinements*, `arXiv:2611.19084`: Still cites only the quadratic $\lambda = 2$ case; no proof of $\lambda = 1$ is reported.

## Multi-Channel Novelty Search Log (2026-12-11)

Searched across:
- **arXiv** (`"Tang-Zhang" "lambda = 1"`, `"1/|a - zeta_j|"`, `"Conjecture 1.10" "2508.10341"`, `"Conjecture 1.2" "2609.19126"`, `"weak majorization" "Sendov"`): No proof of $\lambda = 1$ (finite or asymptotic) found.
- **Zenodo, viXra, Cambridge Open Engage**: No matching preprint found.
- **MathOverflow, mathdb.com, trureturing.org**: No resolution of Tang–Zhang at $\lambda = 1$ found.
- **GitHub** (`teorth/sendov`, `formal-conjectures`, `atlas-lean`, `open-math-results`, `agentic-conjectures`, general GitHub search): No proof or formalization of $\lambda = 1$ found.

## Scope Limitations

- Resolves $\lambda = 1$ (and hence all $\lambda \ge 1$) for all $n \ge N_0$; the finite range $6 \le n < N_0$ remains open for $\lambda \in [1, 2)$.
- Not formalized in Lean 4 (`未形式化`).
