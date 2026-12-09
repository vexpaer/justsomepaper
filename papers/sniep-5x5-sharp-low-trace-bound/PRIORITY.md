# Priority and Prior-Art Audit

- **Project**: `papers/sniep-5x5-sharp-low-trace-bound/`
- **Audit date**: 2026-12-08
- **Mathematical priority**: 🟡 **Provisional first**
- **Lean formalization priority**: **None (Not Lean-formalized / 未形式化)**

## Summary of Claimed Original Contribution

We prove the exact, globally sharp upper bound
$$4(\lambda_1 - S)\lambda_3^2 + 2\lambda_1(\lambda_1 - 2S)\lambda_3 - \lambda_1^2(\lambda_1 - S) \le 0$$
(equivalently $\lambda_3 \le t^*(S/\lambda_1)\,\lambda_1$) on the third largest eigenvalue $\lambda_3$ of any $5 \times 5$ real symmetric entrywise nonnegative matrix in the entire low-trace regime $S = \operatorname{tr}(A) \in [0, \frac{1}{2}\lambda_1)$, together with the explicit mirror-symmetric 1-loop weighted $C_5$ extremal family $A^*(S)$ and the self-polar pentagram strict-convexity proof.

## Prior-Art Search Channels (2026-12-08)

Targeted searches were conducted across arXiv, Hexagon, Zenodo, MathOverflow, GitHub, and standard linear-algebra journals (*Linear Algebra and its Applications*, *Electronic Journal of Linear Algebra*, *Linear and Multilinear Algebra*) using exact algebraic signatures (`4(1-S)t^2`, `8S^2 - 12S + 5`, `"5x5" "symmetric nonnegative inverse eigenvalue" "trace" "lambda_3"`, `"self-polar pentagram"`, `"Jin" "Ke" "Sui" 2608.19435`).

## Nearest Prior Results Credited

1. **Spector (2011)**, *A characterization of trace zero symmetric nonnegative $5 \times 5$ matrices*, Linear Algebra Appl. 434(4), 1000–1017: completely solved $S = 0$, giving $\lambda_3 \le \frac{\sqrt{5}-1}{4}\lambda_1$. Our theorem recovers this exactly at $S = 0$.
2. **Loewy & Spector (2017)**, *A necessary condition for the spectrum of nonnegative symmetric $5 \times 5$ matrices*, Linear Algebra Appl. 528, 206–272 ([arXiv:1602.05051](https://arxiv.org/abs/1602.05051)): proved $\lambda_3 \le S$ for $S \ge \frac{1}{2}\lambda_1$. Our theorem meets this boundary continuously at $S = \frac{1}{2}\lambda_1$ ($t^*(1/2) = 1/2$).
3. **Loewy & McDonald (2004)**, **Johnson, Marijuán, & Pisonero (2017)**, **Loewy (2021)**, **Marijuán & Pisonero (2023)**: foundational $5 \times 5$ SNIEP necessary/sufficient conditions and partial boundary descriptions; none establishes the sharp low-trace curve $t^*(S)$ on $(0, \frac{1}{2}\lambda_1)$.
4. **Jin, Ke, & Sui (Aug 19, 2026)**, *A New Impossibility Region for the $5 \times 5$ Symmetric Nonnegative Inverse Eigenvalue Problem* ([arXiv:2608.19435](https://arxiv.org/abs/2608.19435)): established the linear impossibility region $4\lambda_1 > 9\lambda_3 - S$, i.e., $\lambda_3 < \frac{4\lambda_1 + S}{9}$, in 45 pages. Our bound strictly improves this linear region to 100% sharpness across all $S \in [0, \frac{1}{2}\lambda_1)$.
5. **Samuil Petkov (Nov 17, 2026)**, *The repeated-pair symmetric nonnegative inverse eigenvalue problem in dimension five* ([hexagonmath.org/2611.00565v1](https://hexagonmath.org/2611.00565v1)): resolved only the 2-parameter repeated-pair slice $(1, a, a, b, b)$.

No prior publication, preprint, or public repository was found containing the sharp quadratic curve $4(\lambda_1 - S)\lambda_3^2 + 2\lambda_1(\lambda_1 - 2S)\lambda_3 - \lambda_1^2(\lambda_1 - S) \le 0$, the 1-loop $C_5$ extremal family $A^*(S)$, or the KKT + self-polar pentagram strict-convexity proof.
