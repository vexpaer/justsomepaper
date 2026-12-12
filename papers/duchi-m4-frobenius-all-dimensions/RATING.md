# O.W.L. Rating Assessment (v1.3 + 2026-12-12 Independent O-Gate Review)

**Grade:** 🐦‍🔥 **O** (Outstanding — provisional)  
**Total:** 92  
**Date:** 2026-12-12  

| Dimension | Score | Legacy Ref | Justification |
| --- | ---: | ---: | --- |
| Mathematical difficulty | 23 | 25 | Constructs exact, zero-slack, dimension-free $S_n$-equivariant degree-4 trace ncSOS with Hermitian/skew-Hermitian pairing, exact rational $n$-parametric Gram matrices certified by Sylvester/Sturm for all $n \ge 5$, plus an exact rational PSD-weighted sandwich ncSOS closing $n=4$. |
| Originality | 23 | 25 | Provisional first complete all-dimensional ($d \ge 1$), arbitrary-rank resolution of Duchi's $m=4$ conjecture under $\|\cdot\|_F^2$ for all $n \ge 4$, uncovering the unexpected all-Hermitian extension for all $n \ge 5$ and the sharp $n=4$ positivity dichotomy ($-1/9$ counterexample). |
| Problem importance | 19 | 20 | Internationally recognized 14-year-old open problem in matrix analysis and machine learning theory (COLT 2012, Israel–Krahmer–Ward LAA 2016, Georgiev–Gómez-Serrano–Tao–Wagner 2025 Sec. 28). |
| Theoretical reach | 14 | 15 | The $S_n$-isotypic Hermitian/skew-Hermitian tied trace ncSOS + scalar PSD-sandwich reduction is dimension-free and directly applicable to higher-order noncommutative matrix inequalities. |
| History & attention | 8 | 10 | 14 years of sustained independent attention across matrix analysis and optimization theory. |
| Methodological innovation | 5 | 5 | Introduces tied Hermitian/skew-Hermitian $S_n$-isotypic trace ncSOS with exact rational $n$-parametric Sturm certification and minimal 4-scalar PSD-sandwich lifting. |

## Independent O-Gate Review

1. **Problem significance:** Directly resolves the $m=4$ squared-Frobenius case of Duchi's classic 2012 noncommutative AM–GM conjecture in full generality (all $n \ge 4$, all dimensions $d \ge 1$, all ranks).
2. **Breakthrough significance vs. closest prior work:** Israel–Krahmer–Ward (2016) and Sra (2016) stopped at $m = 3$; Georgiev–Tao et al. (2025) listed $m \ge 4$ open; Patel (Oct. 2026) handled only rank-1 at $n = 4$. This work resolves all ranks, all dimensions $d \ge 1$, and all $n \ge 4$, plus proves positivity is unnecessary for all $n \ge 5$ and strictly necessary at $n = 4$.
3. **Theoretical impact & honest scope:** Exact rational certificates independently verified symbolically and numerically (`verify_all.py`, 3/3 suites PASS to $\le 1.28 \times 10^{-15}$). General Schatten $p \ne 2$, operator norm, and $m \ge 5$ remain open; not formalized in Lean 4 (`未形式化`). Provisional pending external peer review.
