# O.W.L. Research Rating (v1.3)

- **Project**: `papers/borcea-p1-asymptotic-mean-deviation`
- **Grade**: **O** (Outstanding)
- **Provisional Total**: **95** (open-ended scale under `RATING_POLICY.md` v1.3)
- **Assessment Date**: 2026-12-27
- **Formalization**: Full end-to-end unconditional Lean 4.36.0 verified (`lean/BorceaP1.lean`, [CI run 52056968760](https://github.com/vexpaer/justsomepaper/actions/runs/52056968760), commit `765ee77bebb83de44c3f565f4fd90b3bfb118973`, 0 errors, 0 `sorry`/`admit`/custom `axiom`, axioms strictly `[propext, Classical.choice, Quot.sound]`).

## Component Breakdown (Legacy Reference Anchors)

| Dimension | Legacy Anchor | Score | Justification |
| --- | ---: | ---: | --- |
| Difficulty | 25 | 24 | Overcomes complete failure of Hilbert-space centroid / Schoenberg $L^2$ bounds in $L^1$; handles dual extremal families ($z^n-1$ and $z(z-1)^{n-1}$) and four distinct boundary singularities ($r_1 \to 0^+$, $r_1=1$, $r_1=2^+$, $\varepsilon_b \to 0^+$). |
| Originality | 25 | 24 | Introduces Malamud--Pereira $L^1$ convex majorization around the geometric median combined with Theorem 52 ($L^1$ second-moment bound), Theorem 53 (quadratic AM--GM), two-sided IBP near $r_1 \to 0^+$, Theorem 49 local stability, and zero-grid hardware-rounded C99 interval certification. |
| Importance | 20 | 19 | First asymptotic resolution of Borcea's $p=1$ mean deviation conjecture (the strongest member of Borcea's $p$-variance family); simultaneously proves asymptotic Borcea for all $1 \le p \le \infty$ (closing all $p \in [1, 2)$ asymptotically) and tightens explicit asymptotic Sendov from $10^{200000}$ to $10^{3500}$. |
| Reach | 15 | 14 | Connects complex polynomial geometry, Fermat--Weber / geometric median stability, majorization theory, and verified interval-arithmetic methods. |
| History & attention | 10 | 9 | Borcea's variance conjectures (1996/2008; KPPSS 2011) are a flagship open family directly generalizing Sendov's conjecture (1958), with intense 2022–2026 activity (Tao, Mazur, Zhang, Bouthat--Fallat). |
| Methodological innovation | 5 | 5 | Zero-grid, zero-LP axis-aligned 3D/4D IEEE-754 `FE_UPWARD` hardware-rounded interval certifiers paired with exact scale-invariant Path 1 / Path 2 dichotomy and two-sided IBP. |
| **Total** | — | **95** | **Grade O (90+)** |

## Gate Checks

- **E gate**: Passed.
- **A gate**: Passed.
- **O gate**: Passes internally — complete explicit asymptotic resolution ($n \ge 10^{3500}$) of Borcea's $p=1$ mean deviation conjecture (and simultaneously all $1 \le p \le \infty$), a flagship open subproblem whose finite range $4 \le n < 10^{3500}$ remains open.
