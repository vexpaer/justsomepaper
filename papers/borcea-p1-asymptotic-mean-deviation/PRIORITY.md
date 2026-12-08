# Priority and Prior Work: Asymptotic Borcea $p=1$ Mean Deviation Conjecture

**Assessment date**: 2026-12-08  
**Mathematical priority**: 🟡 **provisional first** asymptotic resolution of Borcea's $p=1$ mean deviation conjecture (and of Borcea's $p$-variance conjecture for all $p \in [1, 2)$) found as of 2026-12-08, pending independent peer review.  
**Lean priority**: Not applicable — **not Lean-formalized (未形式化)**.

## Prior Work & Boundary of Known Results

- **Original problem**: D. Khavinson, R. Pereira, M. Putinar, E. B. Saff, and S. Shimorin, *Borcea's variance conjectures on the critical points of polynomials*, Trends in Mathematics, Springer (2011), 283–309 ([arXiv:1010.5167](https://arxiv.org/abs/1010.5167)), Conjecture 1. They proved $p=1$ only for $n \le 3$ and explicitly left $p=1, n \ge 4$ open.
- **Majorization foundation**: R. Pereira (2003), *Differentiators and the geometry of polynomials*, J. Math. Anal. Appl. 285, 336–348; S. M. Malamud (2005), *Inverse spectral problem for normal matrices and the Gauss–Lucas theorem*, Trans. Amer. Math. Soc. 357, 4043–4064.
- **Sendov's conjecture ($p = \infty$)**: T. Tao (2022), *Acta Math.* 229, 347–392 (asymptotic); L. Mazur (2026) and T. Tao (2026) (all $n \ge 2$, cited in [arXiv:2610.02035](https://arxiv.org/abs/2610.02035) and [arXiv:2610.12499](https://arxiv.org/abs/2610.12499)); T. Zhang (Sep 2026), [arXiv:2609.19126](https://arxiv.org/html/2609.19126v1) (explicit Sendov threshold $n \ge 10^{200000}$); Hexagon computer-free Sendov proof (Nov 2026), [2611.01092v1](https://hexagonmath.org/pdf/2611.01092v1).
- **Borcea's quadratic variance conjecture ($p = 2$)**: Independently proved for all $n \ge 2$ by T. Zhang (Oct 2026), [arXiv:2610.02035](https://arxiv.org/abs/2610.02035), and L. Bouthat & S. Fallat (Oct 2026), [arXiv:2610.12499](https://arxiv.org/abs/2610.12499). Both explicitly note that Borcea's $p=1$ (and general $1 \le p < 2$) conjectures remain open.

## Multi-Channel Priority Search Log (2026-12-08)

Targeted queries for `"Borcea" "mean deviation" OR "p=1" OR "1-variance" OR "L^1" "critical point"` and related terms were executed across:
1. **arXiv** (`math.CV`, `math.CA`, `math.GM`) — no preprint proving $p=1$ for $n \ge 4$ or for large $n$.
2. **Wolfram MathWorld** ([BorceaVarianceConjecture](https://mathworld.wolfram.com/BorceaVarianceConjecture.html)) — lists the $p=1$ case as open.
3. **Preprint & open platforms** — Zenodo, viXra, Cambridge Open Engage, Hexagon Math, MathOverflow, `mathdb.com`, `trureturing.org`, and GitHub (`formal-conjectures`, `trureturing`, `atlas-lean`, `vexpaer/justsomepaper`). No prior proof (asymptotic or finite-$n$) of Borcea's $p=1$ mean deviation conjecture was found.

## Scope Limitation

This work resolves Borcea's $p=1$ conjecture (and hence all $1 \le p \le \infty$) for all degrees $n \ge 10^{3500}$. The finite degree range $4 \le n < 10^{3500}$ remains open for $p \in [1, 2)$.
