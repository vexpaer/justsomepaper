# Current priority audit — 2026-12-24

The repaired asymptotic proof is now complete in the [consolidated 14-page manuscript](paper.pdf) and [final intermediate proof](medium-offset.pdf). The new endpoint argument and centered-product comparison were derived independently during the December 24 repair and the five proof pieces were rechecked. **First-proof priority remains unverified.** The December 8 public claim predates Zhang's December 18 stronger all-degree claim, but our earlier incomplete proof cannot establish priority for the completed mathematical theorem. Zhang's 89-page preprint has not been fully independently refereed here; its scope is stronger. The correct current claim is an independently completed explicit asymptotic proof for degrees ≥10^3500, not first proof, all degrees, or a new Lean verification. The previous chronological audit is retained below as a historical record.

---

# Priority and prior work — current audit (2026-12-24)

**Pending:** The December 8 public asymptotic claim predates the December 18 later full-range claim, but the correctness and priority of a complete proof remain unestablished. The new analytic repairs give explicit local results; originality of these scoped steps is not asserted against all prior literature.

- Original public snapshot: [91e824fa69072b936d1edff4b1932caebfd85c03](https://github.com/vexpaer/justsomepaper/commit/91e824fa69072b936d1edff4b1932caebfd85c03), 2026-12-08 12:05:31 UTC.
- [Lean release](https://github.com/vexpaer/justsomepaper/releases/tag/borcea-p1-asymptotic-mean-deviation-lean-v1.0.0), 2026-12-11 07:28:40 UTC.
- [Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25126306) created 2026-12-12 13:56:19 UTC, metadata publication date December 8.
- [Teng Zhang, Borcea's variance conjecture for complex polynomials](https://hexagonmath.org/2612.04066v1), author date December 15, posted December 18. Claims all degrees, including p=1; the full 89-page proof has not been independently verified here. Section 10 includes a largest-root winding argument. The new supplement supplies a separate elementary quadratic perturbation for the asymptotic outer regime.
- [Lluis Eriksson, December 10](https://airr.science/papers/ARR-2026-6G4VMGFC1Z9SVA3M/), structural cases and logarithmic bounds.
- [New supplement](analytic-repair.pdf). No priority or full theorem certificate is issued pending the remaining proof audit. Historical priority report follows for traceability.

---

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

December 24 second audit: [complete small-offset proof](small-offset.pdf) is a new local closure of the December 8 manuscript's research route, using independent corrected estimates and a two-dimensional integer interval certificate instead of the original 4D numerical test. It does not claim first priority over Zhang's later all-degree manuscript for this isolated regime; the original publication chronology is unchanged and full proof priority remains Pending.

December 24 third audit: [uniform large-offset proof](large-offset.pdf) closes 40 ≤ r ≤ (n−1)/10^8 by explicit exponential-tail and second-moment estimates. This is a new rigorously closed region of the earlier manuscript's route, not a certified global mathematical first or a claim distinct from every step in Zhang's later manuscript. The intermediate and remaining macroscopic regions must still be closed.

December 24 fourth audit: [macroscopic proof](macroscopic-offset.pdf) closes (n−1)/10^8 ≤ r ≤ n/2 via established Grace–Walsh–Szegő coincidence and a quantitative falling-factorial bound. This completes the entire large-offset range in the December 8 manuscript's route, without certifying first priority of the full theorem or claiming priority for the known coincidence theorem. Intermediate range and full proof priority remain Pending.
