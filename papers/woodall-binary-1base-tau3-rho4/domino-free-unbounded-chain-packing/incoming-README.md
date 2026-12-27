# R415: Universal Linear-Threshold Weighted Dijoin Packing for All Induced-$H_7$-Free Bipartite Cluster Blocks in Woodall's Conjecture

- **Author**: Ximing Wang (South China University of Technology)
- **Date**: December 26, 2026
- **Track / Target**: Track 2 / G1-02 (`o2`) — Target #47 (Woodall's Conjecture 1976 & Weighted Edmonds–Giles 1977)
- **Lean 4 Formalization Status**: **Unformalized** (未形式化; no Lean CI badge claimed)
- **Handoff Status**: Private Google Drive archive awaiting `dot` review (not pushed/merged to `vexpaer/justsomepaper` `main`)

## Main Result

Deterministic weighted dijoin packing ($\nu(D, w) = \tau(D, w)$) at the **universal linear cluster threshold $p, q \ge 3d + 3$** for **every maximum degree $d \ge 1$**, every induced-$H_7$-free bipartite forbidden graph $H \subseteq [p] \times [q]$ with $\Delta(H) \le d$, every family of nonempty vertex clusters $|S_i|, |T_j| \ge 1$, and every nonnegative integer arc weighting $w : A(D) \to \mathbb{Z}_{\ge 0}$ on $D = \vec{K}_{p,q} - H$, terminating in at most $\tau p 2^{2d-1}$ canonical Kempe swaps.

- **$d = 3$**: $p, q \ge \mathbf{12}$ (vs merged `a2500d42`'s $17$, R414's $13$, R398's $23$)
- **$d = 4$**: $p, q \ge \mathbf{15}$ (vs R414's $20$, R398's $31$)
- **$d = 5$**: $p, q \ge \mathbf{18}$ (vs R414's $29$ with $5$-chain-free, R398's $38$ — removes $5$-chain-free completely)
- **$d = 6$**: $p, q \ge \mathbf{21}$ (vs R398's $46$ — completely eliminates R414's $\phi_6(3)=\phi_6(4)$ plateau)
- **$d = 7$**: $p, q \ge \mathbf{24}$ (vs R398's $53$)
- **All $d \ge 3$**: $p, q \ge \mathbf{3d + 3}$ vs R398's $4d + \lceil 2\sqrt{d(3d+1)} \rceil \approx 7.464d$ ($> 2.48\times$ asymptotic constant reduction), permitting $C_4$, $K_{a,b}$ ($1 \le a,b \le d$), and full $d$-member maximal-biclique chains for all $d \ge 1$.

## Core Breakthroughs

1. **Linear-Threshold Triple Intersection at $p, q \ge 3d + 3$ (Theorem 4.1)**: Replaces R414's quadratic $d^2 + 4$ pigeonhole bound with a direct $d + 1$ comparability chain contradiction requiring only $p, q \ge 3d + 3$ for all $d \ge 1$.
2. **Binary-Exponential Scalar Potential $\Phi_{\exp}(c) = \sum_{(C,\gamma)\in\mathrm{bad}(c)} 2^{|A_C|-1}$ (Section 5)**: Because same-swap co-blockers below $C_0$ form a chain of pairwise distinct sizes in $\{1, \dots, |A_0|-1\}$, their total weight is $\le 2^{|A_0|-1} - 1 < 2^{|A_0|-1}$, guaranteeing $\Phi_{\exp}(c') \le \Phi_{\exp}(c) - 1$ on every swap (even when $|\mathrm{bad}(c)|$ temporarily increases) and termination in $\le \tau p 2^{2d-1}$ swaps.

## Files Included

- `paper_r415_universal_linear_h7free.pdf` — Compiled 8-page manuscript (0 errors, 0 warnings, 0 hbox issues).
- `paper_r415_universal_linear_h7free.tex` — Complete LaTeX source.
- `verify_r415_universal_linear_h7free.py` — Standalone zero-dependency Python 3 verification script (seed `20261226`).
- `verify.log` — Verification output (5/5 suites passed in `0.34s`, 0 errors, 0 stalls).
- `PRIORITY.md` — Priority, novelty, baseline comparison, and open boundaries.
- `SHA256SUMS.txt` — SHA-256 checksums of all package files.

## Reproducing Verification

```bash
python3 verify_r415_universal_linear_h7free.py
```
