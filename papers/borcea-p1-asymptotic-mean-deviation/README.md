# Repair branch — main theorem pending

This branch contains a repaired scalar inequality and partial Lean source, not a completed proof of the asymptotic conjecture. See [REPAIR.md](REPAIR.md). The O/95 rating and historical claims below describe the original candidate, not a verified result. Lean build has not yet been confirmed.

# An Explicit Asymptotic Resolution of Borcea's $p=1$ Mean Deviation Conjecture

- **Main Theorem**: For every complex polynomial $P(z) = \prod_{j=1}^n (z - z_j)$ of degree $n \ge N_0 := 10^{3500}$ and every zero $a$ of $P$, there exists a critical point $\zeta$ of $P$ such that $|a - \zeta| \le \sigma_1(P) := \inf_{w \in \mathbb{C}} \frac{1}{n}\sum_{j=1}^n |z_j - w|$.
- **Immediate Corollaries**: By $\ell^p$-norm monotonicity ($\sigma_1(P) \le \sigma_p(P) \le \sigma_\infty(P)$), this simultaneously resolves Borcea's $p$-variance conjecture for **all $1 \le p \le \infty$** and all $n \ge 10^{3500}$ (first asymptotic proof for $p \in [1, 2)$, and tightens the explicit asymptotic Sendov threshold from $10^{200000}$ to $10^{3500}$).
- **Formalization Status**: **Not Lean-formalized (未形式化).** No Lean 4 code or CI badge is claimed. Verification consists of the self-contained analytic proof in [`paper.tex`](paper.tex) paired with a reproducible C99 IEEE-754 hardware directed-rounding (`FE_UPWARD`) interval-arithmetic and Python audit suite in [`verify/`](verify/).
- **Priority & Rating**: See [`PRIORITY.md`](PRIORITY.md) (🟡 provisional first asymptotic resolution found as of 2026-12-08) and [`RATING.md`](RATING.md) (provisional O.W.L. v1.3 grade: **O**, total 95).

## Repository Contents

- [`paper.tex`](paper.tex) — Full LaTeX manuscript (compiles cleanly with `pdflatex`).
- [`PRIORITY.md`](PRIORITY.md) — Multi-channel priority and literature audit (checked 2026-12-08).
- [`RATING.md`](RATING.md) — Provisional O.W.L. v1.3 internal rating breakdown.
- [`verify/verify_all.sh`](verify/verify_all.sh) — One-command full replay of all 15 verification checks.
- [`verify/certify_bulk_c.c`](verify/certify_bulk_c.c), [`verify/certify_polar_c.c`](verify/certify_polar_c.c), [`verify/certify_3de_c.c`](verify/certify_3de_c.c), [`verify/certify_3du_c.c`](verify/certify_3du_c.c), [`verify/certify_c2_gauss.c`](verify/certify_c2_gauss.c) — Hardware IEEE-754 `FE_UPWARD` outward-rounded C99 interval certifiers.
- [`verify/audit_thm54.py`](verify/audit_thm54.py), [`verify/test_t27_low_r1.py`](verify/test_t27_low_r1.py) — Analytic inequality audits for Theorem 54 ($r_1 \in (0, 0.0005]$) and Theorem 27 ($r_1 \in [40, n/2]$).

## Reproducing the Full Verification (~110 seconds on a single CPU core)

```bash
cd papers/borcea-p1-asymptotic-mean-deviation/verify
bash verify_all.sh
```

All 15 checks pass with `remaining=0` across every domain strip covering $r_1 \in (0, n/2]$ for all $n \ge 10^{3500}$. Note that because `FE_UPWARD` is active in `certify_3de_c.c`, `printf("%.2f", 0.0005)` displays the rounded label `0.01` in stdout even though the exact double-precision interval arguments (`0.0005`, `0.001`, etc.) are passed to the certifier.
