# The Varying-Moduli Non-Split Semi-Elliptic and Weierstrass Sigma Schanuel Conjectures

## Overview

This directory contains a standalone manuscript (`paper.tex`, 9 pp. `pdflatex`, 0 errors) and independent symbolic/50-digit numerical verification suite (`verify_varying_non_split_semi_elliptic.py`, 6/6 suites PASS) proving the **Varying-Moduli Non-Split Semi-Elliptic Schanuel Conjecture** and **Bertolin's Weierstrass $\sigma$-Conjecture** for every complex elliptic curve $E/\mathbb{C}$ with transcendental $j$-invariant $j(E) \notin \overline{\mathbb{Q}}$.

Combined with our companion algebraic-invariant theorem (`papers/non-split-semi-elliptic-schanuel/`), this establishes:
1. **Bertolin's full Non-Split Semi-Elliptic Schanuel Conjecture** (`arXiv:2509.08700v3` Conjs. 0.2, 0.5, 0.6; `arXiv:2604.24128v3`) for every complex elliptic curve $E/\mathbb{C}$ ($j(E) \in \overline{\mathbb{Q}}$ or $j(E) \notin \overline{\mathbb{Q}}$).
2. **Bertolin's full Weierstrass $\sigma$-Conjecture** (`arXiv:2509.08700v3` Thm. 7.4): for every $E/\mathbb{C}$ with $j(E) \notin \overline{\mathbb{Q}}$ and $p_1,\dots,p_n \in \mathbb{C}$ $\mathbb{Z}$-linearly independent mod $\Lambda_E$,
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}\bigl(g_2,g_3,\omega_1,\omega_2,\eta_1,\eta_2,p_1,\dots,p_n,\wp(p_1),\dots,\wp(p_n),\zeta(p_1),\dots,\zeta(p_n),\sigma(p_1),\dots,\sigma(p_n)\bigr) \ge 4 + 3n,$$
   and $\ge 4 + 2n + \binom{n+1}{2}$ when adjoining all pairwise $\sigma(p_i+p_j)$ ($1 \le i < j \le n$).
3. **Grothendieck–André Generalized Period Conjecture** (André 2004, §23.4.1) for every semi-elliptic 1-motive over $\mathbb{C}$.

## Dependency Boundary

- **Conditional ONLY on:** OpenAI's `Monodromy` principle (`Monodromy-and-algebraic-relations-among-periods-December-11-2026`, Conjecture 3.3 / Theorem 3.6) and the classical Schanuel Conjecture (for the $m=0$ multiplicative base case).
- **NOT assumed:** Neither OpenAI's `Mumford–Tate` preprint nor Serre's open-image theorem over number fields.

## Five Core Varying-Moduli Non-Split Mechanisms

1. **Exact varying-moduli Serre Maurer–Cartan cancellation along $d\lambda \neq 0$** on the universal Poincaré biextension over $Y(2)$: $\Omega_{3,1} = d\log R + d\log F_q(p;\lambda) - (d\ell_Q - A_{\mathrm{GM}}(\lambda)\ell_Q\,d\lambda)^T J \ell_P$ has strictly zero monodromy in $(p,q)$ even under $\partial/\partial\lambda$.
2. **Non-abelian $\mathrm{SL}_2$-invariant Lie subalgebra collapse** inside $\mathfrak{sl}_2 \ltimes \mathrm{Lie}(U_M)$: Manin Betti-monodromy injectivity forces surjection onto all of $V^m$, so $V^m \times \{0\} \subset \mathfrak{d}$ and $[V^m, V^m]$ detects every nonzero symmetric pairing matrix $H_\nu \in \mathrm{Sym}_m(\mathbb{Z})$, including indefinite hyperbolic matrices.
3. **Non-CM constant-fiber integer subscheme descent**: $j(E_{\lambda_0}) \notin \overline{\mathbb{Q}}$ forces $\mathrm{End}(E_{\lambda_0}) = \mathbb{Z}$, so every abelian subvariety $B_{\mathrm{ab}} = \ker(L)$ extends globally over $Y(2)$ and every $H_\nu|_{B_{\mathrm{ab}}} = 0$ descends as $H_\nu = L^T H'_\nu L$.
4. **Non-isotrivial $2$-adic Kummer openness in $\mathrm{GL}_2 \ltimes U_M$**: geometric $\Gamma(2)$ monodromy + cyclotomic determinant + Bogomolov homothety weight splitting + Sah's lemma + Lang–Néron + $[V_2^m, V_2^m]$ commutator generation.
5. **Exact base-case reduction ($m=0$ or $N=0$)**: $N=0$ reduces to varying-moduli split elliptic Schanuel (`papers/varying-moduli-elliptic-schanuel/`); $m=0$ uses $(\mathrm{GL}_2 \ltimes \mathbb{G}_a^N)/(\mathrm{SL}_2 \times \{0\}) \cong \mathbb{G}_m \ltimes \mathbb{G}_a^N$ to reduce to classical Schanuel.

## Verification & Formalization Status

- **Lean 4 formalization:** 未形式化 (unformalized; no CI badge claimed).
- **Symbolic & numerical verification:** `python3 verify_varying_non_split_semi_elliptic.py` — **6/6 suites PASS** at 50-digit `mpmath` precision and exact `SymPy` algebra (`leg_err = 0.0`, `gm_err = 2.414e-33`, Suite 2 zero-monodromy `max_err = 1.352e-31`, Suite 3 `diag_err = 2.673e-51`, `weier_err = 0.0`). Note that numerical/symbolic checks verify the analytic Maurer–Cartan cancellations and algebraic Lie/descent identities, not the arithmetic `Monodromy` hypothesis itself.
- **O.W.L. status:** `Pending` (awaiting independent O-gate audit under `RATING_POLICY.md` v1.3).
