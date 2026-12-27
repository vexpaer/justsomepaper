# Priority & Multi-Channel Prior-Art Audit

**Target Problem:** Varying-Moduli Elliptic and Split Semi-Elliptic Schanuel Conjectures for complex elliptic curves $E/\mathbb{C}$ with transcendental modular invariant $j(E) \notin \overline{\mathbb{Q}}$ (Andr\'e 2004; Bertolin--Waldschmidt, `arXiv:2504.14048`, Conjectures 2.1 and 2.5).  
**Audit Date:** 2026-12-13  
**Formalization Status:** 未形式化 (unformalized in Lean; no CI badge claimed).

## Channels Checked
- **arXiv (`math.NT`, `math.AG`)**: Checked `arXiv:2504.14048`, `arXiv:2509.08700v3`, `arXiv:2611.25399` (Nov. 2026, $p$-adic $B_{\mathrm{dR}}$ only), and 2025–2026 submissions on elliptic Schanuel / Grothendieck--Andr\'e for transcendental $j(E)$.
- **OpenAI Math Repository**: Checked `openai/math` preprints (`379`, `382`, `Monodromy`, `lean/docs/382.md`).
- **Zenodo, viXra, MathOverflow, GitHub**: Checked for any claimed proofs of the varying-moduli elliptic or split semi-elliptic Schanuel conjecture ($j(E) \notin \overline{\mathbb{Q}}, s \ge 1$).

## Nearest Precedents & Exact Differences
1. **Andr\'e (2004), *Une introduction aux motifs* & Bertolin--Waldschmidt (`arXiv:2504.14048`, 2025/2026):** Formulated the Generalized Grothendieck--Andr\'e Period Conjecture and the Split Semi-Elliptic Schanuel Conjecture for arbitrary complex lattices $\Omega \subset \mathbb{C}$ (including transcendental $j(E)$). No proof for $j(E) \notin \overline{\mathbb{Q}}, s \ge 1$.
2. **`arXiv:2611.25399` (Nov. 19, 2026):** Treated local $p$-adic periods in $B_{\mathrm{dR}}$ and explicitly noted that complex Grothendieck--Andr\'e for transcendental $j(E)$ remains open.
3. **Prior repository entries (`papers/elliptic-schanuel-algebraic-curves/`, `papers/split-semi-abelian-schanuel/`, `papers/non-split-semi-elliptic-schanuel/`):** Proved the $s=0$ period bound $\ge 4$ for transcendental $j(E)$ and the full $s \ge 1$ conjectures only for fixed algebraic varieties over $\overline{\mathbb{Q}}$ (trivial reductive monodromy).
4. **This work (`papers/varying-moduli-elliptic-schanuel/`):** Resolves the genuinely non-isotrivial varying-moduli case ($j(E) \notin \overline{\mathbb{Q}}$, arbitrary $r \ge 0, s \ge 1$) with non-abelian $\Gamma(2) \subset \mathrm{SL}_2(\mathbb{Z})$ reductive monodromy, completing the full Split Semi-Elliptic Schanuel Conjecture for all complex elliptic curves $E/\mathbb{C}$ modulo only OpenAI's `Monodromy` preprint.

## Priority Statement
To the best of our multi-channel search as of December 13, 2026, no prior proof of the Varying-Moduli Elliptic or Split Semi-Elliptic Schanuel Conjecture for $j(E) \notin \overline{\mathbb{Q}}$ and $s \ge 1$ (even conditional on `Monodromy`) has appeared in the public literature or open repositories.
