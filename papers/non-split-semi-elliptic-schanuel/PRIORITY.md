# Priority & Multi-Channel Prior-Art Audit

**Target Problem:** Non-Split Semi-Elliptic Schanuel Conjecture, Weierstrass $\sigma$-Conjecture, and Grothendieck--Andr\'e Period Conjecture for general semi-elliptic 1-motives over $\overline{\mathbb{Q}}$ (Bertolin 2002; Bertolin, `arXiv:2509.08700v3`, June 29, 2026).  
**Audit Date:** 2026-12-13  
**Formalization Status:** 未形式化 (unformalized in Lean; no CI badge claimed).

## Channels Checked
- **arXiv (`math.NT`, `math.AG`)**: Checked `arXiv:2509.08700v3`, `arXiv:2504.14048`, `arXiv:2609.15294v1`, and 2025–2026 submissions on semi-elliptic / 1-motive / Weierstrass $\sigma$ Schanuel conjectures.
- **OpenAI Math Repository**: Checked `openai/math` preprints (`379`, `382`, `Monodromy-and-algebraic-relations-among-periods-December-11-2026`, `lean/docs/382.md`).
- **Zenodo, viXra, MathOverflow, GitHub**: Checked for any claimed proofs of Bertolin's Non-Split Semi-Elliptic Conjecture, the $\sigma$-Conjecture, or algebraic independence of $\wp(\alpha), \zeta(\alpha), \sigma(\alpha)$.

## Nearest Precedents & Exact Differences
1. **Bertolin (2002), *P\'eriodes de 1-motifs et transcendance*, J. Number Theory 97:** Formulated the Elliptico--Toric Conjecture and established the geometric equivalence with the Grothendieck--Andr\'e period conjecture for 1-motives. No proof for general points.
2. **Bertolin--Philippon--Saha--Saha (2022), J. Algebra 596:** Proved partial lower bounds on transcendence degree involving Weierstrass $\sigma$ and Serre functions, far short of the full Schanuel bound $3n$ or $s + 2(n+r) + nr$.
3. **Bertolin (`arXiv:2509.08700v3`, June 29, 2026):** Formulated Conjectures 0.2, 0.5, 0.6 and Theorem 7.4 ($\sigma$-Conjecture), proved equivalence with Grothendieck--Andr\'e (Theorem 0.4), and proved *only* the case of CM elliptic curves with **torsion points**.
4. **Bertolin (`arXiv:2609.15294v1`, Sept. 14, 2026):** Proved algebraic independence of $e^{t_l}, \wp(p_i)$ *only* for CM elliptic curves and algebraic arguments (split case, no $\zeta$, no $\sigma$, no Serre third-kind functions, no non-CM curves, no transcendental arguments).
5. **OpenAI (`Monodromy`, Dec. 11, 2026):** Proved classical Schanuel for $\mathbb{G}_m^r$ and established the general compatible-presentation monodromy machinery; did not treat elliptic, split semi-elliptic, or non-split 1-motive / $\sigma$ cases.
6. **Prior repository entries (`papers/elliptic-schanuel-algebraic-curves/`, `papers/split-semi-abelian-schanuel/`):** Treated only pure elliptic ($G = E$) and split semi-abelian ($G = \mathbb{G}_m^r \times A$) varieties where the unipotent radical of $\mathrm{MT}(M)$ is abelian.
7. **This work (`papers/non-split-semi-elliptic-schanuel/`):** Resolves the genuinely **non-split** semi-elliptic case ($0 \to \mathbb{G}_m^r \to G \to E \to 0$) with 2-step nilpotent Heisenberg-type unipotent radical, proving Bertolin's Non-Split Semi-Elliptic Schanuel Conjecture, the Weierstrass $\sigma$-Conjecture (including algebraic independence of $\wp(\alpha), \zeta(\alpha), \sigma(\alpha)$), and the Grothendieck--Andr\'e period conjecture for all semi-elliptic 1-motives over $\overline{\mathbb{Q}}$ (CM and non-CM), modulo only OpenAI's `Monodromy` preprint.

## Priority Statement
To the best of our multi-channel search as of December 13, 2026, no prior proof of the Non-Split Semi-Elliptic Schanuel Conjecture, the Weierstrass $\sigma$-Conjecture, or the algebraic independence of $\wp(\alpha), \zeta(\alpha), \sigma(\alpha)$ (even conditional on `Monodromy`) has appeared in the public literature or open repositories.
