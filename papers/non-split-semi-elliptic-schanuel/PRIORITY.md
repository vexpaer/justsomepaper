# Historical scope and prior-art notes

**December 17 correction:** The [field audit](FIELD-AUDIT.md) refutes the manuscript's stated lower bound. No priority claim for a proof of the conjectures is made.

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
5. **OpenAI, _Monodromy and algebraic relations among periods_ (December 11, 2026):** the published period-orbit statement is for the paper's cohomological systems at number-field points. This draft's false bound is not one of its conclusions.
6. **This manuscript:** the skew-pair normalization calculation is recorded in [FIELD-AUDIT.md](FIELD-AUDIT.md). The original background search does not support a priority claim for a full solution.
