# Grothendieck's Period Conjecture for All Deligne 1-Motives and the General Non-Split Semi-Abelian Schanuel Conjecture

- **Directory**: `papers/general-1motive-schanuel/`
- **Author**: Ximing Wang (December 13, 2026)
- **Status**: Draft (`main`) · **O.W.L. Rating:** 🥚 Pending (O suspended pending audit) — see [RATING.md](RATING.md).
- **Lean / Verification**: **未形式化** (Unformalized in Lean; 6-suite symbolic + 50-digit genus-2 Riemann theta Python verification `6/6 PASS`, precision `< 1e-48`; 9 pp. LaTeX compiled with 0 errors)

## Result scope

The fixed algebraic-endpoint period equality now has a separate proof using OpenAI’s fixed-point period-orbit theorem (Theorem 7.3), a compatible relative-pair realization, Jossen and André. It is conditional on the upstream period-orbit and abelian Mumford–Tate inputs and overlaps Long–Le Blanc’s [broader result](https://hexagonmath.org/2612.01652v1); no first-priority claim is made. The varying-endpoint and raw-theta statements below remain draft claims. [Theta normalization and exact missing field comparison](THETA-SCOPE.md).

## Statements in the draft

1. **Grothendieck's (1966) Period Conjecture for Every Deligne 1-Motive over $\overline{\mathbb{Q}}$** (Corollary 1.3): For *any* Deligne 1-motive $M = [u : X_M \to G]$ defined over $\overline{\mathbb{Q}}$ ($0 \to \mathbb{G}_m^r \to G \to A \to 0$ of arbitrary abelian dimension $g = \dim A \ge 0$, arbitrary torus rank $r \ge 0$, arbitrary non-split extension class, and arbitrary lattice morphism $u : \mathbb{Z}^s \to G(\overline{\mathbb{Q}})$),
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\,\overline{\mathbb{Q}}(\mathrm{periods}(M)) \;=\; \dim_{\mathbb{Q}} G_{\mathrm{mot}}(M) \;=\; \dim_{\mathbb{Q}} \operatorname{MT}(M).$$
2. **Differential General Non-Split Semi-Abelian Schanuel Theorem** (Theorem 1.2; Bertolin 2002, André 2004, Bertolin–Philippon–Saha–Saha 2022): For any non-degenerate datum $(B; \mathcal{L}_1,\dots,\mathcal{L}_N; X; R_1,\dots,R_N)$ of symmetric rigidified line bundles on an abelian variety $B/\overline{\mathbb{Q}}$ whose simple factors occur in $A_0/\overline{\mathbb{Q}}$ (with $\overline{\mathbb{Z} X}^{\mathrm{Zar}} = B$),
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\,\overline{\mathbb{Q}}\bigl(\Pi_{A_0}, p_B, \zeta_B(p_B), X, \tau_1,\dots,\tau_N, R_1,\dots,R_N\bigr) \;\ge\; \dim\operatorname{MT}(A_0) + 2\dim B + N.$$
3. **Higher-Dimensional Riemann Theta Schanuel Conjecture** (Corollary 1.5): For any principally polarized abelian variety $(A, \Theta)/\overline{\mathbb{Q}}$ of arbitrary dimension $g \ge 1$ and $p_1,\dots,p_s \in \operatorname{Lie}(A)(\mathbb{C})$ generating a Zariski-dense subgroup of $A^s$, $\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}(\Pi_A, p_i, \zeta_A(p_i), P_i, \theta(p_i;\tau)) \ge \dim\operatorname{MT}(A) + (2g+1)s$ (and $\ge \dim\operatorname{MT}(A) + 2gs + \frac{s(s+1)}{2}$ including $\theta(p_i+p_j;\tau)$).

## Upstream Dependency Boundary

- Depends explicitly on OpenAI's December 11, 2026 *Monodromy and algebraic relations among periods* preprint (`Lemmas 4.1–4.2`, `Theorems 5.5 & 6.1`, `Proposition 7.1`, `Corollary 7.2`).
- For all $g_0 \le 3$, all CM abelian varieties of arbitrary dimension, all products of elliptic curves, and all simple abelian varieties of prime dimension, the Mumford–Tate conjecture is a classical unconditional theorem (Serre, Deligne, Tankeev, Ribet, Moonen–Zarhin, Pink), so **no** Mumford–Tate preprint is required. For general abelian varieties of dimension $g_0 \ge 4$, the proof additionally uses OpenAI's December 11, 2026 *Mumford–Tate* preprint.

## Files

- `paper.tex`: Complete 9-page LaTeX manuscript.
- `verify_general_1motive_schanuel.py`: Independent 6-suite symbolic and 50-digit genus-2 Riemann theta verification script (`6/6 PASS`, max error `< 1e-48`).
- `PRIORITY.md`: Multi-channel prior-art search log and novelty boundaries.
