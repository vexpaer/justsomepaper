**Current audit overrides the earlier priority assessment.** The printed field bound fails on an explicit half-period example. See [field audit](FIELD-AUDIT.md). The older searches below document the history of the draft and do not establish mathematical priority.

# Priority and Prior Work — Varying-Moduli Non-Split Semi-Elliptic and Weierstrass $\sigma$ Schanuel Conjectures

- **Status:** 🟡 Provisional first proof for transcendental $j(E) \notin \overline{\mathbb{Q}}$ (conditional only on OpenAI `Monodromy` Dec. 11, 2026 + classical Schanuel; no `Mumford–Tate` preprint and no Serre open-image theorem over number fields).
- **Lean 4 status:** 未形式化 (unformalized; no Lean priority claim).
- **O.W.L. assessment:** `Pending` (awaiting independent O-gate scope, proof, and priority audit under `RATING_POLICY.md` v1.3).

## Literature & Prior-Art Audit (Checked 2026-12-13)

1. **Bertolin (`arXiv:2509.08700v3`, June 2026; `arXiv:2604.24128v3`, July 2026; `arXiv:2609.15294v1`, Sept. 2026):** Formulates the Non-Split Semi-Elliptic Schanuel Conjecture (Conjs. 0.2, 0.5, 0.6) and the Weierstrass $\sigma$-Conjecture (Thm. 7.4), computes $\dim \mathcal{G}_{\mathrm{mot}}(M)$ for arbitrary 1-motives, and proves only CM algebraic-invariant cases.
2. **Local $p$-adic periods (`arXiv:2611.25399`, Nov. 19, 2026):** Treats only local $p$-adic periods of 1-motives, not complex transcendental-moduli $\sigma$-values.
3. **OpenAI Math (`Monodromy`, Dec. 11, 2026):** Establishes the general algebraic monodromy principle for periods and treats the exponential $\mathbb{G}_m^s$ case; does not construct the varying-moduli Poincaré biextension connection, non-abelian $\mathrm{SL}_2$-collapse for indefinite $H_\nu$, or Weierstrass $\sigma$ specialization.
4. **Companion manuscripts in this repository:**
   - `papers/non-split-semi-elliptic-schanuel/`: Fixed algebraic invariants $j(E) \in \overline{\mathbb{Q}}$ only (relies on Serre's open-image theorem over number fields).
   - `papers/varying-moduli-elliptic-schanuel/`: Split semi-elliptic case ($H_\nu = 0$, no $\sigma$-functions or non-split biextensions) for $j(E) \notin \overline{\mathbb{Q}}$.
   - **Distinct contribution here:** Removes the $g_2, g_3 \in \overline{\mathbb{Q}}$ restriction in the non-split / Weierstrass $\sigma$ setting via exact varying-moduli Maurer–Cartan cancellation along $d\lambda \neq 0$, $\mathrm{SL}_2$-invariant Lie collapse for arbitrary (including indefinite) symmetric $H_\nu$, non-CM integer subscheme descent over $Y(2)$, and non-isotrivial $2$-adic Kummer openness in $\mathrm{GL}_2 \ltimes U_M$.
