# The Non-Split Semi-Elliptic and Weierstrass $\sigma$ Schanuel Conjectures via Arithmetic Tensor Geometry

**Status:** Complete LaTeX manuscript (10 pages, compiles cleanly with `pdflatex`) · **未形式化** (no Lean formalization; no CI badge claimed) · **6/6 SymPy/mpmath verification suites PASS** (`< 1e-30` numerical precision)  
**O.W.L. Rating:** 🥚 Pending (O suspended pending audit) — see [RATING.md](RATING.md).

## Main Results

Let $E/\overline{\mathbb{Q}}$ be any elliptic curve ($g_2, g_3 \in \overline{\mathbb{Q}}$, CM or non-CM), with $k := \operatorname{End}(E)\otimes_{\mathbb{Z}}\mathbb{Q}$, $r_{\mathrm{red}}(E) = \dim \mathrm{MT}(E) \in \{2, 4\}$, Weierstrass functions $\wp, \zeta, \sigma$, and Serre's third-kind function $F_q(p) := \frac{\sigma(p-q)}{\sigma(p)\sigma(q)}e^{\zeta(q)p}$.

1. **Theorem 1.1 (Differential Non-Split Semi-Elliptic Schanuel Theorem):** In a unified Hermitian Poincar\'e biextension formulation $(E, m, N, H_1, \dots, H_N)$ ($H_\nu = M_\nu + M_\nu^* \in \mathrm{Herm}_m(\operatorname{End}(E))$), the algebraic left Maurer--Cartan form $\omega = \Phi^{-1}d\Phi$ on the $\overline{\mathbb{Q}}$-locus $W$ has full rank $\dim \mathrm{MT}(E) + 2m + N = r_{\mathrm{red}}(E) + 2m + N$.
2. **Corollary 1.2 (Non-Split Semi-Elliptic Schanuel & Lindemann--Weierstrass Conjectures; Bertolin `arXiv:2509.08700v3`, Conjs. 0.2, 0.5, 0.6):** For $\mathbb{Q}$-linearly independent $t_1,\dots,t_s \in \mathbb{C}$ (mod $2\pi i\mathbb{Q}$) and $k$-linearly independent $p_1,\dots,p_n, q_1,\dots,q_r \in \mathbb{C}\setminus\Omega$ (mod $\Omega\otimes\mathbb{Q}$),
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\,\overline{\mathbb{Q}}\bigl(\omega_a,\eta_a, t_l, e^{t_l}, p_i, \wp(p_i), \zeta(p_i), q_j, \wp(q_j), \zeta(q_j), F_{q_j}(p_i)\bigr) \ge r_{\mathrm{red}}(E) + s + 2(n+r) + nr.$$
3. **Corollary 1.3 (Weierstrass $\sigma$-Conjecture; Bertolin `arXiv:2509.08700v3`, Theorem 7.4):** For $k$-linearly independent $p_1,\dots,p_n \in \mathbb{C}\setminus\Omega$, at least $3n$ of $p_i, \wp(p_i), \zeta(p_i), \sigma(p_i)$ are algebraically independent over $\overline{\mathbb{Q}}$. In particular, for every algebraic $\alpha \in \overline{\mathbb{Q}}\setminus\Omega$ ($2\alpha \notin \Omega$), the three numbers $\wp(\alpha), \zeta(\alpha), \sigma(\alpha)$ are algebraically independent over $\overline{\mathbb{Q}}$. Including all $\binom{n+1}{2}$ symmetric pairs $\sigma(p_i + p_j)$ gives $\ge r_{\mathrm{red}}(E) + 2n + \frac{n(n+1)}{2}$.
4. **Corollary 1.4 (Grothendieck--Andr\'e Period Conjecture for Semi-Elliptic 1-Motives):** Holds for every 1-motive $M = [u : \mathbb{Z}^n \to G]$ over $\overline{\mathbb{Q}}$ whose abelian part is an elliptic curve $E/\overline{\mathbb{Q}}$.

## Explicit Attribution of Upstream Dependencies vs. New Mechanisms

- **Upstream dependency:** Depends explicitly on OpenAI's Dec. 11, 2026 preprint *Monodromy and algebraic relations among periods* (`Lemmas 4.1–4.2`, `Theorem 5.5`, `Theorem 6.1`, `Proposition 7.1`, `Corollary 7.2`). **No** Mumford--Tate conjecture preprint is needed because Serre's open-image theorem already holds for elliptic curves.
- **Five new mechanisms introduced here:** (i) exact algebraic cancellation in $d\Pi_{\mathrm{const}}\cdot\Pi_{\mathrm{const}}^{-1}$ for Serre's function $F_q(p)$; (ii) 2-step nilpotent Heisenberg-type Maurer--Cartan transport $g^{-1}dg = \operatorname{Ad}(u)(\omega - u^{-1}du)$ with BCFN Lemma 3.10; (iii) unified Hermitian Poincar\'e Divisor Monodromy and Central Descent Lemma; (iv) smooth affine relative cohomology presentation $H^1(U_G, \{1_G, R\})$ ($H^2(U_E)=0$) and non-split 1-motive Kummer image over function fields (Ribet commutator + Bogomolov homothety $a_0^2 \neq a_0$ + Serre + Sah + Lang--N\'eron); (v) Tannakian sub-MHS stability of nonlinear vanishing ideals on $\mathrm{MT}(E)\ltimes U_M$.

## Files

- `paper.tex` — Complete 10-page LaTeX manuscript.
- `verify_non_split_semi_elliptic.py` — Independent SymPy + 50-digit `mpmath` verification script (`6/6 PASS`).
- `PRIORITY.md` — Multi-channel prior-art audit and nearest-precedent comparison.
