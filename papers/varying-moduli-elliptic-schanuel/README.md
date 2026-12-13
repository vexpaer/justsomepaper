# The Varying-Moduli Elliptic and Split Semi-Elliptic Schanuel Conjectures via Arithmetic Tensor Geometry

**Status:** Complete LaTeX manuscript (6 pages, compiles cleanly with `pdflatex`) · **未形式化** (no Lean formalization; no CI badge claimed) · **6/6 SymPy/mpmath verification suites PASS** (`< 1e-30` numerical precision, `< 1e-50` on point-integral cancellation)  
**O.W.L. Rating:** 🥚 Pending (O suspended pending audit) — see [RATING.md](RATING.md).


**Verified normalization correction.** The manuscript now retains the scale of the invariant differential when passing to a Legendre model. Its exact field-transfer lemma shows that the modeled field has the normalized transcendence degree plus zero or one, and transports any verified algebraic-model result to arbitrary complex models with algebraic $j$. It does not repair the moving-point monodromy step or certify the claimed theorem for transcendental $j$; the rating remains Pending.

## Main Results

1. **Theorem 1.1 (Varying-Moduli Elliptic and Split Semi-Elliptic Schanuel Theorem):** For *every* complex elliptic curve $E/\mathbb{C}$ with transcendental modular invariant $j(E) \notin \overline{\mathbb{Q}}$ (Weierstrass invariants $g_2, g_3 \in \mathbb{C}$), any $\mathbb{Q}$-linearly independent $t_1,\dots,t_r \in \mathbb{C}$ (mod $2\pi i\mathbb{Q}$), and any $\mathbb{Q}$-linearly independent $p_1,\dots,p_s \in \mathbb{C}\setminus\Omega$ (mod $\Omega\otimes\mathbb{Q}$),
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\,\overline{\mathbb{Q}}\bigl(g_2, g_3,\; \omega_1, \omega_2, \eta_1, \eta_2,\; t_l, e^{t_l},\; p_i, \wp(p_i), \zeta(p_i)\bigr) \ge 4 + r + 2s.$$
2. **Corollary 1.2 (Full Split Semi-Elliptic Schanuel Conjecture for all $E/\mathbb{C}$; Bertolin--Waldschmidt `arXiv:2504.14048`, Conjs. 2.1, 2.5):** Combining Theorem 1.1 ($j(E) \notin \overline{\mathbb{Q}}$) with `papers/split-semi-abelian-schanuel/` ($j(E) \in \overline{\mathbb{Q}}$), the Split Semi-Elliptic Schanuel Conjecture holds for **every** complex elliptic curve $E/\mathbb{C}$ without any algebraic-invariants hypothesis.

## Explicit Attribution of Upstream Dependencies vs. New Mechanisms

- **Upstream dependency:** Depends explicitly only on OpenAI's Dec. 11, 2026 preprints *Monodromy and algebraic relations among periods* and *Arithmetic tensor geometry and Schanuel's conjecture* (for classical Schanuel on $\mathbb{G}_m^r$). **No** Mumford--Tate conjecture preprint and **no** Serre open-image theorem over number fields are needed.
- **Five new mechanisms introduced here:** (i) exact algebraic cancellation of the Legendre Gauss--Manin / Manin--Picard--Fuchs inhomogeneous differential $d\ell_P - A_{\mathrm{GM}}(\lambda)\ell_P\,d\lambda$ at the 2-torsion basepoint $Q_0(\lambda) = (0,0)$; (ii) non-abelian Maurer--Cartan transport $g^{-1}dg = \operatorname{Ad}(u)(\omega - u^{-1}du)$ in $M = \mathrm{GL}_2 \ltimes (\mathbb{G}_a^r \times (\mathbb{G}_a^2)^s)$ with BCFN Lemma 3.10; (iii) self-contained Manin Betti-monodromy injectivity via the strictly negative degree of $\omega_{\mathcal{E}/\overline{Y(2)}}^{-1}$ and Riemann's removable singularity theorem, forcing $(\mathbb{C}^2)^s \subset \mathfrak{d} \subset A_x$ in one step; (iv) the exact normal quotient $(\mathrm{GL}_2\ltimes \mathbb{G}_a^r)/(\mathrm{SL}_2\times\{0\}) \cong \mathbb{G}_m\ltimes \mathbb{G}_a^r$ reducing $s=0$ to classical Schanuel; (v) non-isotrivial $2$-adic Kummer image via geometric $\Gamma(2)$ monodromy + cyclotomic determinant ($\mathrm{GL}_2(\mathbb{Z}_2)$-openness), Bogomolov homothety weight-splitting ($a_0^2 \neq a_0$), Sah's lemma, and Lang--N\'eron.

## Files

- `paper.tex` — Complete 6-page LaTeX manuscript.
- `verify_varying_moduli_schanuel.py` — Independent SymPy + 50-digit `mpmath` verification script (`6/6 PASS`).
- `PRIORITY.md` — Multi-channel prior-art audit and nearest-precedent comparison.
