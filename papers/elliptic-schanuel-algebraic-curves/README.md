# The Elliptic Schanuel Conjecture for Algebraic Elliptic Curves and Period Transcendence via Arithmetic Monodromy

**Author:** Ximing Wang  
**Status:** Provisional original manuscript (2026-12-13); **未形式化 (Not Lean-formalized; no CI badge)**  
**O.W.L. Rating:** 🐦‍🔥 **O** (provisional, 93 pts; see [`ratings.json`](../../ratings.json) and [`PRIORITY.md`](PRIORITY.md))

## Main Results

Let $E/\overline{\mathbb{Q}}$ be an elliptic curve $y^2 = 4x^3 - g_2 x - g_3$ with period lattice $\Omega = \mathbb{Z}\omega_1 + \mathbb{Z}\omega_2$, quasi-periods $\eta_1, \eta_2$, endomorphism field $k = \operatorname{End}(E) \otimes_{\mathbb{Z}} \mathbb{Q}$, and Mumford–Tate dimension $r_{\mathrm{red}}(E) = 4$ (non-CM) or $2$ (CM).

1. **Theorem 1.1 & Corollary 1.2 (Elliptic Schanuel Conjecture for all $E/\overline{\mathbb{Q}}$):** For every $s \ge 1$ and any $p_1, \dots, p_s \in \mathbb{C}\setminus\Omega$ that are $k$-linearly independent modulo $\Omega$, the $r_{\mathrm{red}}(E) + 2s$ Kähler differentials $d\omega_1, (d\omega_2,) d\eta_1, (d\eta_2,) w_1(p_1), w_2(p_1), \dots, w_1(p_s), w_2(p_s) \in \Omega^1_{\mathbb{C}/\overline{\mathbb{Q}}}$ are $\mathbb{C}$-linearly independent. Consequently,
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}\bigl(\omega_1, \omega_2, \eta_1, \eta_2, p_1, \dots, p_s, \wp(p_1), \dots, \wp(p_s), \zeta(p_1), \dots, \zeta(p_s)\bigr) \;\ge\; r_{\mathrm{red}}(E) + 2s,$$
   and $\operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}(p_1,\dots,p_s,\wp(p_1),\dots,\wp(p_s),\zeta(p_1),\dots,\zeta(p_s)) \ge 2s$. In particular, for every nonzero algebraic number $\alpha \in \overline{\mathbb{Q}}\setminus\Omega$, $\wp(\alpha)$ and $\zeta(\alpha)$ are algebraically independent over $\overline{\mathbb{Q}}$.
2. **Theorem 1.3 (Grothendieck–André Period Bound for arbitrary $E/\mathbb{C}$):** For every complex elliptic curve $E/\mathbb{C}$ with transcendental $j(E)$,
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}(g_2, g_3, \omega_1, \omega_2, \eta_1, \eta_2) \;\ge\; 4.$$

## Explicit Framework Dependency & Scope

- **Framework dependency:** All main theorems are proved **modulo** the core arithmetic-monodromy and jet-filtration results of OpenAI's December 11, 2026 preprint [*Monodromy and algebraic relations among periods*](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026) (`Lemmas 4.1–4.2`, `Theorem 5.5`, `Theorem 6.1`, `Proposition 7.1`, `Corollary 7.2`), together with classical theorems of Deligne, Serre, Igusa, and Lang–Néron. Independent Lean 4 verification of the upstream OpenAI preprint is tracked at [math.mit.edu/~drew/schanuel/](https://math.mit.edu/~drew/schanuel/).
- **Three new mathematical mechanisms beyond OpenAI's exponential $\mathbb{G}_m^s$ paper:**
  1. *2-torsion basepoint shift* $Q_0 = (\wp(\omega_1/2), 0) \in E(\overline{\mathbb{Q}})\setminus\{O\}$ yielding convergent second-kind integrals and compatibly presented smooth affine divisor pairs $(E\setminus\{O\}, \{Q_0, P_i\})$;
  2. *Topological period & Albanese obstruction* on a smooth projective model $\widetilde{G}$ replacing Rosenlicht's simple-pole residue (which vanishes identically on elliptic curves) with closed-loop integration $\int_\gamma(-dF) \in D \cap (\mathbb{Z}^2)^s$;
  3. *Elliptic Kummer image over function fields* (Serre's open image + Sah's lemma + Lang–Néron, including CM split-2 primes such as $\mathbb{Q}(\sqrt{-7})$) coupled with pure weight-$1$ sub-MHS $W_\lambda \cong H^1(E)$ and general Deligne bigradings $I^{p,q}$.
- **Open frontiers:** Varying $E/\mathbb{C}$ with $s \ge 1$ ($j(E)$ transcendental), non-split semi-elliptic $\sigma$-functions, split semi-elliptic $\mathbb{G}_m^r \times E^s$, and higher-dimensional abelian varieties remain open (Remark 5.2).

## Verification & Files

- `paper.tex` — Complete 12-page LaTeX manuscript (compiles cleanly with `pdflatex`, 0 warnings/errors).
- `verify_elliptic_schanuel.py` — Independent symbolic (`SymPy`) and 35-digit numerical (`mpmath`) verification script (6/6 suites passing: non-CM $\omega$/$\operatorname{Ad}(u)$ identities, pure weight-1 sub-MHS $W_\lambda$ cancellation, CM commutant including split-2 $\mathbb{Q}(\sqrt{-7})$, 2-torsion basepoint shift quadrature to $< 10^{-30}$, Gauss–Manin horizontal transport regularity, and split semi-elliptic Weil-pairing quadric).
- `PRIORITY.md` — Priority assessment, literature comparison, and independent O-gate review.
- **Lean status:** 未形式化 (Not Lean-formalized; no Lean priority claim or CI badge).
