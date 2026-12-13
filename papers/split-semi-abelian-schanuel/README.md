# The Split Semi-Abelian and Abelian Schanuel Conjectures for Algebraic Abelian Varieties via Arithmetic Monodromy

**Author:** Ximing Wang  
**Status:** Provisional original manuscript (2026-12-13); **未形式化 (Not Lean-formalized; no CI badge)**  
**O.W.L. Rating:** 🐦‍🔥 **O** (provisional, 94 pts; see [`ratings.json`](../../ratings.json) and [`PRIORITY.md`](PRIORITY.md))

## Main Results

Let $A_0/\overline{\mathbb{Q}}$ be an abelian variety of dimension $g_0 \ge 1$ with Mumford–Tate group $\operatorname{MT}(A_0)$ and period matrix $\Pi_{A_0}$, and let $B/\overline{\mathbb{Q}}$ be any abelian variety whose simple isogeny factors occur in $A_0$ (for example $B = A_0^s$).

1. **Theorem 1.1 & Corollary 1.2 (Split Semi-Abelian & Abelian Schanuel Conjectures):** For every $r \ge 0$, any $z_1,\dots,z_r \in \mathbb{C}$ that are $\mathbb{Q}$-linearly independent modulo $2\pi i\mathbb{Q}$, and any $p \in \operatorname{Lie}(B)(\mathbb{C})$ whose image $P = \exp_B(p) \in B(\mathbb{C})$ generates a Zariski-dense subgroup $\overline{\mathbb{Z}P}^{\mathrm{Zar}} = B$, the $\dim\operatorname{MT}(A_0) + r + 2\dim B$ corresponding Kähler differentials are $\mathbb{C}$-linearly independent in $\Omega^1_{\mathbb{C}/\overline{\mathbb{Q}}}$. Consequently,
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}\bigl(\Pi_{A_0},\; z_1,\dots,z_r,\; e^{z_1},\dots,e^{z_r},\; p,\; \zeta_B(p),\; P\bigr) \;\ge\; \dim\operatorname{MT}(A_0) + r + 2\dim B,$$
   and $\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}(z_1,\dots,z_r, e^{z_1},\dots,e^{z_r}, p, \zeta_B(p), P) \ge r + 2\dim B$.
2. **Corollary 1.3 (Full Split Semi-Elliptic Schanuel Conjecture & Classical Consequences):** Specializing to $A_0 = E/\overline{\mathbb{Q}}$ and $B = E^s$ resolves the Split Semi-Elliptic Schanuel Conjecture (Bertolin–Waldschmidt `arXiv:2504.14048`, Hardy–Ramanujan J. 48, 2026, Conjecture 2.5) modulo OpenAI's `Monodromy` preprint alone, and implies:
   - Algebraic independence of $e^\alpha, \wp(\beta), \zeta(\beta)$ for every nonzero $\alpha \in \overline{\mathbb{Q}}$ and $\beta \in \overline{\mathbb{Q}}\setminus\Omega$;
   - Algebraic independence of $\pi$, $e$, and $\Gamma(1/4)$ over $\overline{\mathbb{Q}}$ (via the CM curve $y^2 = 4x^3 - 4x$ with $\omega_1 = \Gamma(1/4)^2/(2\sqrt{2\pi})$ and $\omega_1\eta_1 = \pi$).

## Explicit Framework Dependencies & Scope

- **Core dependency:** All results are proved **modulo** OpenAI's December 11, 2026 preprint [*Monodromy and algebraic relations among periods*](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026) (`Lemmas 4.1–4.2`, `Theorem 5.5`, `Theorem 6.1`, `Proposition 7.1`, `Corollary 7.2`), together with classical theorems of Deligne, Serre, Bogomolov, Faltings, and Lang–Néron.
- **Mumford–Tate dependency:** For all products of elliptic curves, all CM abelian varieties of arbitrary dimension, all abelian surfaces ($g_0=2$) and threefolds ($g_0=3$), and all simple abelian varieties of prime dimension, the Mumford–Tate conjecture is a classical unconditional theorem (requiring **only** `Monodromy` above). For general abelian varieties of dimension $g_0 \ge 4$, the proof additionally uses OpenAI's companion December 11, 2026 preprint [*The Mumford–Tate conjecture for abelian varieties*](https://github.com/openai/math/tree/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026).
- **Open frontiers:** Non-split semi-abelian extensions $0 \to \mathbb{G}_m^r \to G \to A \to 0$ (Weierstrass $\sigma$-functions and Serre third-kind differentials) and varying complex abelian varieties with transcendental moduli ($s \ge 1$) remain open (Remark 4.2).

## Verification & Files

- `paper.tex` — Complete 12-page LaTeX manuscript (compiles cleanly with `pdflatex`, 0 errors).
- `verify_semi_abelian_schanuel.py` — Independent symbolic (`SymPy`) and 35-digit numerical (`mpmath`) verification script (6/6 suites passing: CM split semi-elliptic Weil-pairing quadric, non-CM split semi-elliptic $\omega$/$\operatorname{Ad}(u)$ identities, genus-2 $\mathrm{GSp}_4$ symplectic quadrics, product $E_1\times E_2$ fixed-base quotient, Bogomolov homothety weight-splitting & sub-MHS cancellation, and 35-digit CM $\Gamma(1/4)$/$\pi$ identity).
- `PRIORITY.md` — Priority assessment, literature comparison, and independent O-gate review.
- **Lean status:** 未形式化 (Not Lean-formalized; no Lean priority claim or CI badge).
