# Novelty and Prior-Art Check

**Paper:** *CM-Coset Collapse, Signature-Squaring, and Unconditional Zero-Exclusion for Non-CM Number Fields Across the Unresolved Critical Strip*  
**Author:** Ximing Wang  
**Date of audit:** December 1, 2026  
**Overall priority assessment:** **Provisional novelty** — no prior proof of our main results (Theorems 1.2, 1.3(i)–(iii), 1.4(i)–(ii), Corollary 1.5, Theorem 1.6(i)–(ii), and Theorem 1.7(i)–(ii)) was identified in the literature searches documented below. As standard in this repository, provisional novelty records the outcome of available searches and is not a certification of global priority.

---

## 1. Primary Literature Inspected and Credited

### Late-November 2026 ERH and QRH Frontier
1. **Levent Alpöge and Claude** (Nov 20, 2026), *The Riemann Hypothesis and the Generalized Riemann Hypothesis for Dirichlet $L$-functions*, `https://alpo.ge/remark.pdf`, `https://github.com/leanprover-community/riemann-hypothesis`.
   - **Credited baseline:** Unconditional RH and Dirichlet GRH. Used as the sole ERH input in Theorem 1.4, Corollary 1.5, and Theorem 1.6.
2. **Axiom Math** (Nov 29, 2026), *The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields*, Hexagon `2611.01389v1`, `https://hexagonmath.org/2611.01389v1`.
   - **Credited baseline:** Unconditional ERH for totally real and CM Dedekind zeta functions and uniform-sign finite-order Hecke characters over totally real fields. Does not address zero-density or zero-exclusion for mixed-signature or non-CM fields.
3. **Baiying Liu** (Nov 30, 2026), *On the Generalized Riemann Hypothesis for Totally Real and CM Fields*, Hexagon `2611.01371v3`, `https://hexagonmath.org/2611.01371`.
   - **Credited baseline:** GRH for totally real and CM fields. Used alongside Axiom Math in Lemma 2.1, Proposition 1.1, Theorems 1.2, 1.3, and 1.7.
4. **Baiying Liu** (Nov 20, 2026), *Improved quasi-Riemann hypotheses for Dedekind zeta functions*, Hexagon `2611.00741v1` (improving **Cureton–Thorner** `2610.00200v2`, $31/32$, and **Boyang Hu** `2610.00216v2`, $7/8$).
   - **Credited baseline:** Universal zero-free half-plane $\operatorname{Re} s > \theta_G = 0.8733326\dots$ for all unitary Hecke, Artin, and Weil $L$-functions. Our paper establishes unconditional $100\%$ zero-exclusion and sub-Density-Hypothesis zero-density bounds strictly inside the entire unresolved strip $(\frac{1}{2}, \theta_G]$ beneath $\theta_G$.
5. **Ximing Wang** (Nov 30 & Dec 1, 2026), companion papers [`erh-off-line-artin-monomial-cones`](../erh-off-line-artin-monomial-cones/) and [`erh-non-cm-obstructions-reductions`](../erh-non-cm-obstructions-reductions/).
   - **Relationship:** Papers 1–2 established meromorphic, representation-theoretic, linear-algebraic, and Hadamard–inertia obstructions to direct transfer of the CM framework to single non-CM fields; the present Paper 3 pivots to positive unconditional results across $(\frac{1}{2}, \theta_G]$ via CM-coset collapse and signature-squaring.

### 2026 $\mathrm{GL}_2$ Moments and Zero-Density Literature
6. **Andrew Pearce-Crump** (Sep 30 / revised Oct 22, 2026), *The sixth moment of a degree two $L$-function of arbitrary level*, `arXiv:2609.39706v2`.
   - **Credited baseline:** Arbitrary-level sixth moment $\int_0^T |L(\frac{1}{2}+it, f)|^6\,dt \ll_{f,\varepsilon} T^{2+\varepsilon}$ (Theorem 1.1, extending Jutila 1987 Theorem 4.7) and zero-density Theorem 1.5 achieving $A(\sigma) < 2$ for $\sigma > \frac{63}{71} \approx 0.8873$ and $A(\sigma) = \frac{4}{4\sigma-1}$ for $\sigma \ge \frac{147}{155} \approx 0.9484$.
   - **Our distinction (Theorem 1.6(ii)):** Both of Pearce-Crump's thresholds $\frac{63}{71}$ and $\frac{147}{155}$ lie strictly *outside* Baiying Liu's universal QRH $\theta_G = 0.8733\dots$, leaving Pearce-Crump Theorem 1.5 vacuous on $(\frac{1}{2}, \theta_G]$. Pairing Alpöge–Claude RH (which eliminates the Type I barrier down to $\frac{3}{4}$) with Pearce-Crump Theorem 1.1 extends the sharpest branch $T^{\frac{4(1-\sigma)}{4\sigma-1}+\varepsilon}$ all the way down to $\sigma > \frac{3}{4}$, strictly beating both Cossaboom and the Density Hypothesis across the entire upper unresolved strip $(\frac{3}{4}, \theta_G]$.
7. **Catherine Cossaboom** (Sep 23, 2026), *Zero density estimates for $\mathrm{GL}_2$ automorphic $L$-functions*, `arXiv:2609.27715v1`.
   - **Credited baseline:** Unconditional bound $N_\pi(\sigma, T) \ll T^{\frac{5}{2}(1-\sigma)+o(1)}$ on $[\frac{1}{2}, 1]$ via Guth–Maynard methods. Our Theorem 1.6(i)–(ii) strictly improves this to $T^{2(1-\sigma)+o(1)}$ (RH alone) and $T^{\frac{4(1-\sigma)}{4\sigma-1}+\varepsilon}$ (RH + Pearce-Crump) throughout $(\frac{3}{4}, \theta_G]$ for all primitive holomorphic cusp forms.

### Classical Analytic and Algebraic Foundations Credited
8. **Kannan Soundararajan** (2009), *Moments of the Riemann zeta function*, Ann. of Math. (2) 170, 981–993 — credited for the Selberg–Soundararajan explicit-formula method adapted in our self-contained Proposition 1.1.
9. **Leo Goldmakher and Benoît Louvel** (2013), *A quadratic large sieve inequality over number fields*, Math. Proc. Cambridge Philos. Soc. 154, 193–212 (generalizing **Heath-Brown** 1995) — credited for Theorem 1.1 used in Lemma 4.2 and Theorem 1.3(iii).
10. **Hugh L. Montgomery** (1971), **Iwaniec–Kowalski** (2004), **Montgomery–Vaughan** (2007), **Pierre Deligne** (1974), **Deligne–Serre** (1974), **Atkin–Li** (1978), **Matti Jutila** (1987), **Anton Good** (1982), **Wolfgang Müller** (1992), **Jürgen Neukirch** (1999), **Lagarias–Odlyzko** (1977) — credited for classical analytic, automorphic, and algebraic tools.

---

## 2. Result-by-Result Priority Summary

| Result | Status | Attribution / Distinction |
| --- | --- | --- |
| Proposition 1.1 — Self-contained sub-polynomial Lindelöf for $\mathcal{H}_F^{\mathrm{ERH}}$ | Standard consequence of proved ERH (self-contained proof provided) | Soundararajan (2009, Lemma 1), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371v3`), Alpöge–Claude (2026) credited |
| Theorem 1.2 — Master CM-coset collapse zero-density theorem on $(\frac{3}{4}, 1]$ | **Provisional novelty** (no prior proof found) | Combines CM-coset subgroup collapse into $\mathcal{H}_F^{\mathrm{ERH}}$ with Halász–Montgomery ($w(y)=ye^{-y}$) and proved CM/totally real ERH |
| Theorem 1.3(i)–(iii) — Non-CM mixed-signature families $\mathcal{X}(k,\pm\mathbf{s};Q)$ & $\mathcal{K}(k,\mathbf{s};X)$ across all of $(\frac{1}{2}, \theta_G]$ | **Provisional novelty** (no prior proof found) | Signature-squaring ($2\times$ sharper than DH in $X$) on $(\frac{3}{4}, 1]$; Goldmakher–Louvel (2013) + ERH for $\zeta_k$ on $(\frac{1}{2}, \frac{3}{4}]$; unit-order suppression Remark 4.1 |
| Theorem 1.4(i)–(ii) & Corollary 1.5 — Arbitrary non-CM Dirichlet twists ($m \le 15$, $m_{\mathrm{eff}} = 2, 3$) and $K_d = \mathbb{Q}((2d^2)^{1/4})$ via Alpöge–Claude alone | **Provisional novelty** (no prior proof found) | Uses only Alpöge–Claude (2026), Deligne (1974), Deligne–Serre (1974), Atkin–Li (1978), and explicit $A_4$/$S_4$ and $D_4$ inductions |
| Theorem 1.6(i)–(ii) — Fixed non-CM $S_3$/$D_4$ fields & arbitrary-level $\mathrm{GL}_2$ cusp forms in $t$-aspect on $(\frac{3}{4}, \theta_G]$ | **Provisional novelty** (no prior proof found) | Extends Pearce-Crump (`2609.39706v2`, Thm 1.5) sharpest branch from $\frac{147}{155}$ down to $\frac{3}{4}$ using Alpöge–Claude RH + Pearce-Crump Thm 1.1; strictly beats Cossaboom (`2609.27715v1`) and DH across all of $(\frac{3}{4}, \theta_G]$ |
| Theorem 1.7(i)–(ii) — Almost-all Prime Ideal Theorem & least degree-$1$ split prime ideal $(\log D_K)^{2+\eta}$ for non-CM $\mathcal{K}(k,\mathbf{s};X)$ | **Provisional novelty** (no prior proof found) | Penetrates far beyond universal QRH's $(\log D_K)^{7.895}$ arbitrarily close to full ERH $(\log D_K)^2$ |

---

## 3. Scope and Disclosure of AI Assistance

**Scope note:** This paper does *not* prove full ERH ($\operatorname{Re} s = \frac{1}{2}$) unconditionally for any individual non-CM number field. Rather, it establishes unconditional zero-exclusion for $100\%$ of non-CM number fields in natural families across the entire unresolved strip $(\frac{1}{2}, \theta_G]$, strictly sub-Density-Hypothesis zero-density bounds for fixed non-CM $S_3$/$D_4$ fields and arbitrary-level $\mathrm{GL}_2$ cusp forms on $(\frac{3}{4}, \theta_G]$, and sharp arithmetic consequences approaching full ERH precision.

**AI disclosure:** Literature review, theorem discovery, counterexample and edge-case auditing (including catching unit-order suppression, $C_c^\infty$ pole decay, and squarefree-removal subtleties), proof construction, pure-Python computational verification (`verification.py`), PARI/GP cross-checks, adversarial auditing (`proof_audit.md`), and LaTeX manuscript preparation were conducted in an AI-assisted mathematical research loop. All external references and theorem statements were verified directly against the primary sources.
