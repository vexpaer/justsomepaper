# Linear-Algebraic Obstructions, Hadamard–Inertia Defects, and Two-Cutoff Analytic Reductions for the Extended Riemann Hypothesis over Non-CM Number Fields

**Author:** Ximing Wang.

**Author:** Ximing Wang  
**Date:** December 1, 2026  
**Status:** Provisional novelty (no prior equivalent proof identified in the documented searches; see [`novelty_check.md`](novelty_check.md)). **Scope note:** This paper does *not* prove ERH unconditionally for any non-CM number field; Theorems 1.1–1.5(2) are unconditional obstruction, classification, and analytic-reduction theorems, and Theorem 1.5(3) isolates non-CM factors using the November 2026 CM/totally real ERH theorems.  
**Verification:** Pure mathematical proof with line-by-line 9-point adversarial audit ([`proof_audit.md`](proof_audit.md)) and standalone pure-Python cross-verification ([`verification.py`](verification.py)). No Lean 4 formalization is included or claimed (outside project scope).

---

## Overview

Following the November 2026 proofs of RH and Dirichlet GRH (Alpöge–Claude) and ERH/GRH for all totally real and CM number fields (Axiom Math, `hexagon:2611.01389v1`; Baiying Liu, `hexagon:2611.01371v3`), every number field that is neither totally real nor CM remains unconditionally open past the quasi-Riemann boundary $\operatorname{Re} s > 0.8733326$. Moving beyond the qualitative remarks in Axiom Math §6.4, this paper establishes five rigorous structural theorems that separate genuine arithmetic-geometric barriers from apparent non-barriers and reduce non-CM ERH unconditionally to a single $\gamma_K$-free two-cutoff inequality.

### Main Results

1. **Theorem 1.1 — Unitary-Frame and Monomial-Cocycle Frobenius Rigidity**
   - Over any finite Galois extension $M \subset \mathbb{C}$ containing an imaginary quadratic field $k_0 = \mathbb{Q}(\sqrt{-d})$ ($H = \operatorname{Gal}(M/k_0)$, $c$ complex conjugation), $N_c = \langle c\gamma c\gamma^{-1} : \gamma \in H \rangle$ is normal in $\operatorname{Gal}(M/\mathbb{Q})$ with fixed field $M^{N_c} = M^{\mathrm{CM}}$.
   - **Linear rigidity:** Any frame $U \in M_{N\times r}(M)$ with arbitrary positive-definite Hermitian Gram matrix $c(U)^T U = G_0 \in \mathrm{GL}_r(k_0)$ transforming by $\gamma(U) = U P(\gamma)$ for an arbitrary (not assumed unitary, permutation, or monomial) map $P : H \to \mathrm{GL}_r(k_0)$ forces $P(c\gamma c\gamma^{-1}) = I_r$ and $P(\gamma)^* G_0 P(\gamma) = G_0$, so $P$ factors through $\operatorname{Gal}(M^{\mathrm{CM}}/k_0)$.
   - **Monomial $1$-cocycle rigidity:** Even for an arbitrary non-unitary $M$-valued monomial $1$-cocycle $P(\gamma) = \Lambda(\gamma)\Pi(\gamma) \in \mathrm{GL}_r(M)$ with positive rational diagonal Gram matrix $c(U)^T U = \mathrm{diag}(d_1,\dots,d_r)$, the permutation homomorphism $\Pi : H \to S_r$ satisfies $\Pi(c\gamma c) = \Pi(\gamma)$ and still factors through $\operatorname{Gal}(M^{\mathrm{CM}}/k_0)$.

2. **Theorem 1.2 — Involution-Compatible Trace Signatures, Sylvester Inertia Obstruction, and the Three-Way Complexification Trap**
   - Exact negative inertia index $n_-(q_{\sigma,\beta})$ of $q_{\sigma,\beta}(x,y) = \operatorname{Tr}_{K/\mathbb{Q}}(\beta x \sigma(y))$ for every number field $K$, every $\sigma \in \operatorname{Aut}(K)$ with $\sigma^2 = \mathrm{id}$, and every $\beta \in (K^{\langle\sigma\rangle})^\times$:
     - $n_-(q_{\mathrm{id},\beta}) = r_2(K) + \#\{v \text{ real} : v(\beta) < 0\} \ge r_2(K)$,
     - $n_-(q_{\sigma,\beta}) = \tfrac{1}{2}r_1(K) + 2r_2(K_+) + 2\,\#\{w \in \Sigma_{\mathbb{R},\mathrm{ram}}(K_+) : w(\beta) < 0\} \ge \tfrac{1}{2}r_1(K) + 2r_2(K_+)$ ($\sigma \neq \mathrm{id}$).
     - Positive definite iff ($K$ totally real, $\sigma = \mathrm{id}$, $\beta \gg 0$) or ($K$ CM, $\sigma = c_K$, $\beta \gg 0$).
   - **Sylvester inertia obstruction:** Rules out any finite trace-resolution identity $\sum_\ell \operatorname{Tr}_{A/k_0}(\beta x(\sigma\otimes c_{k_0})(v_\ell))v_\ell = x$ in $A = K \otimes_{\mathbb{Q}} k_0$ for every non-CM field $K$.
   - **Three-Way Complexification Trap:** Proves that inserting $i = \sqrt{-1}$ along the $r_2(K)$ negative eigenspaces of $q_{\mathrm{id},1}$ fails in all three possible placements ($i \in E_0 \setminus k_0$, external constant $i \notin k_0$, or $i \in k_0 = \mathbb{Q}(i)$) because the $p^e$-Frobenius pairing collapses the sign back to $+1$ at odd inert primes.

3. **Theorem 1.3 — Sharp Quantitative Fischer–Hadamard Defect Trichotomy**
   - **Part (1):** Full algebraic orthogonality $c_{k_0}(U)^T U = I_n$ with Galois equivariance $\gamma(u_\tau) = u_{\gamma\tau}$ is strictly impossible whenever $r_2(K) \ge 1$.
   - **Part (2):** Under relaxed diagonal algebraic normalization $c_{k_0}(u_\tau)^T u_\tau = 1$ with Galois equivariance and linearly independent columns, Fischer's inequality forces the sharp universal trade-off
     $$\mathcal{N}(U) + \tfrac{1}{2}\mathcal{D}_{\mathrm{Had}}(U) \ge r_2(K)\log 2, \qquad \max\!\left(\frac{\mathcal{N}(U)}{r_2(K)},\; \frac{\mathcal{D}_{\mathrm{Had}}(U)}{2r_2(K)}\right) \ge \frac{1}{2}\log 2,$$
     proved sharp over $K$ with $N = n+1$ via rational stereographic approximation on the affine sphere $\sum_{j=1}^{n+1} v_j^2 = 1$.
   - **Part (3):** By contrast, complexified rational trace-orthogonal frames satisfy $U^T U = I_n$, $\det(G_{\mathrm{arch}}) = 1$, and $\inf \mathcal{D}_{\mathrm{Had}}(U) = 0$ (proved via rational Gram--Schmidt density), demonstrating that their failure is strictly finite-place (Theorem 1.2(3)), not archimedean.

4. **Theorem 1.4 — Schur–Deligne Criticality Dichotomy, Bypass of $\gamma_K$, and Exact Ramanujan–Lucas Maass–Shimura Audit of $f_{23}$**
   - **Part (1):** An irreducible Artin $L$-function $L(s,\rho)$ admits a Deligne-critical integer value iff its splitting field $L_\rho$ is totally real or CM; hence $\zeta_K(s)$ splits into critical irreducible Artin factors iff $K$ is totally real or CM.
   - **Part (2):** Proves $\frac{L'(1,\rho)}{L(1,\rho)} = -\frac{L''(0,\rho)}{2L'(0,\rho)} + 2\gamma - 2\log\frac{\sqrt{N_\rho}}{2\pi}$ for self-dual representations with $a_\rho = b_\rho = 1$, but shows this second-order constant is *not* an obstruction (the identical ratio enters $\gamma_{\mathbb{Q}(\sqrt{2})}$ via $\chi_8$, and two-cutoff differencing eliminates $\gamma_K$).
   - **Part (3):** Using exact $\Gamma_0(2)$ modular identities at $\tau_1 = \frac{1+\sqrt{-7}}{2}$ and the Ramanujan–Maass–Shimura differential system, proves *purely algebraically* that the canonically normalized derivatives $Q_m = \frac{(\delta^m f_{23})(\tau_0)}{f_{23}(\tau_0) W_{\mathrm{int}}^m}$ of $f_{23}(z) = \eta(z)\eta(23z)$ at $\tau_0 = \frac{-19+\sqrt{-7}}{46}$ lie in $\mathbb{Q}$ for all $m \ge 0$ and satisfy the exact Ramanujan–Lucas recurrence $Q_{m+1} = \sum_{k=0}^m \binom{m}{k}\frac{L_{k+1}\alpha_k}{24}Q_{m-k}$. Exact evaluation certifies $Q_0,\dots,Q_{110} \in \mathbb{Z}$, with $v_p(Q_m) = 0$ at split primes $p \in \{2,11,23\}$, $v_7(Q_m) = v_7(m!)$ at the ramified prime $7$, and failure of linear $m/p$ divisibility at every supersingular inert prime $p \in \{3,5,13,17,19\}$ ($v_3(Q_8)=v_5(Q_{24})=v_{13}(Q_{60})=v_{17}(Q_{60})=v_{19}(Q_{60})=0$, sharp quadratic envelope $2\sum_{j\ge 1}\lfloor m/p^{2j}\rfloor$ whose prime sum $\sum_p 2(\log p)/(p^2-1) < \infty$ converges).

5. **Theorem 1.5 — Unconditional $\gamma_K$-Free Two-Cutoff Analytic Reduction for Arbitrary Number Fields**
   - Self-contained unconditional proof (combining Stark Siegel-zero exclusion, Lagarias–Odlyzko effective prime ideal theorem, Heath-Brown's quadratic large sieve on $[3,x]$ and $[x,x^2]$, the multiplicative large sieve on $[x^2, \exp((\log x)^3)]$, and Landau's one-sided Mellin criterion) that ERH for *every* number field $K$ reduces to the single one-sided $\gamma_K$-free two-cutoff inequality $\Delta_{K,d}(x, x_1) \le x^{-1/2+\varepsilon}$ for one admissible prime $d \in \mathcal{G}_K(x;\varepsilon/2)$ at each large scale $x$.
   - Combined with the November 2026 CM/totally real ERH theorems, isolates mixed-signature $S_3$-cubic fields purely to split-$\ker(\psi_3)$ primes of $\mathbb{Q}(\sqrt{D_K})$ (for $K_{23} = \mathbb{Q}(\alpha^3-\alpha-1)$, primes $4p = x^2 + 23y^2$) and mixed-signature $D_4$-quartics purely to quadratic Hecke twists over totally real quadratic subfields.

---

## Files

| File | Description |
| --- | --- |
| [`paper.pdf`](paper.pdf) | Compiled 22-page AMS-formatted manuscript |
| [`paper.tex`](paper.tex) | Complete LaTeX source of the manuscript |
| [`references.bib`](references.bib) | BibTeX database (23 cited references) |
| [`verification.py`](verification.py) | Standalone Python 3 verification script (standard library only; ~0.5 s runtime) |
| [`novelty_check.md`](novelty_check.md) | Literature priority audit and attribution record |
| [`proof_audit.md`](proof_audit.md) | Independent 9-point adversarial proof audit |

---

## Building and Reproduction

### Compile the PDF

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
```

### Run Independent Computational Verification

Requires only Python 3 (standard library; zero external packages):

```bash
python3 verification.py
```

The script executes five independent verification suites (all passing in `< 1 s`):
1. **Suite 1 (Theorem 1.1):** Exact group computations for $S_3$ and $D_4$, normality of $N_c$, maximal CM quotients, unitary spectral obstruction on non-CM irreps, and monomial cocycle tests.
2. **Suite 2 (Theorem 1.2):** Exact rational Sylvester signatures (`fractions.Fraction`) for all $10$ rows of Table 2 (including $\mathbb{Q}(\alpha^3-\alpha-1)$, $\mathbb{Q}(2^{1/3})$, $\mathbb{Q}(2^{1/4})$, $\mathbb{Q}(\sqrt{1+\sqrt{2}})$, non-CM sextic $L_{23}$, $\mathbb{Q}(\cos 2\pi/7)$, $\mathbb{Q}(\zeta_5)$), plus explicit Three-Way Complexification Trap checks for $p < 500$.
3. **Suite 3 (Theorem 1.3):** 150 exact $K_{23}$-rational stereographic frames verifying $\mathcal{N}(U) + \tfrac{1}{2}\mathcal{D}_{\mathrm{Had}}(U) \ge \log 2$, explicit $K_{23}$-rational sharpness realization hitting $\tfrac{1}{2}\log 2$ to $< 10^{-5}$, and rational Gram–Schmidt frames driving $\mathcal{D}_{\mathrm{Had}} < 10^{-8}$.
4. **Suite 4 (Theorem 1.4):** Deligne pole-coverage audit, exact $\Gamma_0(2)$ algebraic proof of $(u_0,x_0,y_0) = (3,105,1323)$ and $j(\tau_1) = -3375$, exact Ramanujan–Lucas certification of $Q_0,\dots,Q_{110} \in \mathbb{Z}$ and every row of Table 3, plus independent 55-digit `decimal` $q$-series cross-check of $Q_0,\dots,Q_6$ matching to $1.56 \times 10^{-38}$.
5. **Suite 5 (Theorem 1.5):** Exact quadratic reciprocity $\chi_{-d}(m) = (m/d)$ for primes $d \equiv 7 \pmod 8$, Artin prime-splitting identities $\zeta_{K_{23}} = \zeta L(\cdot, f_{23})$ and $a_{L_{23}}(p) = 6\log p\cdot \mathbf{1}_{4p=x^2+23y^2}$ for all $p \le 500$, exact constant cancellation in $\Delta_{K,d}(x,x_1)$, and exact Stieltjes identity verification.

---

## Disclosure of AI Assistance

This research—including literature review, obstruction discovery, proof construction, exact computational verification (`verification.py`), adversarial auditing (`proof_audit.md`), and manuscript preparation—was conducted in an AI-assisted mathematical research loop. All proofs in `paper.tex` are self-contained and have been independently audited line by line.
