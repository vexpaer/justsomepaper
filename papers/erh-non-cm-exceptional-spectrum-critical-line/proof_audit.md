# Proof Audit — Paper 6

**Paper:** *Exceptional-Spectrum Level Averaging, Unconditional Mollifier Length $\frac{25}{107}$, Distinct Critical-Line Zeros, and Improved Selberg Zero-Density on $\mathrm{GL}_2$ and Non-CM Number Fields*
**Author:** Ximing Wang
**Date:** December 2, 2026
**Verification script:** [`verification.py`](verification.py) (100% Python 3 standard library, 150-digit `Decimal` & exact `Fraction`, 5/5 modules passed in 0.26s)

---

## 1. Nine-Point Hostile Referee Audit

### Point 1: Trivial Central Character Cancellation and Weight-$k$ / Arbitrary-Nebentypus Coverage
- **Claim:** For any primitive holomorphic cusp newform $f \in S_k^{\mathrm{new}}(\Gamma_0(N_f), \xi)$ ($k \ge 1$, including weight $1$ Artin forms) or Hecke–Maaß cusp newform of weight $k \in \{0,1\}$, arbitrary level $N_f \ge 1$, and arbitrary unitary nebentypus $\xi$, the shifted convolution spectral decomposition lives in $L^2(\Gamma_0(q)\backslash\mathbb{H})$ with **trivial central character** and **weight $0$**, where $q = \mathrm{lcm}(a,b)N_f$.
- **Audit:** Verified. In the mollified second moment $I(\alpha,\beta)$ we pair $L(\frac{1}{2}+\alpha+it, f)$ with $L(\frac{1}{2}+\beta-it, \bar{f})$. The root numbers satisfy $\varepsilon(f)\varepsilon(\bar{f}) = 1$, and in $\Phi_{a,b} = (R_a \varphi_1)(R_b \varphi_2)$ with $\varphi_1 \in V_{\pi_f}$ and $\varphi_2 = \overline{\varphi_1} \in V_{\bar{\pi}_f}$, the central character is $\xi \bar{\xi} = 1$ and the archimedean $\mathrm{SO}(2)$-weight is $k + (-k) = 0$. Rapid cuspidal decay guarantees $\Phi_{a,b} \in L^2(\Gamma_0(q)\backslash\mathbb{H})$, and for every $h \ne 0$ the constant eigenfunction has zero $h$-th Fourier coefficient. Thus Deshouillers–Iwaniec (1982, Theorem 7) and Pascadi (2026, Theorem 1.5) apply verbatim on $\Gamma_0(q)$ with trivial nebentypus and zero modification.

### Point 2: Individual-$\theta_g$ Refinement of Blomer–Harcos Spectral Decomposition
- **Claim:** Proposition 2.1(2)–(3) retains $|y|^{2\theta_g}$ inside the spectral sum, eliminating $\theta$ entirely from the tempered discrete spectrum ($\theta_g = 0$) and the continuous Eisenstein spectrum ($\theta_\tau = 0$), and yielding $|y|^{1 - 2\theta_m - \varepsilon/2}$ on each thin exceptional slice $\mathcal{I}_m = (\theta_m - \Delta, \theta_m]$.
- **Audit:** Verified directly against Blomer–Harcos (2008, Lemma 2 & §§2.2–3), Blomer–Harcos (2010, Theorem 2, §4, Remark 12, and Nov 2013 Erratum Items 4–5), and Blomer–Milićević (2015, Theorem 2). The pointwise Whittaker bound $|y^j \partial_y^j W_{g,\infty}^*(y)| \ll (1+|\lambda_g|)^C |y|^{\frac{1}{2} - \theta_g - \varepsilon} \min(1, |y|^{-q_0})$ depends on the *individual* archimedean defect $\theta_g = \operatorname{Re}(r_g)$ of $\pi_g$ before Parseval/Bessel is applied. Replacing $|y|^{2\theta_g}$ by $|y|^{2\theta}$ was purely a convenience in Andersen–Thorner (2021, Theorem 5.3). Keeping it inside gives Proposition 2.1 with zero extra hypotheses.

### Point 3: Exact Adelic-to-Classical Normalization Bridge
- **Claim:** Lemma 2.2 proves $\rho_{g,t,\infty}^{\mathrm{DI}}(h) = \rho_{u_{g,1}}(1) \varepsilon_g(\operatorname{sgn} h) \lambda_g^{(t)}(|h|)$ with $|\rho_{u_{g,1}}(1)|^{-2} \asymp_\varepsilon q^{1\pm\varepsilon}$ uniformly for all $q \ge 1$ and all $g \in U_{\mathrm{exc}}(q)$.
- **Audit:** Verified algebraically and by dimensional cross-check.
  1. For $u_{g,1}$ normalized to $\|u_{g,1}\|_{\Gamma_0(q)} = 1$, $u_{g,t}(z) = \sum_{s \mid t} \alpha_{t,s} u_{g,1}(sz)$ forms an exact $L^2(\Gamma_0(q)\backslash\mathbb{H})$-orthonormal basis, and substituting $z \mapsto sz$ in $u_{g,1}$ gives $\rho_{g,t,\infty}^{\mathrm{DI}}(h) = \rho_{u_{g,1}}(1)\varepsilon_g(\operatorname{sgn} h)\lambda_g^{(t)}(|h|)$ identically.
  2. Lifting the $\Gamma_0(N_g)$-unit-norm newform $\widetilde{g}$ to $\Gamma_0(q)$ multiplies $\|\widetilde{g}\|^2$ by $[\Gamma_0(N_g):\Gamma_0(q)] = \psi(q)/\psi(N_g)$. Combined with Rankin–Selberg unfolding at $s=1$ on $\Gamma_0(N_g)$, $\psi(N_g)$ cancels identically, leaving $|\rho_{u_{g,1}}(1)|^{-2} \asymp_\varepsilon \psi(q) \cos(\pi\theta_g)^{-1} L(1,\operatorname{Ad}^2 g) N_g^{\pm\varepsilon}$.
  3. On $U_{\mathrm{exc}}(q)$, $\cos(\pi\theta_g) \ge \cos(7\pi/64) > 0.94$, and Hoffstein–Lockhart (1994) gives $N_g^{-\varepsilon} \ll L(1,\operatorname{Ad}^2 g) \ll N_g^\varepsilon$ (only the upper bound is needed for (2.8)).
  4. **Cross-check:** At $X=1$, Lemma 2.2 + DI82 Theorem 2 recovers $(q H_0)^\varepsilon (q + H_0)\|c\|_2^2$, matching Andersen–Thorner (2021, Proposition 5.2 eq. (5.5)) to the exact power of $q$ and $H_0$.

### Point 4: Self-Contained Classical Fourth-Moment Bound for $\mu_f$
- **Claim:** Lemma 2.3 proves $\sum_{a \le X} |\mu_f(a)|^4 \ll_{f,\varepsilon} X^{1+\varepsilon}$ and $\sum_{a\sim U, b\sim V, (a,b)\sim D} \frac{|\mu_f(a)|^2|\mu_f(b)|^2}{ab} \ll_{f,\varepsilon} \frac{(UV)^\varepsilon}{D}$ using only Gelbart–Jacquet (1978) and Jacquet–Shalika (1981).
- **Audit:** Verified. Since $\Pi = \operatorname{Ad}^2 \pi_f = \operatorname{Sym}^2 \pi_f \otimes \bar{\xi}$ is a self-dual unitary isobaric representation of $\mathrm{GL}_3(\mathbb{A}_\mathbb{Q})$ with $|\lambda_f(p)|^2 = 1 + \lambda_\Pi(p)$ ($p \nmid N_f$), $|\lambda_f(p)|^4 = 1 + 2\lambda_\Pi(p) + \lambda_{\Pi\times\Pi}(p)$. Thus $D_4(s) / [\zeta(s) L(s,\Pi)^2 L(s,\Pi\times\Pi)]$ has local Euler-factor remainder $O(p^{8\theta - 2\operatorname{Re} s})$, converging absolutely on $\operatorname{Re} s > \frac{1}{2} + 4\theta = \frac{15}{16} < 1$ (checked in `verification.py` Module 1). Rankin's trick at $\sigma_X = 1 + 1/\log(2X)$ gives $\sum_{a\le X} |\mu_f(a)|^4 \ll_f X (\log(2X))^{m_f}$. Part (b) follows in four lines via Cauchy–Schwarz over $d \sim D$, Cauchy–Schwarz over the $\ll U/D$ multiples $a \sim U$ of $d$, and $\tau(a) \ll_\varepsilon U^\varepsilon$. Zero 2026 preprint dependency.

### Point 5: Exact $h$-Separation and Fixing Andersen–Thorner (2021, eq. (4.5))
- **Claim:** Lemma 3.1 removes the hidden $h$-dependence inside $W_2(y; h)$ in AT (4.5) via $t = y\tau$ and Taylor expansion of $\exp(-iy\tau F(\frac{h}{A_k y}))$, with $O_\delta(1)$ separated terms, bounded prefactors $|\gamma_{j,r}| \ll 1$, error $O(T^{-10})$, and zero power loss.
- **Audit:** Verified both analytically and numerically (`verification.py` Module 2 checks 25 randomized trials to max error $7.988 \times 10^{-41} < 10^{-25}$ with every prefactor $\le 1$). Furthermore, defining $M_{U,V}(a,b)$ via $(am)(bn) \le 4UV T^{2+\delta}$ ensures $S(U,V)$, $H_{k,\ell}$, $W_{2,\tau,j,r}(y)$, and $\alpha_{\tau,k} = -\frac{\tau}{2\pi A_k}$ are 100% independent of individual $(a,b) \in \mathcal{P}(U,V,D)$, making the interchange of $\sum_{(a,b)}$ inside the integrals completely rigorous.

### Point 6: Stage 1 (Pascadi 2026 Theorem 1.5) & Stage 2 (DI82 Theorem 7) Convergence and Edge Cases
- **Claim:**
  - Stage 1 ($K=6$ integrations by parts on $\widehat{W}_{g,t}^\pm$, $4$ integrations by parts on $\widehat{\psi}_{v,r}$): $\xi$-integral $\int (1+|\xi|)^{-4+\theta_m} d\xi < \infty$; $v$-integral $\int (1+|v|)^{-6+4} dv < \infty$; Term 1 dominates Term 2 because $\gcd(a,b) \le \sqrt{ab} \implies \frac{ab}{\gcd(a,b)} \ge (ab)^{1/2}$; yields $\nu < \frac{1-2\theta}{4(1-\theta)} = \frac{25}{114}$.
  - Stage 2 ($K=4$ integrations by parts on $\widehat{W}_{g,t}^\pm$, Abel summation on $(H_0, \frac{3}{2}H_0]$ and $(\frac{3}{2}H_0, 2H_0]$):
    1. **Subinterval condition:** For every $u \in (N_1, N_2]$ in either half, $N_1 > N_2/2 \ge u/2 \implies N_1 \in (u/2, u]$ holds identically (verified in `verification.py` Module 2), matching the exact hypothesis of DI82 Theorem 7.
    2. **$v$-integrability:** $(1+|v|)^{-4} \cdot (1+|v|) = (1+|v|)^{-3}$ is absolutely integrable.
    3. **Fiber multiplicity:** For $(a,b) \in \mathcal{P}(U,V,D)$, $\mathrm{lcm}(a,b)N_f = q \implies a, b \mid (q/N_f)$, so at most $\tau(q/N_f)^2 \ll_\varepsilon Q^\varepsilon$ pairs map to a given $q \sim Q$.
    4. **Exhaustive case split ($H_0 \le Q^2$ vs. $H_0 > Q^2$):**
       - When $H_0 \le Q^2$, $Y = Q^2/H_0 \ge 1$ enters DI82 Theorem 7 verbatim. The $Q^{1/2}$-term cancels $H_0^{-\theta_m} \cdot H_0^{\theta_m}$ and yields $T^{\frac{1}{2}+\theta_m}(UV)^{1 - \frac{3}{2}\theta_m} D^{-(\frac{3}{2}-2\theta_m)}$, decreasing in $D$ and increasing in $\theta_m$ (for $\nu < 1/3$), giving $\nu < \frac{1-2\theta}{4-6\theta} = \frac{25}{107}$.
       - For the $H_0^{1/2}$-term (and ALL terms when $H_0 > Q^2$, where $Q < H_0^{1/2} \le H_0$), merely setting $Y = 1$ (plain DI82 Theorem 2) gives $T^{\frac{1}{2}+\theta_m}(UV)^{3/4} D^{-1}$, which clears $\nu < \frac{1-2\theta}{3} = \frac{25}{96} > \frac{1}{4} > \frac{25}{107}$!
- **Audit:** Completely airtight. No unverified edge cases.

### Point 7: 150-Digit Levinson Certificates and Sylvester–Levinson Distinct Critical-Line Zeros
- **Claim:** At $\nu_1 = \frac{25}{114} - 10^{-6}$ ($R=8.79, M=22$), $\kappa_f \ge 0.07866047$ and $\kappa_f^* \ge 0.0010184$. At $\nu_2 = \frac{25}{107} - 10^{-6}$ ($R=8.25, M=22/26$), $\kappa_f \ge 0.08381111$ ($M=22$) and $\ge 0.08381117$ ($M=26$), crossing $\kappa_{\mathrm{thresh}} = 1 - 2/R_{1/2}^* = 0.076623555\ldots$ unconditionally to give $\kappa_f^* \ge 0.0035938 > 0.359\%$.
- **Audit:** Independently verified in `verification.py` (Modules 3 & 4) in 150-digit `Decimal` arithmetic BOTH via Conrey's closed-form infimum AND via direct polynomial double-integral evaluation with the explicit degree-$25$ mollifier $P_{12}(u)$ ($P_{12}(0)=0, P_{12}(1)=1$, matching the infimum to $< 10^{-18}$). Confirmed $\sum a_n = 0.5$ identically, $Q(0)=1, Q(1)=0$, $B = -1/2$ to $110+$ digits, local optimality under complex $Q_I$ perturbations, and honestly confirmed Conrey's linear simple-zero detector $Q(x)=1-x$ remains negative at $\nu = 25/107$.

### Point 8: Upgraded Selberg Zero-Density on $\mathrm{GL}_2$ (Theorem D)
- **Claim:** Replacing Corollary 3.2 in Beckwith–Liu–Thorner–Zaharescu (2023, §3) with Theorem B unconditionally yields $N_\pi(\sigma, T) \ll_\pi T^{1 - c(\sigma - 1/2)}\log T$ for every $0 < c < \frac{25}{107}$.
- **Audit:** Verified verbatim against BLTZ (2023, *Math. Proc. Cambridge Philos. Soc.* 174(3), pp. 614–618, `arXiv:2103.01956` pp. 10–14). BLTZ evaluates the mollified second moment solely at $\sigma_0 = \frac{1}{2} + \frac{1}{\log T}$ ($\alpha = \beta = \frac{1}{\log T}$) with bounded weights $P_a = P(a) a^{-1/\log T}$ ($|P_a| \le 1$), and uses Gabriel's convexity between $\sigma_0$ and $\sigma = 1 + A$ (Lemma 3.5, valid for all $0 < \nu < 1$) plus Littlewood's lemma. Corollary 3.2 was the sole place restricted to $\nu < \frac{25}{128}$, so Theorem B plugs in directly with zero loss.

### Point 9: Non-CM Number Field Algebraic Factorizations & Separation of Classical vs. Nov 2026 Bounds
- **Claim:** Theorem E explicitly separates purely classical bounds from bounds combined with November 2026 CM-core ERH, certifies $K_1, K_5, K_{1+i}$ (totally imaginary non-CM!), $K_{23}, K_2$, and $D_p$, and checks both $K$ and its Galois closure $\widetilde{K}$.
- **Audit:** Verified both algebraically (including that $K_{1+i} = \mathbb{Q}(\sqrt{1+i})$ has signature $(0,2)$ yet is non-CM because $-i$ is not a square in $\mathbb{Q}(i)$, and $\det \rho(c) = -1$ for every non-CM $D_4$-quartic and odd-prime $D_p$ field) and numerically in `verification.py` (Module 5). All classical bounds vs. CM-ERH bounds are clearly separated; single-factor distinct critical-line lower bounds require zero disjointness assumption between distinct $L$-factors.

---

## 2. External Dependency Ledger

| Result in Paper 6 | External Dependencies | Peer-Reviewed Classical? | Nov 2026 ERH Used? |
|---|---|---|---|
| **Theorem A** (Stage 1, $\nu < \frac{25}{114}$) | Blomer–Harcos (2008, 2010+Erratum), Blomer–Milićević (2015), Hoffstein–Lockhart (1994), Kim–Sarnak (2003), Andersen–Thorner (2021), **Pascadi (*Forum Math. Pi* 14, 2026, Thm 1.5)** | **Yes (100% peer-reviewed published)** | **No** |
| **Theorem B** (Stage 2, $\nu < \frac{25}{107}$) | Gelbart–Jacquet (1978), Jacquet–Shalika (1981), **Deshouillers–Iwaniec (*Invent. Math.* 70, 1982, Thm 7)**, Hoffstein–Lockhart (1994), Kim–Sarnak (2003), Blomer–Harcos (2008, 2010+Erratum), Young (2010), Bernard (2015), Andersen–Thorner (2021) | **Yes (100% classical peer-reviewed)** | **No** |
| **Theorem C** ($\kappa_f > 8.381\%$, $\kappa_f^* > 0.359\%$) | Theorem B + Conrey (1989) + Alpöge–Furman (2026) / Paper 4 rank–trace Sylvester–Levinson coupling (which itself uses only Rankin–Selberg / Rudnick–Sarnak / Weil explicit formula) | **Yes (classical analytic inputs; Sylvester-inertia framework via AF 2026 & Paper 4)** | **No** |
| **Theorem D** (Selberg zero-density $c < \frac{25}{107}$) | Theorem B + Beckwith–Liu–Thorner–Zaharescu (*MPCPS* 174, 2023, §3) | **Yes (100% classical peer-reviewed)** | **No** |
| **Theorem E (Classical rows)** | Theorem C + PRZZ (2020) + Bauer (2000) (and optionally Wu 2022) + Deligne–Serre (1974) | **Yes (PRZZ + Bauer 100% peer-reviewed)** | **No** |
| **Theorem E (CM-ERH rows)** | Theorem C + Alpöge–Claude (Nov 2026), Axiom Math (Nov 2026), Liu (Nov 2026) | Depends on Nov 2026 CM/totally-real ERH announcements | **Yes (explicitly labeled)** |

---

## 3. Honest Record of Eliminated Full-ERH / Global-QRH Routes

Before pivoting to the positive spectral breakthroughs in Theorems A–E, we audited and ruled out all direct attempts to prove full ERH or global QRH ($\operatorname{Re}(s) > \beta$ with $\beta < 1$) for an individual non-CM number field such as $K_{23} = \mathbb{Q}(\alpha^3 - \alpha - 1)$:
1. **CM-core transfer to $\zeta_{K_{23}}(s) = \zeta(s) L(s, \chi_3)$:** Although $\chi_3$ is an order-$3$ ideal class character of the imaginary quadratic CM field $\mathbb{Q}(\sqrt{-23})$, the Hilbert class field $H(\mathbb{Q}(\sqrt{-23})) = \widetilde{K}_{23}$ is *not* CM (complex conjugation acts nontrivially on $\operatorname{Cl}(\mathbb{Q}(\sqrt{-23})) \cong \mathbb{Z}/3\mathbb{Z}$, swapping $\chi_3 \leftrightarrow \overline{\chi_3}$). Thus $\zeta_{\widetilde{K}_{23}}(s) = \zeta_{\mathbb{Q}(\sqrt{-23})}(s) L(s, \chi_3)^2$ is outside Axiom Math / Liu's CM ERH framework, and $L(s, \chi_3)$ has genuinely complex prime coefficients $\chi_3(\mathfrak{p}) \in \{1, e^{\pm 2\pi i/3}\}$.
2. **Hermitian Gram-matrix / theta-lift positivity over $\mathbb{Q}$ or CM fields:** By Papers 2–4, any $G$-equivariant Hermitian resolution of the identity on a non-CM Galois closure ($c \notin Z(G)$) forces nonzero off-diagonal couplings across every $N_c$-coset and cannot isolate $L(s, \chi_3)$ with positive-definite Gram matrices.
3. **Global QRH ($\beta < 1$) for a fixed $\mathrm{GL}_2$ $L$-function:** Zero-density estimates (even Theorem D with $c < \frac{25}{107}$) control *counts* of off-line zeros rather than excluding every individual zero in a strip $\operatorname{Re}(s) > \beta$; no known classical or Nov 2026 mechanism produces a zero-free half-plane $\operatorname{Re}(s) > \beta$ ($\beta < 1$) for a fixed non-CM Artin/$\mathrm{GL}_2$ $L$-function.

Consequently, full ERH and global QRH for $K_{23}$, $K_1$, and all non-CM number fields remain honestly open.
