# Independent Adversarial Proof Audit

**Paper:** *CM-Coset Collapse, Signature-Squaring, and Unconditional Zero-Exclusion for Non-CM Number Fields Across the Unresolved Critical Strip*  
**Author:** Ximing Wang  
**Audit date:** December 1, 2026  

This document records a line-by-line adversarial audit of all proofs in [`paper.tex`](paper.tex) against all nine mathematical rigor criteria required for this research program, including subtle mathematical pitfalls caught and eliminated prior to finalization.

---

## 1. Subtle Issues Caught and Resolved Prior to Finalization

1. **Unit-order suppression of $|\mathcal{X}(k,\pm\mathbf{s};Q)|$ over totally real fields $k$ of degree $d \ge 2$ (Theorem 1.3(i)) — CAUGHT & FIXED:**
   - *Bug in early draft:* Initially carried over the rational heuristic $|\mathcal{X}(k,\pm\mathbf{s};Q)| \asymp Q^2$ from $d=1$ ($\QQ$) to totally real $k$ ($d \ge 2$).
   - *Audit discovery:* Because $\mathcal{O}_k^{\times,+} \cong \mathbb{Z}^{d-1}$ is infinite when $d \ge 2$, the multiplicative order of fundamental totally positive units modulo $\mathfrak{q}$ suppresses $|\mathrm{Cl}_k^+(\mathfrak{q})| = h_k^+ \varphi_k(\mathfrak{q})/[\mathcal{O}_k^{\times,+}:\mathcal{O}_k^{\times,+}(\mathfrak{q})]$ well below $\mathrm{N}(\mathfrak{q})$. Exact computation on $k = \mathbb{Q}(\sqrt{2})$ in `verification.py` Suite 5 gives $\sum_{\mathrm{N}(\mathfrak{q})\le Q}|\mathrm{Cl}_k^+(\mathfrak{q})| = 236, 2216, 5936$ at $Q = 100, 500, 1000$, with the ratio to $Q^2$ falling from $0.0236$ to $0.00594$.
   - *Fix:* Replaced the unproved $Q^2$ claim with the rigorously proved lower bound $|\mathcal{X}(k,\pm\mathbf{s};Q)| \ge |\mathcal{K}(k,\mathbf{s};Q)| \asymp_k Q$ (Lemma 4.1(b)), yielding the unconditional $100\%$ zero-free height $|t| \le Q^{\frac{\sigma}{d(1-\sigma)}-\delta}$, and added explicit Remark 4.1 documenting unit-order suppression.

2. **Pole-decay insufficiency of $C_c^\infty$ Halász weights at vertical gap $2L^2 + 1$ (Lemma 3.1) — CAUGHT & FIXED:**
   - *Bug in early draft:* A compactly supported smooth weight $w \in C_c^\infty([\frac{1}{2},2])$ has Mellin transform decaying only like $|u|^{-A} = L^{-2A}$ at $|\gamma_r - \gamma_k| \ge 2L^2 + 1$, which does not beat $N \le e^{A_0 L}$!
   - *Fix:* Replaced $C_c^\infty$ with the analytic exponential weight $w(y) = y e^{-y}$ ($\min_{[1/2,2]} w(y) = 2e^{-2} > \frac{1}{4}$), whose Mellin transform $\Gamma(u+1)$ is holomorphic on $\operatorname{Re} u > -1$ and decays exponentially as $|\Gamma(2 - i(t_r-t_k))| \ll (1+|t_r-t_k|)^{3/2} e^{-\frac{\pi}{2}|t_r-t_k|} \ll e^{-\pi L^2}$, unconditionally crushing $N(T+L^2)^{3/2} \le e^{(A_0+2)L}$.

3. **Parameter optimization and absorption in Theorem 1.2 Type II — CAUGHT & FIXED:**
   - *Bug in early draft:* Choosing $Y^{2\sigma-1} \approx Z^{1/2}$ only yields $R_2 \ll Z^{1/2}$, which is worse than $Z^{2(1-\sigma)}$ for $\sigma > \frac{3}{4}$; additionally, $X = \exp(\frac{C_2}{\sigma-3/4}\frac{L}{\log L})$ could exceed $(QT)^{10}$ if $\sigma \to \frac{3}{4}^+$ too fast!
   - *Fix:* First disposed of $\sigma - \frac{3}{4} \le \frac{C_2}{\log L}$ immediately via the trivial bound $(QT+16)^4 = e^{4L} \le \exp(\frac{4C_2}{\sigma-3/4}\frac{L}{\log L})$, guaranteeing $2 \le X \le QT+16$ in the main regime. Second, chose $Y = Z X^2 \mathcal{E}_2$ (balancing $Y^{2(1-\sigma)}$ with $Z Y^{1-2\sigma}$), which gives $Z^{\frac{3}{2}-2\sigma} X^{3-4\sigma} \mathcal{E}_2^{-(2\sigma-1)} \le \mathcal{E}_2^{-1/2}$ unconditionally for all $\sigma > \frac{3}{4}$ and yields the exact optimal bound $Z^{2(1-\sigma)} \exp(\frac{C_F}{\sigma-3/4}\frac{L}{\log L})$. Also adjusted the AFE truncation shift to $c = \sqrt{(d+10)L}+1$ so the tail $Z^{1/2}e^{-(d+10)L} \ll_F (QT+16)^{-5}$ holds for every degree $d \ge 1$.

4. **Squarefree and coprime-to-$\mathfrak{c}$ ideal removal in Goldmakher–Louvel (Lemma 4.2 & Theorem 1.3(iii)) — CAUGHT & FIXED:**
   - *Bug in early draft:* Removing the squarefree restriction on $\mathfrak{b}$ in Goldmakher–Louvel cannot hold for arbitrary coefficients $\lambda_{\mathfrak{b}}$ (counterexample: $\lambda_{\mathfrak{b}}$ supported on squares!), and factoring $\mathfrak{n} = \mathfrak{n}_0 \mathfrak{r}^2 \mathfrak{b}'$ introduces a $K$-dependent indicator $\mathbf{1}_{(\mathfrak{r},\mathfrak{a}_K)=1}$ because $\chi_K(\mathfrak{r}^2) = 0$ when $\gcd(\mathfrak{r},\mathfrak{a}_K) > 1$. Also, raising a dyadic block $N = X^\theta$ to power $p = \lfloor 1/\theta\rfloor$ or $\lfloor 1/\theta\rfloor+1$ would produce unbounded $p$ if $N$ were allowed down to $N=2$.
   - *Fix:* Exploited the pointwise coefficient bound $|\lambda_{\mathfrak{n}}| \le B$ (valid in both Type I and Type II!) inside Cauchy–Schwarz over $(\mathfrak{n}_0, \mathfrak{r})$ with weights $\mathrm{N}(\mathfrak{n}_0)^{-1/2}\mathrm{N}(\mathfrak{r})^{-1}$, dropping $|\chi_K(\mathfrak{n}_0)\mathbf{1}_{(\mathfrak{r},\mathfrak{a}_K)=1}|^2 \le 1$ *before* summing over $K$! Every sum over $\mathfrak{n}_0 \mid \mathfrak{c}^\infty$ and $\mathfrak{r}$ converges cleanly to $(XM)^\varepsilon(X+M)MB^2\log(2M)$. Set the mollifier cutoff in Theorem 1.3(iii) to $X_0 = X^{\varepsilon/10}$, capping $p \le 10/\varepsilon + 1 = O_\varepsilon(1)$ uniformly. Dropped unverified Huxley-over-number-fields estimates and relied solely on verbatim-verified Goldmakher–Louvel (2013, Theorem 1.1) + Gallagher's Sobolev lemma.

5. **Real-part $\beta_r$-removal on dyadic blocks (Theorems 1.2 & 1.3(iii)) — VERIFIED:**
   - Removed the zero-dependent real part $\beta_r \in [\sigma, 1]$ via the exact Taylor expansion $(\mathrm{N}(\mathfrak{n})/N)^{-(\beta_r-\sigma)} = \sum_{j=0}^\infty \frac{(-(\beta_r-\sigma))^j}{j!}(\log(\mathrm{N}(\mathfrak{n})/N))^j$ on $N < \mathrm{N}(\mathfrak{n}) \le 2N$. Because $\beta_r - \sigma \in [0, \frac{1}{2}]$, Cauchy–Schwarz in $j$ incurs only the absolute constant $e^{1/2} < 2$ with zero logarithmic loss.

6. **Direct continuous-6th-moment Type II bound (Theorem 1.6(ii)) — SIMPLIFIED & HARDENED:**
   - Rather than quoting an internal discrete-point inequality or subharmonicity lemma, applied Hölder's inequality with exponents $(6, 6/5)$ directly to the $v$-integral in Type II, switched order of summation/integration via $t = \gamma_r + v$, used $\sum_r e^{-\frac{\pi}{2}|t-\gamma_r|} < 3$ (from $1$-well-spacing), and invoked Pearce-Crump (`arXiv:2609.39706v2`, Theorem 1.1) directly on both $f$ and $\overline{f}$ to cover $[-T-L^2, T+L^2]$.

7. **Siegel-zero / small-zero exclusion and $(\log D_K)^2$ range in Theorem 1.7(i) — CAUGHT & VERIFIED:**
   - Explicitly invoked the self-dual functional equation $\rho \mapsto 1 - \rho$ on non-exceptional fields ($N_K(\sigma_0, T_1) = 0$) to ensure $\frac{1}{8} < 1-\sigma_0 < \beta < \sigma_0$ for all $|\gamma| \le T_1$, ruling out Siegel zeros and zeros near $s = 0$ so $|\rho| \ge \max(\frac{1}{8}, |\gamma|)$. Stated the uniform $(\log D_K)^2$ factor explicitly for $2 \le x \le D_K^{\frac{12}{d}-\varepsilon}$, yielding $O_{k,\varepsilon}(x^{\frac{3}{4}+\varepsilon})$ for $x \ge (\log D_K)^{4/\varepsilon}$ and $\psi_K(x) = (1+o(1))x$ down to $x \ge (\log D_K)^{8+\delta}$.

---

## 2. Nine-Point Rigor Checklist

### Criterion 1: Quantifiers, Definitions, and Hypotheses
- **Proposition 1.1:** $F$ totally real or CM, $\eta \in \mathcal{H}_F^{\mathrm{ERH}}$ primitive (possibly $\mathbf{1}_F$), $A(\eta,t) = D_F \mathrm{N}(\mathfrak{f}_\eta)(|t|+16)^d \ge 16$ ensures $\log A > 2.77$ and $\log\log A > 1.02 > 0$ everywhere. Compact range $|t| \le 2$ for $\eta = \mathbf{1}_F$ handled explicitly before contour shifting so $|\frac{1}{s-1}+\frac{1}{s}| \le 1$ on $\operatorname{Re} s \ge \frac{1}{2}$.
- **Theorem 1.2:** $Q \ge 1$, $T \ge 2$, $L = \log(QT+16) > 2.89$; CM-coset collapse $(\psi_1\overline{\psi_2})_{\mathrm{prim}} \in \mathcal{H}_F^{\mathrm{ERH}}$ removes all auxiliary base-character dependence from implied constants.
- **Theorem 1.3:** $k$ totally real of degree $d \ge 2$, $\mathbf{s}$ strictly mixed ($m_+ \ge 1, m_- \ge 1$); implied constants in (i)–(ii) depend only on $k$, and in (iii) explicitly on $k, \sigma, \varepsilon$ (tracking $|\Gamma(\frac{1}{2}-\beta_r+iv)| \ll_\sigma e^{-\frac{\pi}{2}|v|}$ and $p \le 10/\varepsilon + 1$).
- **Theorem 1.4 & Corollary 1.5:** $\gcd(q, D_K) = 1$ with $q > 1$ ensures unramified local norms and nontrivial entire $L_K(s, \chi \circ \mathrm{N}_{K/\mathbb{Q}})$; in Corollary 1.5, $d \ge 1$ odd squarefree satisfies $\gcd(d, 256) = 1$.
- **Theorem 1.6:** $f \in S_k(\Gamma_0(N), \xi)$ primitive holomorphic cuspidal newform of arbitrary weight $k \ge 1$, level $N \ge 1$, and nebentypus $\xi$, matching Pearce-Crump's exact hypotheses verbatim.
- **Theorem 1.7:** $\varepsilon \in (0, \frac{1}{8})$ in (i) ensures $1 - \sigma_0 = \frac{1}{4} - \frac{\varepsilon}{2} > \frac{1}{8}$; $\eta \in (0, 1]$ in (ii)(b).

### Criterion 2: Completeness of Every Key Derivation
- **Lemma 2.1 & Proposition 1.1:** Subgroup closure via central complex conjugation; ERH deduction for $\mathcal{H}_F^{\mathrm{ERH}}$ via Artin–Hecke factorization without pole cancellation; explicit Hadamard sign check; exact residue expansion of $\Psi(s)$ at $u = 0, 1-s, \rho-s, \rho_{\mathrm{triv}}-s$; Fubini–Tonelli justification for $\int_{\sigma_0}^\infty$; exact cancellation $e^{-1}-1 = -0.632121 < 0$. Complete.
- **Lemmas 3.1–3.2 & Theorem 1.2:** Exact $\min_{[1/2,2]} ye^{-y} = 2e^{-2} > \frac{1}{4}$; all 3 cases of $S(r,k)$ (diagonal, same-character off-diagonal with $e^{-\pi L^2}$ pole suppression, distinct-character entire shift); AFE tail truncation at $c = \sqrt{(d+10)L}+1$ and separation at $\operatorname{Re} u = 1/L$ via Stirling triangle ratio; trivial-bound reduction for $\sigma - \frac{3}{4} \le C_2/\log L$; Type I Taylor $\beta_r$-removal; Type II absorption via $Y = ZX^2\mathcal{E}_2$. Complete.
- **Lemmas 4.1, 4.3 & Theorem 1.3:** Exact $2$-part conductor divisor $8\mathcal{O}_k$ ($3e_{\mathfrak{p}} \ge 2e_{\mathfrak{p}}+1$); Möbius + Weber lower bound $|\mathcal{K}(k,\mathbf{s};X)| \asymp_k X$; finite-coset decomposition + $(\mathfrak{n}_0,\mathfrak{r})$ Cauchy–Schwarz + Gallagher integration; exact $m$-power Type I optimization on $(\frac{1}{2},\frac{3}{4}]$. Complete.
- **Lemma 5.1, Theorem 1.4 & Corollary 1.5:** Unramified local norm surjectivity $\mathrm{N}(1+\mathfrak{p}^a)=1+p^a\mathbb{Z}_p$; $\binom{m}{k}\le \tau_m(p^k)$; $\operatorname{Ind}_{D_4}^{S_4}(\psi_{\mathrm{swap}})=\rho_3$ and $\operatorname{Ind}_{V_4}^{A_4}(\psi_{V_4})=\rho_3$; exact $\det(\rho_2)=\chi_{-4}$ and $\rho_2 \otimes \chi_{-4} \cong \rho_2$ on $D_4$. Complete.
- **Theorem 1.6:** $Q=1$ pure-RH specialization in (i); Hölder $(6, 6/5)$ + $1$-well-spaced exponential sum $< 3$ + Pearce-Crump on $f,\overline{f}$ + $Y = T^{2/(4\sigma-1)}$ balance in (ii). Complete.
- **Theorem 1.7:** Explicit formula + functional equation in (i); smooth bump $\phi \in C_c^\infty([\frac{1}{2},1])$, Axiom Math ERH on $\zeta_k$, and ramified-prime $O(\log D_K)$ bound in (ii). Complete.

### Criterion 3: External Theorems and All Applicability Conditions
- **Alpöge–Claude (2026):** Invoked for RH and Dirichlet GRH ($F = \mathbb{Q}$ in Proposition 1.1, Theorems 1.4, 1.6, Corollary 1.5). Satisfied.
- **Axiom Math (`2611.01389v1`) & Baiying Liu (`2611.01371v3`):** Invoked strictly for totally real and CM Dedekind zeta functions and $\mathcal{H}_F^{\mathrm{ERH}}$ (Lemma 2.1, Proposition 1.1, Theorems 1.2, 1.3, 1.7). Satisfied.
- **Goldmakher–Louvel (2013, Theorem 1.1 & Definition 1(2)):** Applied strictly to squarefree ideals $\mathfrak{a}, \mathfrak{b} \in I(\mathfrak{c})$ in the Fisher–Friedberg quadratic Hecke family. Satisfied.
- **Pearce-Crump (`arXiv:2609.39706v2`, Theorem 1.1):** Applied to primitive holomorphic cuspidal newforms $f, \overline{f} \in S_k(\Gamma_0(N), \xi^{\pm 1})$ of arbitrary weight $k \ge 1$, level $N \ge 1$, and nebentypus. Verified directly against source text. Satisfied.
- **Deligne (1974), Deligne–Serre (1974), Atkin–Li (1978, Theorem 3.1):** Applied to primitive holomorphic cusp forms ($k \ge 2$ and $k = 1$) and coprime Dirichlet twists $\gcd(q, N) = 1$. Satisfied.
- **Iwaniec–Kowalski (2004, Prop. 5.7, Thms. 5.3, 5.8, 5.13, Lemma 9.2), Montgomery (1971, Lemmas 1.1, 1.7), Neukirch (1999, Ch. V Prop. 1.4, Ch. VI §3):** Standard analytic/algebraic number theory theorems applied verbatim within stated hypotheses. Satisfied.

### Criterion 4: No Unproved Conjectures Assumed
- Verified: Artin's holomorphy conjecture, Langlands functoriality, the Lindelöf hypothesis for non-CM $L$-functions, and non-CM ERH are **never** assumed. In Theorem 1.4(ii), holomorphy of $L(s, \rho_3 \otimes \chi)$ for $A_4$/$S_4$ is proved unconditionally via monomial induction over the cubic resolvent $K_3$.

### Criterion 5: Zero–Pole Cancellation
- Checked in Lemma 2.1(b) (no pole of $\zeta_F$ or $L_F(\cdot,\chi)$ in $\operatorname{Re} s > \frac{1}{2}$ except $s=1$, where $L_F(1,\chi) \neq 0$).
- Checked in Theorem 1.2 zero detection (simple zero of $L_F(\rho+w,\psi)$ at $w=0$ cancels simple pole of $\Gamma(w)$ at $w=0$; $\psi \neq \mathbf{1}_F$ avoids any pole at $s = 1$).
- Checked in Lemma 3.1 Case 3 ($\eta_{r,k} \neq \mathbf{1}_F$ makes $L_F(s, \psi_r\overline{\psi_k})$ entire, zero poles on shift).
- Checked in Theorem 1.7(ii) ($L_k(s,\chi_{K/k})$ entire and nonvanishing at $s=1$; only $-\zeta_k'/\zeta_k$ has residue $+P$ at $s=1$).

### Criterion 6: Infinite-Place Signs, Gamma Factors, and Local Euler Factors
- Checked in Lemma 2.1(c) (exact equivalence of CM/totally real splitting fields with uniform signatures over totally real $k$).
- Checked in Lemma 3.2 (Stirling bounds for both $\Gamma_\mathbb{R}$ and $\Gamma_\mathbb{C}$ with $r_1 + 2r_2 = d$).
- Checked in Lemma 5.1(a) (exact local conductor $q\mathcal{O}_K$ and zero missing Euler factors at primes dividing $q$) and Corollary 1.5 (exact level $256d^2$ and $\det(\rho_2)=\chi_{-4}$ at all primes).

### Criterion 7: Uniformity of Asymptotic Estimates
- Checked in Proposition 1.1 (uniform in $\eta \in \mathcal{H}_F^{\mathrm{ERH}}$ and $t \in \mathbb{R}$, constants depend only on $F$).
- Checked in Theorem 1.2 (constants depend only on $F$, independent of $\mathcal{S}$, $Q$, $T$, and $\sigma$, with explicit $\frac{1}{\sigma - 3/4}$ dependence).
- Checked in Theorem 1.3(iii) (mollifier $X_0 = X^{\varepsilon/10}$ ensures bounded $p \le 10/\varepsilon + 1$; implied constant explicitly tracks $k, \sigma, \varepsilon$).
- Checked in Theorem 1.7(i) (uniform across $2 \le x \le D_K^{\frac{12}{d}-\varepsilon}$ for all non-exceptional $K$).

### Criterion 8: Literature Priority Verification
- Completed and recorded in [`novelty_check.md`](novelty_check.md), explicitly crediting Alpöge–Claude (2026), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371v3`, `2611.00741v1`), Pearce-Crump (`2609.39706v2`), Cossaboom (`2609.27715v1`), Goldmakher–Louvel (2013), Soundararajan (2009), Montgomery (1971), Heath-Brown (1995), and Jutila (1987).

### Criterion 9: Role of Computational Verification
- All theorems and lemmas are proved by complete written mathematics in [`paper.tex`](paper.tex). The standalone pure-Python script [`verification.py`](verification.py) independently cross-verifies all finite-group inductions, signature-squaring algebra, analytic constants, exponent inequalities across dense grids in $(\frac{1}{2}, \theta_G]$, narrow ray-class character sums on $\mathbb{Q}(\sqrt{2})$, and concrete non-CM showcase fields ($K_1, K_2, K_{12}, K_d, K_{23}, K_{283}, K_{2869}$), supplemented by PARI/GP verification of exact field discriminants $-2048, -1792, +14336$, and $-2048d^2$ ($d \le 25$ odd squarefree).
