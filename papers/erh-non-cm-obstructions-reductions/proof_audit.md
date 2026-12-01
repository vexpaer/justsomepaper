# Independent Adversarial Proof Audit

**Paper:** *Linear-Algebraic Obstructions, Hadamard–Inertia Defects, and Two-Cutoff Analytic Reductions for the Extended Riemann Hypothesis over Non-CM Number Fields*  
**Author:** Ximing Wang  
**Audit date:** December 1, 2026  

This document records a line-by-line adversarial audit of all proofs in `paper.tex` against all nine mathematical rigor criteria required for this research program, including subtle bugs and false leads caught and eliminated before finalization.

---

## 1. Subtle Issues Caught and Resolved Prior to Finalization

1. **Disjointness hypothesis in the trace-resolution algebra $A = K \otimes_{\mathbb{Q}} k_0$ (Theorem 1.2(2)) — CAUGHT & FIXED:**
   - *Bug in early draft:* Initially wrote $\sigma \otimes c_{k_0}$ on the compositum $K k_0$ without explicitly guarding against the edge case $k_0 \subset K$ (where $K k_0 = K$ and $\sigma \otimes c_{k_0}$ would not be well-defined unless $\sigma|_{k_0} = c_{k_0}$).
   - *Fix:* Stated Theorem 1.2(2) directly on the tensor algebra $A = K \otimes_{\mathbb{Q}} k_0$ (noting $A \cong K k_0$ whenever $K \cap k_0 = \mathbb{Q}$, as holds in Baiying Liu Proposition 7.1), where $\sigma \otimes c_{k_0}$ is unconditionally well-defined for every number field $K$, every $\sigma \in \operatorname{Aut}(K)$, and every imaginary quadratic field $k_0$.

2. **Full algebraic orthogonality $c_{k_0}(U)^T U = I_n$ with Galois equivariance is strictly impossible (Theorem 1.3(1)) — CAUGHT & PROMOTED:**
   - *Issue in early research exploration:* While testing whether a non-unitary frame could preserve both $\gamma(u_\tau) = u_{\gamma\tau}$ and $c_{k_0}(U)^T U = I_n$, our audit immediately showed this forces $(G_{\mathrm{arch}})_{\sigma,\tau} = \delta_{c_L\sigma,\tau}$, hence $\|u_\tau\|_2^2 = 0$ at every complex embedding $\tau$.
   - *Fix:* Promoted this into Theorem 1.3(1) and relaxed to diagonal algebraic normalization $c_{k_0}(u_\tau)^T u_\tau = 1$ in Theorem 1.3(2), yielding the exact sharp $\frac{1}{2}\log 2$ Fischer–Hadamard trade-off bound.

3. **Archimedean vs. finite-place failure of $i$-complexified rational frames (Theorems 1.2(3) & 1.3(3)) — CAUGHT & SEPARATED:**
   - *Issue in early research exploration:* Complexifying a rational trace-orthogonal basis of $K_{23}$ initially gave $U^T U = I_3$ and $\det(G_{\mathrm{arch}}) = 1$, suggesting a possible workaround to Sylvester inertia.
   - *Audit discovery:* Explicit computation on $K_{23}$ immediately revealed both that $U^T \mathrm{diag}(1,1,-1) U = P(c_L) G_{\mathrm{arch}}$ is dense and that all three placements of $i = \sqrt{-1}$ suffer finite-place sign collapse to $+1$ at odd inert primes (Theorem 1.2(3)), while rational Gram–Schmidt density proves $\inf \mathcal{D}_{\mathrm{Had}}(U) = 0$ (Theorem 1.3(3)).

4. **Over-claimed vanishing of $v_p(Q_m)$ for Maass–Shimura derivatives of $f_{23}$ (Theorem 1.4(3)) — CAUGHT & SHARPENED:**
   - *Bug in early audit ($m \le 18$):* Initially observed $v_5(R_{18}) = v_{13}(R_{18}) = v_{17}(R_{18}) = v_{19}(R_{18}) = 0$ numerically in PARI/GP and hypothesized that $v_p(Q_m)$ had no asymptotic growth at supersingular primes.
   - *Major upgrade & fix:* Discovered the exact $\Gamma_0(2)$ algebraic proof of $(u_0, x_0, y_0) = (3, 105, 1323)$ and the exact rational Ramanujan–Lucas recurrence for $Q_m \in \mathbb{Q}$, allowing instant exact computation through $m = 110$. This revealed that $v_p(Q_m)$ is *not* identically zero past $p^2$; rather, its lower envelope grows as the quadratic supersingular Frobenius rate $2\sum_{j \ge 1}\lfloor m/p^{2j}\rfloor \sim \frac{2m}{p^2 - 1}$ (achieved sharply at $m = 8, 80, 107$ for $p=3$ and $m = 24, 49, 73, 79$ for $p=5$), which still fails linear $m/p$ divisibility because $\sum_p \frac{2\log p}{p^2-1} < \infty$ converges! Also caught and corrected estimated digit counts and $m = 79, 80, 107$ entries in Table 3 via explicit cell-by-cell assertions in `verification.py`.

5. **Perfect-square prime powers in Heath-Brown's quadratic large sieve & real zeros in Landau's Mellin criterion (Theorem 1.5) — CAUGHT & VERIFIED:**
   - *Audit point A:* In $S_{K,d}(Y) - S_{K,d}(x)$, prime powers $m = p^{2k}$ are squares where $(m/d) = +1$ does not oscillate, and Heath-Brown's Theorem 1 requires odd squarefree indices. *Resolution:* Separated $m = 2$ and all prime powers $m = p^k$ ($k \ge 2$) deterministically first (contributing $O_K(x^{-1/2}\log x)$), leaving strictly odd primes $p$ (odd and squarefree), and switched from Heath-Brown to the classical multiplicative large sieve on $x^2 \le M_j < Y$ to avoid an exponential $(x Y)^\varepsilon = e^{\varepsilon(\log x)^3}$ loss.
   - *Audit point B:* In Landau's theorem on $F(s) = \int_{u_0}^\infty (3u^{-1/2+\varepsilon} - R_K(u))u^{-s}\,du$, verified that a hypothetical real zero $\beta \in (1/2+\varepsilon, 1)$ of $\zeta_K(s)$ contributes residue $-m_\beta/(\beta(1-\beta)) < 0$ to $-M_K(s)$, forcing $F(s) \to -\infty$ as $s \to \beta^+$ and contradicting $F(s) \ge 0$ for all real $s > \beta$.
   - *Audit point C:* Verified that Euler factors at $\mathfrak{p} \mid d$ match $1 = (1 - \chi_{-d}(N(\mathfrak{p}))N(\mathfrak{p})^{-s})^{-1}$ because $d \nmid D_K$ makes $K_{\mathfrak{p}}/\mathbb{Q}_d$ unramified, so local norms on units are surjective and $\chi_{-d} \circ N_{K/\mathbb{Q}}$ is ramified at every $\mathfrak{p} \mid d$.

---

## 2. Nine-Point Rigor Checklist

### Criterion 1: Quantifiers, Definitions, and Hypotheses
- **Theorem 1.1:** $M \subset \mathbb{C}$ finite Galois over $\mathbb{Q}$ containing imaginary quadratic $k_0$; $G_0 \in \mathrm{GL}_r(k_0)$ positive-definite Hermitian (in (1)) or $G_0 = \mathrm{diag}(d_1,\dots,d_r)$ with $d_j \in \mathbb{Q}_{>0}$ (in (2)); invertible $G_0$ guarantees $U$ has full column rank $r$, justifying left-cancellation of $U$.
- **Theorem 1.2:** Arbitrary number field $K$, $\sigma \in \operatorname{Aut}(K)$ with $\sigma^2 = \mathrm{id}$, $\beta \in (K^{\langle\sigma\rangle})^\times$; in (2), $A = K \otimes_{\mathbb{Q}} k_0$ avoids any disjointness ambiguity; in (3), all three mutually exclusive and exhaustive placements of $i = \sqrt{-1}$ ($i \in E_0\setminus k_0$, external constant $i \notin k_0$, $i \in k_0$) are checked.
- **Theorem 1.3:** $r_2(K) \ge 1$, $L \cap k_0 = \mathbb{Q}$ so $\operatorname{Gal}(M/k_0) \cong \operatorname{Gal}(L/\mathbb{Q})$ and $c = c_L c_{k_0}$; linear independence of columns ensures $G_{\mathrm{arch}} > 0$ so Fischer's inequality applies and $\det(B_\tau) > 0$.
- **Theorem 1.4:** $\rho$ irreducible Artin representation with splitting field $L_\rho$ (so $\rho$ is faithful on $\operatorname{Gal}(L_\rho/\mathbb{Q})$); in (3), $f_{23}(\tau_0) \neq 0$ and $W_{\mathrm{can}} > 0$ proved explicitly.
- **Theorem 1.5:** $16 \mid q_0$ guarantees $q_0/2 - 1 \equiv 7 \pmod 8$; $\operatorname{rad}(D_K) \mid q_0$ guarantees $d \nmid D_K$; $\eta \in (0,1/4)$ guarantees $x^{1-\eta} = o(x/\log x)$.

### Criterion 2: Completeness of Every Key Derivation
- **Lemma 2.1 & Theorem 1.1:** Normality of $N_c$ verified by explicit commutator identities $c[c,\gamma]c = [c,\gamma]^{-1}$ and $h[c,\gamma]h^{-1} = [c,h]^{-1}[c,h\gamma]$; maximal CM property verified using Galois closure of subfields; spectral intersection $S^1 \cap \mathbb{R}_{>0} = \{1\}$ applied to positive-definite Hermitian matrix $(\widetilde{P}(\gamma)\widetilde{P}(\gamma)^*)^{-1}$ (diagonalizable with positive real eigenvalues) equal to a finite-order matrix (eigenvalues on $S^1$). Monomial factorization uniqueness checked in $\mathrm{GL}_r(M)_{\mathrm{diag}} \rtimes S_r$. Complete.
- **Theorem 1.2:** Orthogonal decomposition over $\Sigma_\infty(K_+)$ covers all 3 infinite place types (real ramified, real split, complex) with exact signatures $(2,0)/(0,2)$, $(1,1)$, $(2,2)$ and exact degree identity $2r_{1,\mathrm{ram}} + 2r_{1,\mathrm{split}} + 4r_2(K_+) = r_1(K) + 2r_2(K) = n$. Complete.
- **Theorem 1.3:** Fischer's inequality on the partition into $r_1$ singleton blocks and $r_2$ conjugate-pair $2\times 2$ blocks; AM–GM on $t^2/(t-1) = (t-1) + 2 + (t-1)^{-1} \ge 4$ with strict equality at $t = 2$; stereographic approximation on $S^n$ with exact denominator $2 \neq 0$ at $t^\infty$; rational Gram–Schmidt continuity near the ideal unitary trace-orthogonal basis $\{e_j^\infty\}$. Complete.
- **Theorem 1.4:** Deligne pole coverage of $\mathbb{Z} = \mathbb{Z}_{\le 0} \cup \mathbb{Z}_{\ge 1}$; Legendre duplication formula in (1.3); self-contained $\Gamma_0(2)$ dimension-2 proof of $F_2^2 = \frac{1}{5}E_4(z) + \frac{4}{5}E_4(2z)$ and $F_2^3 = -\frac{1}{7}E_6(z) + \frac{8}{7}E_6(2z)$, exact evaluation at $z_0 = \tau_1/2$, positivity bound $E_2^*(\tau_1) > 0.26 > 0$, Ramanujan derivation on $(E_2^*, E_4, E_6)$, weighted Leibniz rule for $\delta$, and exact $\mathrm{SL}_2(\mathbb{Z})$ matrix $A = \bigl(\begin{smallmatrix}-5 & -2 \\ -2 & -1\end{smallmatrix}\bigr)$ mapping $\tau_0 \mapsto \tau_1$. Complete.
- **Theorem 1.5:** Reciprocity $\chi_{-d}(m) = (m/d)$ for all $m \ge 1$; local unit-norm surjectivity at $\mathfrak{p} \mid d$; exact Stieltjes integral identities with boundary-term cancellation; Stark biquadratic Siegel-zero exclusion ($E = K(\sqrt{-d_1},\sqrt{-d_2})$); Perron threshold $\log t \ge C_0(\log x)^2 \ll (\log x)^3 = \log Y(x)$; deterministic prime-power bound; Heath-Brown + multiplicative large sieve + Cauchy–Schwarz + Chebyshev; integer-to-real continuity $|R_K(u) - R_K(\lfloor u \rfloor)| \ll_K 1/x$; Landau Mellin transform cancellation at $s=1$ and real-zero residue contradiction; $S_3$ and $D_4$ specializations. Complete.

### Criterion 3: External Theorems and All Applicability Conditions
- **Fischer (1908) / Horn–Johnson Thm. 7.8.5:** Applied to strictly positive-definite Hermitian matrix $G_{\mathrm{arch}} = c(U)^T U$. Satisfied.
- **Stark (1974, Lemma 8) & Lagarias–Odlyzko (1977, Thm. 1.3):** Applied to $E = K(\sqrt{-d_1},\sqrt{-d_2})$ and $K_d = K(\sqrt{-d})$ of fixed degrees $4n, 2n$ and discriminants $|D_K|^4 (d_1 d_2)^{2n}, |D_K|^2 d^n$. Satisfied.
- **Heath-Brown (1995, Thm. 1):** Applied strictly to odd squarefree moduli $d \in \mathcal{P}_x \subset [x/2, x]$ and odd squarefree summation variables $p$ (odd primes). Satisfied.
- **Multiplicative Large Sieve (Iwaniec–Kowalski Thm. 7.13 / Montgomery–Vaughan Thm. 9.7):** Applied to distinct primitive Dirichlet characters $\chi_{-d}$ of moduli $d \le x$. Satisfied.
- **Landau (1905):** Applied to the nonnegative continuous-except-jumps (piecewise smooth) function $f(u) = 3u^{-1/2+\varepsilon} - R_K(u) \ge 0$ on $[u_0, \infty)$. Satisfied.
- **Axiom Math (2026) & Baiying Liu (2026):** Invoked *only* in Theorem 1.5(3) and strictly for CM/totally real subfields $F_0 = \mathbb{Q}(\sqrt{D_K})$ and totally real $k$. Satisfied.

### Criterion 4: No Unproved Conjectures Assumed
- Verified: Artin's holomorphy conjecture, Langlands functoriality, GRH, and ERH are never assumed in any unconditional proof. In Theorem 1.5(2), inequality (1.10) is an explicit conditional hypothesis; in Theorem 1.5(3), the November 2026 CM/totally real ERH theorems are explicitly cited.

### Criterion 5: Zero–Pole Cancellation
- Verified in Lemma 6.1(b): $L_{K,d}(s) = \zeta_{K_d}(s)/\zeta_K(s)$ is entire and nonzero at $s = 1$ since $K_d/K$ is a nontrivial quadratic abelian extension.
- Verified in Theorem 1.5(2): The pole at $s = 1$ in $M_K(s)$ cancels cleanly because $-\zeta_K'(s)/\zeta_K(s) - \frac{1}{s-1} + (s-1) + \gamma_K s = O(s-1)$, and $\zeta_K(s)$ has no poles in $\{\operatorname{Re} s > 1/2\} \setminus \{1\}$.

### Criterion 6: Infinite-Place Signs, Gamma Factors, and Local Euler Factors
- Checked in Theorem 1.2(1) across all real ramified, real split, and complex places.
- Checked in Theorem 1.4(1)–(2) for $\Gamma_\rho(s) = \Gamma_\mathbb{R}(s)^{a_\rho}\Gamma_\mathbb{R}(s+1)^{b_\rho}$ and Legendre duplication $\Gamma_\mathbb{R}(s)\Gamma_\mathbb{R}(s+1) = 2(2\pi)^{-s}\Gamma(s)$.
- Checked in Lemma 6.1(c) at all ramified primes $p \mid D_K$ and at $p = d$ via local norm surjectivity.

### Criterion 7: Uniformity of Asymptotic Estimates
- Checked in Lemma 6.3: All implied constants depend only on $K$ (since $[K_d:\mathbb{Q}] = 2n$ is fixed and $|D_{K_d}| = |D_K|^2 d^n \ll_K x^n$), and $\log Y(x) = (\log x)^3 \ge C_0(K)(\log x)^2$ holds uniformly for all large $x$, ensuring uniform subexponential decay of $|S_{K,d}(y)|$ for all $y \ge Y(x)$ and all $d \in \mathcal{P}_x \setminus \{d_{\mathrm{exc}}\}$.
- Checked in Theorem 1.5(1): Switch from Heath-Brown ($M_j < x^2$) to multiplicative large sieve ($x^2 \le M_j < Y$) guarantees every dyadic block has $L^2$-sum bounded by $O_{K,\varepsilon}(x^{3\varepsilon}\log x + (\log x)^3)$, so multiplying by $J+1 \ll (\log x)^3$ still stays $O_{K,\varepsilon}(x^{4\varepsilon}) = O_{K,\eta}(x^\eta)$.

### Criterion 8: Literature Priority Verification
- Completed and recorded in [`novelty_check.md`](novelty_check.md), with explicit credit to Axiom Math §6.4 and Baiying Liu `2611.01371v3`.

### Criterion 9: Role of Computational Verification
- All general theorems (Theorems 1.1, 1.2, 1.3, 1.4(1)–(2), 1.4(3) rationality and recurrence, and 1.5) are proved by complete written mathematics. In Theorem 1.4(3), the exact integer values $Q_0,\dots,Q_{110} \in \mathbb{Z}$ and every entry of Table 3 are certified by exact rational arithmetic (`fractions.Fraction`) in `verification.py`, independently cross-checked by 55-digit pure-Python `decimal` $q$-series evaluation (agreeing to $1.56 \times 10^{-38}$) and 150-digit PARI/GP evaluation (agreeing to $< 10^{-114}$).
