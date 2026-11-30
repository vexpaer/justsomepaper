# Independent Adversarial Proof Audit

**Paper:** *Off-Line Artin Holomorphy, CM-Core Meromorphic Rigidity, and a Characteristic Trichotomy for Dedekind Zero Multiplicities in $\mathrm{PSL}_2(\mathbb{F}_q)$*  
**Author:** Ximing Wang  
**Audit date:** November 30, 2026  

This document records a line-by-line adversarial audit of all proofs in `paper.tex` against all nine mathematical rigor criteria required for this research program, together with subtle errors discovered and fixed during drafting.

---

## 1. Subtle Issues Caught and Resolved Prior to Finalization

1. **False claim of $\|\Theta\|_G^2 \le \Theta(1)^2 - 1$ on $\mathcal{C}_{\mathrm{cyc}}^+(G,N)$ (CAUGHT & FIXED):**
   - *Bug in early draft:* Initially claimed $\|\Theta\|_G^2 \le \Theta(1)^2 - 1$ holds for every nonzero $\Theta \in \mathcal{C}_{\mathrm{cyc}}^+(G,N)$ by trying to deduce $\psi = \Theta/\Theta(1) \in \widehat{G}$ from cyclic restrictions alone.
   - *Counterexample found during audit:* On $G = A_5 \times A_5 \times \mathrm{SL}_2(\mathbb{F}_8)$ (which is perfect and has no elements of order $4$), the parity-indicator class function $\psi(g_1,g_2,g_3) \in \{\pm 1\}$ (+1 iff all three coordinate orders are odd or all three are even) satisfies $\psi|_{\langle g \rangle} \in \widehat{\langle g \rangle}$ for every $g \in G$ and $\langle \psi, \mathbf{1}_G \rangle_G = (64 - 64)/128 = 0$, so clearing denominators gives $\Theta = k\psi \in \mathcal{C}_{\mathrm{cyc}}^+(G,G) \setminus \{0\}$ with $\|\Theta\|_G^2 = \Theta(1)^2$!
   - *Fix:* Restricted the strict bound $\|\Theta\|_G^2 \le \Theta(1)^2 - 1$ to $\mathcal{C}_{\mathrm{mon}}^+(G,N) \setminus \{0\}$, where nilpotent Brauer elementary subgroups $E = C \times P$ are $M$-groups (Isaacs, Cor. 6.14), forcing $\psi|_E \in \widehat{E} \subset R(E)$ and hence $\psi \in R(G)$ by Brauer's Characterization of Characters (Isaacs, Thm. 8.4). Promoted the $A_5 \times A_5 \times \mathrm{SL}_2(\mathbb{F}_8)$ construction into Theorem 1.3(a) as a sharp structural separation between $\mathcal{C}_{\mathrm{cyc}}^+$ and $\mathcal{C}_{\mathrm{mon}}^+$.

2. **Sign of $\tau \in R(G/N)$ in Farkas Duality (CAUGHT & FIXED):**
   - *Bug in early draft:* Stated $\tau \in R^+(G/N)$ for general $N \trianglelefteq G$.
   - *Fix:* When $G/N$ is not an $M$-group (possible for $N = D_c$), Farkas duality yields a **signed** virtual character $\tau \in R(G/N)$. Since CM Artin $L$-functions are both holomorphic and **nonvanishing** on $\Omega_{\mathrm{off}}$ (Theorem 1.1(a)), $L(s,\tau)^{-1}$ is still unconditionally holomorphic on $\Omega_{\mathrm{off}}$ regardless of the signs of constituents of $\tau$. When $G/N$ is an $M$-group (in particular $N = [G,G]$), negative constituents of $\tau$ can be moved to the right-hand side so $\tau \in R^+(G/N)$.

3. **Hypothesis $N \le [G,G]$ for $\mathcal{C}_{\mathrm{prop}}^+ \subseteq \mathcal{C}_{\mathrm{mon}}^+$ (CAUGHT & FIXED):**
   - *Observation:* A linear character $\lambda \in \widehat{G}$ (the subgroup $M = G$ in $\mathcal{C}_{\mathrm{mon}}^+$) is not checked by proper subgroups $H \lneq G$ in $\mathcal{C}_{\mathrm{prop}}^+$, so $\mathcal{C}_{\mathrm{prop}}^+(G,N) \subseteq \mathcal{C}_{\mathrm{mon}}^+(G,N)$ requires $\widehat{G} \subseteq \operatorname{Irr}(G/N)$, i.e., $N \le [G,G]$.
   - *Fix:* Explicitly included $N \le [G,G]$ as a standing hypothesis throughout Theorems 1.2 and 1.3 (automatically satisfied for both $N = [G,G]$ and $N = D_c = [G,c]$).

4. **$S_6$ Outer Automorphism Pairing on $\mathrm{PGL}_2(\mathbb{F}_5)$ (CAUGHT & FIXED):**
   - *Verification:* Computational audit in `verification.py` verified that the outer automorphism of $S_6$ maps $\chi_{(5,1)} \mapsto \chi_{(2^3)}$ and $\chi_{(2,1^4)} \mapsto \chi_{(3,3)}$, so $\operatorname{Ind}_{\mathrm{PGL}_2(\mathbb{F}_5)}^{S_6}(\mathbf{1}) = \mathbf{1} \oplus \chi_{(2^3)}$ and $\operatorname{Ind}_{\mathrm{PGL}_2(\mathbb{F}_5)}^{S_6}(\mathrm{sgn}) = \mathrm{sgn} \oplus \chi_{(3,3)}$ (preventing a sign swap).

---

## 2. Nine-Point Rigor Checklist

### Criterion 1: Quantifiers, Definitions, and Hypotheses
- **Theorem 1.1:** $K \subset \mathbb{C}$ arbitrary number field; $K_0 \subsetneq K$ proper extension in (b)(ii); $F$ arbitrary number field and $\psi$ finite-order Hecke character with splitting field $F_\psi$ in (b)(iii). Checked edge case $K = K^{\mathrm{CM}}$ ($Q_K \equiv 1$, trivially holomorphic).
- **Theorem 1.2:** $N \trianglelefteq G$ with $N \le [G,G]$; $\rho \ne \mathbf{1}_G$ explicitly required for holomorphy at $s = 1$ (since $L(s,\mathbf{1}_G) = \zeta(s)$ has a pole at $s=1$). For $S_5 \times H$, $L^{A_5 \times \{1\}} = L^{A_5 \times H} \cdot L^{S_5}$ is a compositum of a quadratic field (always totally real or CM) and a totally real or CM field, hence is totally real or CM by Lemma 2.2.
- **Theorem 1.3:** $1 \ne N \trianglelefteq G$ with $N \le [G,G]$ guarantees $\operatorname{Irr}(G \mid N) \ne \emptyset$ and $\mathcal{C}_\bullet^+(G,N) \setminus \{0\} \ne \emptyset$ (contains $\chi \in \operatorname{Irr}(G \mid N)$), so all minima are well-defined finite positive integers.
- **Theorems 1.4 & 1.5:** Prime powers $q = p^f \ge 4$ cover all non-abelian simple $\mathrm{PSL}_2(\mathbb{F}_q)$ (since $q = 2, 3$ give solvable $S_3, A_4$). All four branches of $\Theta_q$ for $p \ge 5, q \ge 11$ are checked to be exhaustive and mutually exclusive: $q = 11$; $q \equiv 1 \pmod 8, q \ge 17$; $q \equiv 5 \pmod 8, q \ge 13$; $q \equiv 3 \pmod 4, q \ge 19$ (since $q = 15$ is not a prime power, the only $q \equiv 3 \pmod 4$ in $[11, 18]$ is $q = 11$).

### Criterion 2: Completeness of Every Key Derivation
- **Lemma 2.1 (holomorphy outside open strip):** Uses Euler product ($\operatorname{Re} s > 1$), Brauer induction + Hecke/Artin nonvanishing on $\operatorname{Re} s = 1$ with pole order $-\langle \rho, \mathbf{1}_G \rangle = 0$ at $s = 1$, and functional equation for $\operatorname{Re} s \le 0$ (where $\Gamma_\mathbb{R}(1-s), \Gamma_\mathbb{R}(2-s), L_F(1-s,\bar{\rho})$ are holomorphic and $1/\Gamma_\mathbb{R}(s), 1/\Gamma_\mathbb{R}(s+1)$ are entire). Complete.
- **Lemma 2.2 (CM-core):** Checked commutator identity $x[g,c]x^{-1} = [xg,c][x,c]^{-1}$ and Galois-closure compositum stability of totally real/CM fields. Complete.
- **Theorem 1.1(b) (Meromorphic Rigidity):** Verified:
  - Support of $-\frac{d}{ds}\log(c b^s)$ is $n=1$ only; support of $-\frac{d}{ds}\log R_q(q^{-s})$ is $n=1$ and powers of $q \in S_0$.
  - For $p \notin S$, equating coefficients of $p^{-s}$ in the absolutely convergent ordinary Dirichlet series holds by uniqueness of Dirichlet series.
  - $\Phi_C(s)$ extends meromorphically to $\{\operatorname{Re} s > 1/2\}$ (ramified local factors at $p \in S$ have eigenvalues on the unit circle, so their log-derivatives have poles only on $\operatorname{Re} s = 0$, and $p^k$ ($k \ge 2$) converges absolutely on $\operatorname{Re} s > 1/2$).
  - Analytic continuation of $\sum_{j \in J} \gamma_j(C)\Phi_C(s+b_j) = 0$ to $\mathcal{U} = \{\operatorname{Re} s > \frac{1}{2} - \sigma_{\min}\} \ni 1 - b_k$ by the identity principle isolates the simple pole at $s = 1 - b_k$ with residue $\gamma_k(C)|C|/|\widetilde{G}| \ne 0$.
  - Fiber-counting inequality in (ii) requires $k = [H_0 : H] \ge 2$ (holds since $K_0 \subsetneq K$). Complete.
- **Theorem 1.2 (Monomial Cone & $S_5, A_5, S_6, \mathrm{SL}_2(\mathbb{F}_{2^f})$):**
  - Every character value of $\operatorname{Ind}_{F_{20}}^{S_5}(\lambda_k)$ checked by hand AND in `verification.py`.
  - All $7$ generators of the $A_5$ monomial monoid checked against Booker (2006, Prop. 2.3) AND independently recomputed in `verification.py`.
  - All $150$ monomial characters of $S_6$ enumerated from scratch by BFS subgroup closure in `verification.py`.
  - Dihedral cuspidal sum for $\mathrm{SL}_2(\mathbb{F}_{2^f})$: $\sum_{\ell=1}^{q} (\theta_j^\ell + \theta_j^{-\ell}) = -2$ since $\theta_j$ is a nontrivial $(q+1)$-st root of unity; thus $\langle \operatorname{Ind}_{D_{q+1}}^G(\mathrm{sgn}), S_j \rangle = ((q-1) + 2 + (q+1))/(2q+2) = 1$, and $0$ on $\mathbf{1}, \mathrm{St}, R_i$. Verified directly for $q = 4, 8, 16, 32, 64$.
- **Theorem 1.3 (Hierarchy & $L^2$-bound):**
  - Brauer elementary subgroup proof checked: $m_\eta \in \mathbb{Z}_{\ge 0}$, $\eta(1) \ge 1$, $\sum m_\eta^2 = (\sum m_\eta \eta(1))^2$ forces a unique $\eta_0$ with $\eta_0(1) = 1$ and $m_{\eta_0} = k$.
  - $A_5 \times A_5 \times \mathrm{SL}_2(\mathbb{F}_8)$ check: element orders in $A_5$ are $\{1,2,3,5\}$ (15/60 even); in $\mathrm{SL}_2(\mathbb{F}_8)$ orders are $\{1,2,3,7,9\}$ (63/504 = 1/8 even; indeed $q^2 - 1 = 63$, $q-1=7$, $q+1=9$, all odd except involutions!). Inner product numerator: $3\cdot 3\cdot 7 - 2(1\cdot 3\cdot 7) - 3\cdot 3\cdot 1 - 1\cdot 1\cdot 7 - 2(1\cdot 3\cdot 1) + 1 = 63 - 42 - 9 - 7 - 6 + 1 = 0$. Exact!
  - Perfect normal subgroup restriction: $\langle \Theta|_N, \mathbf{1}_N \rangle_N = \langle \Theta, \operatorname{Ind}_N^G \mathbf{1}_N \rangle_G = \langle \Theta, \mathrm{reg}_{G/N} \rangle_G = 0$, and $(\Theta|_N)(1) = \Theta(1) \ge 2 > 0$. Complete.
- **Theorem 1.4 ($\mathrm{PSL}_2(\mathbb{F}_q)$ Classification):**
  - Part (a): Verified $\Phi_q = R_1 - S_1$ exists for all $q = 2^f \ge 4$ and all odd $q \ge 7$, and restricts to $2\cdot\mathbf{1}$, $\eta_1 + \eta_1^{-1}$, $\theta_1 + \theta_1^{-1}$ on $\langle u \rangle$, $T_s$, $T_{ns}$ respectively (including at the involution in $T_s$ or $T_{ns}$). For $q = 5$, $\mathrm{PSL}_2(\mathbb{F}_5) \cong \mathrm{SL}_2(\mathbb{F}_4)$.
  - Part (b): Uses only $B$ and $D_{q+1}$ (identity (3.1)). Complete.
  - Part (c): Lemma 5.1 identities checked on all five irreducible families ($\mathrm{St}, R_i, S_j, P_\pm, S_\pm$). Step 1 ($\alpha = 0$): $\alpha \ge 1/2 \implies \Theta(1) = \alpha(q-1) + (\alpha+\beta) \ge (q-1)/2$; $\alpha \le -1/2 \implies \beta = \Theta(1) - \alpha q \ge \Theta(1) + q/2 > \Theta(1)$, contradicting $|\beta| \le \Theta(1)$. Step 2 ($\Theta(u_\pm) = \Theta(1)$): $|\Theta(u_\pm)| \le \Theta(1)$ and average equals $\Theta(1)$ forces equality; subtracting gives $a_{P_+} = a_{P_-}$ or $a_{S_+} = a_{S_-}$. Step 3: $0 \le a_{\mathrm{St}}$ and $0 \le -a_{\mathrm{St}}$ force $a_{\mathrm{St}} = 0$, then $\pm \frac{1}{2}\Theta(\mathrm{inv}) \ge 0$ forces $\Theta(\mathrm{inv}) = 0$. Step 4: mod $4$ congruence verified in both $q \equiv 1 \pmod 4$ and $q \equiv 3 \pmod 4$.
  - Part (d) ($p = 3$): Checked $H = \mathrm{PSL}_2(\mathbb{F}_3) \cong A_4$ embeds in $\mathrm{PSL}_2(\mathbb{F}_{3^f})$ with all $8$ order-$3$ elements unipotent (order $3 = p$!) and all $3$ involutions in $\mathrm{inv}$. For $f$ even ($q = 3^f \equiv 1 \pmod 4$), checked the boundary case $\Theta(1) = (q-1)/2$: $\alpha \ge 1 \implies \Theta(1) \ge q - 1 > (q-1)/2$; $\alpha = 0 \implies$ same $A_4$ contradiction; $\alpha = 1/2 \implies \beta = -1/2 \implies \alpha - \beta = 1 = a_{\mathrm{St}} + 2\sum a_{S_j} \implies a_{\mathrm{St}} \ge 1$ odd, while $2\alpha - a_{\mathrm{St}} = 1 - a_{\mathrm{St}} \ge 0 \implies a_{\mathrm{St}} = 1, \sum a_{S_j} = 0$, contradicting $\frac{1}{2} = \alpha = a_{\mathrm{St}} + \sum a_{R_i} + \frac{a_{P_+}+a_{P_-}}{2} \ge 1$. Complete!
  - Part (e)(iii) ($q = p^f, p \ge 5, f \ge 2$): Checked that $\alpha = 0$ forces $\Theta(u_\pm) = \Theta(1)$ and $\Theta(\mathrm{inv}) = 0$ without needing $\Theta(1) < (q-1)/2$. Then $\ker(\Theta|_H)$ for $H = \mathrm{PSL}_2(\mathbb{F}_p) \lneq G_q$ is a normal subgroup of the simple group $H$ containing nontrivial unipotent elements, hence equals $H$, giving $\Theta(\mathrm{inv}) = \Theta(1) > 0$, contradiction. Boundary $\Theta(1) = (q-1)/2$ for $q \equiv 1 \pmod 4$ ruled out identically to Part (d). Complete!
- **Theorem 1.5 ($\Theta_q$ Family across Dickson Subgroups):**
  - Distinctness & existence of all constituent irreducibles verified in all four branches ($q = 11$; $q \equiv 1 \pmod 8, q \ge 17$; $q \equiv 5 \pmod 8, q \ge 13$; $q \equiv 3 \pmod 4, q \ge 19$).
  - Checked $B$, $D_{m_s}$, $D_{m_{ns}}$, $A_4$, $S_4$ ($q \equiv \pm 1 \pmod 8$), $A_5$ ($p \ne 5, q \equiv \pm 1 \pmod 5$).
  - Checked subfield subgroups $H = \mathrm{PSL}_2(\mathbb{F}_{q_0})$ and $H' = \mathrm{PGL}_2(\mathbb{F}_{q_0})$ (including $q_0 = 5$ when $p = 5$!). Verified element count of $H'$ ($q_0^2 + q_0^2 + \frac{q_0-3}{2}q_0(q_0+1) + \frac{q_0-1}{2}q_0(q_0-1) = q_0(q_0^2-1) = |H'|$), divisibility $2(q_0 \pm 1) \mid q_0^2 - 1 \mid q_0^{2k} - 1 \implies q_0 \pm 1 \mid m_s$, exact constant-term cancellation $4q_0^2 - 2q_0(q_0+1) - 2q_0(q_0-1) = 0$, and evenness/nonnegativity of $c_s - \tilde{c}_s = \langle \Theta_q|_{\widetilde{T}_{s,0}}, \mathrm{sgn} \rangle \in \{0,2,4\}$.
  - Checked Step 4 (cuspidal pole): when $G = N = \mathrm{PSL}_2(\mathbb{F}_q)$ and $m < (q-1)/2$, $a_{\mathrm{St}} = 0$, $a_{R_i} \ge 0$, and for $q \equiv 1 \pmod 4$, $a_{P_+} = a_{P_-}$ with $a_{P_+}+a_{P_-} \ge 0 \implies a_{P_\pm} \ge 0$; since $\theta_{G,s_0} \notin R^+(G)$, at least one cuspidal constituent $S_j$ (or $S_\pm$) has strictly negative coefficient.

### Criterion 3: External Theorems and All Applicability Conditions
- **Alpöge–Claude (2026):** Applied exclusively to Dirichlet $L$-functions over $\mathbb{Q}$ ($N = [G,G]$).
- **Axiom Math (2026, Thm 1.1):** Applied exclusively to Dedekind zeta functions of totally real and CM number fields ($M = \overline{\mathbb{Q}}^{\ker\tau}$ or $K^{\mathrm{CM}}$).
- **Hecke (1917) / Artin (1927) / Brauer (1947):** Applied to abelian Hecke $L$-functions and meromorphic continuation/functional equation of Artin $L$-functions; poles at $s=1$ tracked explicitly.
- **Dickson's classification (Huppert 1967, II.8.27):** Covers all subgroups of $\mathrm{PSL}_2(\mathbb{F}_q)$ (not only maximal ones), requiring no CFSG.
- **Isaacs (1994, Cor. 6.14 & Thm. 8.4):** Applied to finite nilpotent Brauer elementary subgroups $E = C \times P$ ($M$-groups) and class functions $\psi$ with $\psi|_E \in R(E)$.

### Criterion 4: No Unproved Conjectures (Artin Holomorphy / Functoriality) Assumed
- Verified: Artin's holomorphy conjecture is NEVER assumed anywhere; in fact, Theorem 1.2 *proves* unconditional off-line holomorphy from monomial cone duality and Dirichlet GRH, and Theorem 1.5(c)(iii) proves that hypothetical sub-threshold off-line zeros would force a cuspidal Artin pole.

### Criterion 5: Zero–Pole Cancellation
- Checked in Theorem 1.1(a): $Q_K(s) = \zeta_K(s)/\zeta_{K^{\mathrm{CM}}}(s)$ has no poles on $\Omega_{\mathrm{off}}$ because $\zeta_{K^{\mathrm{CM}}}$ has no zeros on $\Omega_{\mathrm{off}}$; at $s=1$ both have simple poles that cancel; at non-positive integers trivial-zero orders satisfy $(r_1+r_2) - (r_1'+r_2') \ge 0$ and $r_2 - r_2' \ge 0$.
- Checked in Theorem 1.2(a): $L(s,\rho)^r = L(s,\tau)^{-1}\prod_i L_{L^{M_i}}(s,\lambda_i)^{n_i}$. Since $L(s,\tau)$ is both holomorphic and nonvanishing on $\Omega_{\mathrm{off}}$, no pole of $L(s,\tau)^{-1}$ can arise on $\Omega_{\mathrm{off}}$ even when $\tau$ has negative coefficients. Since $L(s,\rho)$ is meromorphic and $r \ge 1$, holomorphy of $L(s,\rho)^r$ at $s_0$ implies holomorphy of $L(s,\rho)$ at $s_0$.

### Criterion 6: Infinite-Place Signs, Gamma Factors, and Local Euler Factors
- Checked in Lemma 2.1: Gamma factors $\Gamma_\mathbb{R}(1-s)^{a(\rho)}\Gamma_\mathbb{R}(2-s)^{b(\rho)} / (\Gamma_\mathbb{R}(s)^{a(\rho)}\Gamma_\mathbb{R}(s+1)^{b(\rho)})$ have no poles on $\{\operatorname{Re} s \le 0\}$ ($a(\rho), b(\rho) \ge 0$).
- Checked in Theorem 1.1(a): Exact archimedean place-lifting inequalities $r_1 + r_2 \ge r_1' + r_2'$ and $r_2 \ge [K:K^{\mathrm{CM}}]r_2' \ge r_2'$ checked at $s = 0$, $s = -2m$, and $s = -(2m-1)$.
- Checked in Theorem 1.1(b): Ramified primes $p \in S$ and arbitrary rational Euler factors $R_p(p^{-s})$ ($p \in S_0$) handled explicitly without assuming unramifiedness.

### Criterion 7: Uniformity of Asymptotic / Analytic Arguments
- No delicate asymptotic uniformity is needed; the only analytic continuation step in Theorem 1.1(b) uses absolute convergence of Dirichlet series on $\{\operatorname{Re} s > \sigma_0\}$, holomorphy of $H_C(s)$ on $\{\operatorname{Re} s > 1/2\}$, and the meromorphic identity principle on the fixed connected open half-plane $\mathcal{U} = \{\operatorname{Re} s > \frac{1}{2} - \sigma_{\min}\}$.

### Criterion 8: Literature Priority Verification
- Full priority audit completed and documented in [`novelty_check.md`](novelty_check.md).

### Criterion 9: Role of Computational Verification
- `verification.py` is strictly a cross-check and explicit enumeration helper (for the $150$ monomial characters of $S_6$ and matrix-level sanity checks on $\mathrm{PSL}_2(\mathbb{F}_q)$); every infinite-family theorem (Theorems 1.1, 1.2(a),(b),(d), 1.3, 1.4, and 1.5) has a complete, self-contained written mathematical proof.
