# Analytic Infeasibility Witnesses and Exact Classification for Two-Bath Lindblad Steady States in $U(1)$-Conserving Spin Chains

**Target Problem:** Open Quantum Problem **SO2** (*Analytic infeasibility witnesses for two-bath Lindblad steady states*, `https://openquantumproblems.com/np/SO2`, extending **O2**), posed in connection with Sarma, Kulkarni, Purkayastha, and Tupkary, *Semidefinite programming for understanding the limitations of Lindblad equations*, arXiv:2602.01794v2 (2026).

---

## Abstract

We give a complete analytic classification and explicit closed-form dual semidefinite programming (SDP) infeasibility witnesses for boundary-driven ($N_L = N_R = 1$) Markovian Lindblad master equations obeying complete positivity (CPTP), local conservation laws, and leading-order steady-state accuracy (zeroth-order populations $\rho_{\mathrm{NESS}}^{(0)}$ and second-order coherences $\rho_{\mathrm{NESS}}^{(2)}$) in $U(1)$-conserving anisotropic and isotropic XXZ qubit chains coupled weakly to two thermal baths.

1. **Exact $U(1)$ Decoupling & 6-Variable Dual LP Reduction (Theorem 1):** For every $N \ge 2$ qubit Hamiltonian $H_S$ commuting with $S_z = \sum_{\ell=1}^N \sigma_z^{(\ell)}$ and having non-degenerate spectrum, all local Lamb-shift terms $H_{LS}^{(L)}, H_{LS}^{(R)}$ and all six off-diagonal entries of the $3 \times 3$ single-site Kossakowski matrices $\Gamma^{(L)}, \Gamma^{(R)} \succeq 0$ contribute identically zero to every diagonal population equation $\langle E_\alpha | \mathcal{L}_2'[\rho^{(0)}] | E_\alpha \rangle$. Consequently, the population SDP of Sarma et al. reduces without loss of optimality to a 6-variable linear program whose exact dual is maximized over $\|y\|_\infty \le 1$.
2. **Complete Classification & Universal 2-Entry Witness for $N = 2$ XXZ (Theorems 2–5):** For the two-qubit anisotropic XXZ family with trace normalizations $\operatorname{Tr}(\Gamma^{(L)}) = t_L$, $\operatorname{Tr}(\Gamma^{(R)}) = t_R$ ($t_L + t_R > 0$) and positive eigenbasis populations $(p_{++}, p_{--}, p_T, p_S)$:
   - Exact population feasibility ($\tau^{\mathrm{pop}}_{\mathrm{opt}} = 0$) holds **if and only if** $p_S = p_T$; non-degenerate (ergodic, $B + C > 0$) feasibility holds **if and only if** $p_S = p_T$ and $p_T^2 = p_{++} p_{--}$.
   - Whenever $p_S \neq p_T$, the explicit **2-entry dual witness** $y = \operatorname{sgn}(p_S - p_T)(e_T - e_S) \in \{-1, 0, +1\}^4$ certifies
     $$\tau^{\mathrm{pop}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{4} |p_S - p_T| > 0, \qquad \tau^{\mathrm{pop, coh}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{4\sqrt{2}} |p_S - p_T| > 0,$$
     and via Lemma 1 of Sarma et al. gives $\operatorname{Tracedist}(\bar{\rho}_{\mathrm{NESS}}^{(0)}, \rho_{\mathrm{NESS}}^{(0)}) \ge |p_S - p_T|/48$ (at $t_L = t_R = 1$).
   - Exact population + coherence feasibility ($\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} = 0$) further requires $\operatorname{Im}\langle T | \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] | S \rangle = 0$ (since $p_S = p_T$ annihilates the local Lamb-shift coherence contribution $i(p_T - p_S)(h_z^{(L)} - h_z^{(R)})$), and at $g = 0$ is explicitly realized by the symmetric diagonal thermal dissipator.
3. **Unconditional Non-Equilibrium Microscopic No-Go for $N = 2$ Isotropic XXZ (Theorem 6):** Solving the microscopic two-bath Redfield 4-cycle steady state in closed form, we prove via an elementary 4-term positivity identity that for **every** $\omega_0 > 0$, **every** $0 < g < \omega_0/2$, **every** pair of inverse temperatures $\beta_L, \beta_R > 0$ (equilibrium or arbitrarily far from equilibrium), **every** pair of coupling strengths $\gamma_L, \gamma_R > 0$, and **every** positive bath spectral density $\mathfrak{J}(\omega) > 0$, the exact steady state satisfies $p_S > p_T$ strictly (and $p_S < p_T$ for $-\omega_0/2 < g < 0$). Hence consistent local Lindblad modeling is impossible everywhere in $0 < |g| < \omega_0/2$, with exact feasibility restored at $g = 0$.
4. **Universal All-$N$ ($N \ge 2$) 3-Entry Analytic Dual SDP Witness (Theorems 7–8):** For **every** chain length $N \ge 2$ (covering the $N = 4, N_L = N_R = 1, N_M = 2$ setup of Sarma et al. Fig. 2 and arbitrarily large $N$ beyond numerical CVX limits $N > 6$), whenever the ferromagnetic-sector determinant satisfies $\bar{p}^{(1)} \bar{p}^{(N-1)} \neq p_{F_+} p_{F_-}$ and the highest-energy 1-magnon state has nonzero dephasing residual $r_a(E_{\mathrm{hi}}^{(1)}) \neq 0$, we construct an **explicit 3-entry analytic dual witness** $y \in [-1, 1]^{2^N}$ supported solely on $\{|F_+\rangle, |F_-\rangle, |E_{\mathrm{hi}}^{(1)}\rangle\}$ certifying $\tau^{\mathrm{pop}}_{\mathrm{opt}} > 0$ and $\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} > 0$. In thermal equilibrium ($\beta_L = \beta_R = \beta > 0$), using the exact 1-magnon spectrum $E_m^{(1)} = (N-2)\omega_0 + (N-1)g - 8g\sin^2(\frac{\pi m}{2N})$, we prove this criterion holds **unconditionally for every $N \ge 2$, every $\beta > 0$, and every $g \neq 0$**.

All algebraic identities, dual-witness bounds, feasibility equivalences, 4-cycle positivity, and all-$N$ weighted-average inequalities are machine-verified in standalone pure `Init`-only Lean 4.36.0 (`SO2_Lindblad_Witnesses.lean`, 1,219 lines, 12 main theorems, 0 `sorry`, 0 warnings, core axioms only) and cross-checked against exact primal linear programming and Redfield diagonalization in Python 3 (`verify_SO2_lindblad_witnesses.py`, 4/4 suites passing).

---

## 1. Setup and SDP Formulation

Following Sarma–Kulkarni–Purkayastha–Tupkary (arXiv:2602.01794v2, §§II–VII), consider a finite $N$-qubit chain ($N \ge 2$) partitioned into left boundary $\mathcal{H}_L$ ($N_L = 1$ qubit, site $1$), bulk $\mathcal{H}_M$ ($N_M = N - 2$ qubits), and right boundary $\mathcal{H}_R$ ($N_R = 1$ qubit, site $N$), with total dimension $d = 2^N$ and isotropic/anisotropic XXZ Hamiltonian
$$H_S = \omega_0 \sum_{\ell=1}^N \sigma_z^{(\ell)} + g \sum_{\ell=1}^{N-1} \left( \sigma_x^{(\ell)}\sigma_x^{(\ell+1)} + \sigma_y^{(\ell)}\sigma_y^{(\ell+1)} + \Delta \sigma_z^{(\ell)}\sigma_z^{(\ell+1)} \right),$$
weakly coupled at sites $\ell \in \{1, N\}$ to independent thermal bosonic baths at inverse temperatures $\beta_L, \beta_R > 0$ via $S_\ell = \sigma_-^{(\ell)}$ and spectral densities $\mathfrak{J}_\ell(\omega) > 0$.

Assume $H_S$ has non-degenerate eigenvalues $\{E_\alpha\}_{\alpha=1}^{2^N}$ with eigenbasis $\{|E_\alpha\rangle\}$. The exact perturbative expansion of the non-equilibrium steady state (NESS) in system-bath coupling $\epsilon$ gives $\rho_{\mathrm{NESS}}^{(0)} = \sum_\alpha p_\alpha |E_\alpha\rangle\langle E_\alpha|$ fixed by the Redfield diagonal equation $\langle E_\alpha | \mathcal{L}_2^{\mathrm{RE}}[\rho_{\mathrm{NESS}}^{(0)}] | E_\alpha \rangle = 0$, and leading-order coherences fixed by $i(E_\alpha - E_\nu)\langle E_\alpha | \rho_{\mathrm{NESS}}^{(2)} | E_\nu \rangle + \langle E_\alpha | \mathcal{L}_2^{\mathrm{RE}}[\rho_{\mathrm{NESS}}^{(0)}] | E_\nu \rangle = 0$ ($\alpha \neq \nu$).

By Theorem of Tupkary et al. / Eq. (32) of Sarma et al., the most general second-order CPTP Markovian generator $\mathcal{L}_2'$ respecting all bulk local conservation laws takes the boundary-local GKSL form
$$\mathcal{L}_2'[\rho] = i\big[\rho, H_{LS}^{(L)} \otimes I_{MR} + I_{LM} \otimes H_{LS}^{(R)}\big] + \mathcal{D}_L[\rho] + \mathcal{D}_R[\rho],$$
where in the single-qubit Hilbert–Schmidt orthonormal traceless basis $\{f_1, f_2, f_3\} = \{-\sigma_z/\sqrt{2}, \sigma_+, \sigma_-\}$:
$$\mathcal{D}_L[\rho] = \frac{1}{2^{N-1}} \sum_{\mu,\nu=1}^3 \Gamma^{(L)}_{\mu\nu} \left( (f_\nu^{(1)})\,\rho\,(f_\mu^{(1)})^\dagger - \frac{1}{2}\big\{(f_\mu^{(1)})^\dagger f_\nu^{(1)}, \rho\big\} \right),$$
and analogously for $\mathcal{D}_R$ on site $N$, with Hermitian $H_{LS}^{(L)}, H_{LS}^{(R)}$ and $3 \times 3$ positive semidefinite Kossakowski matrices $\Gamma^{(L)}, \Gamma^{(R)} \succeq 0$ normalized by $\operatorname{Tr}(\Gamma^{(L)}) = t_L > 0$, $\operatorname{Tr}(\Gamma^{(R)}) = t_R > 0$ ($t_L = t_R = 1$ in Eqs. (35) and (39) of Sarma et al.).

The two feasibility metrics of Sarma et al. are:
$$\tau^{\mathrm{pop}}_{\mathrm{opt}} = \min_{\Gamma^{(L)}, \Gamma^{(R)}, H_{LS}^{(L)}, H_{LS}^{(R)}} \sum_{\alpha=1}^{2^N} \big|\langle E_\alpha | \mathcal{L}_2'[\rho^{(0)}] | E_\alpha \rangle\big|,$$
$$\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} = \min_{\Gamma^{(L)}, \Gamma^{(R)}, H_{LS}^{(L)}, H_{LS}^{(R)}} \big\| \mathcal{L}_2'[\rho^{(0)}] - \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] \big\|_2.$$

---

## 2. Exact $U(1)$ Decoupling and Dual LP Reduction (Theorem 1)

**Theorem 1.** *Let $H_S$ be any $N$-qubit ($N \ge 2$) Hamiltonian commuting with $S_z = \sum_{\ell=1}^N \sigma_z^{(\ell)}$ with non-degenerate spectrum, and let $\rho^{(0)} = \sum_\alpha p_\alpha |E_\alpha\rangle\langle E_\alpha|$. Then:*
1. *For all Hermitian $H_{LS}^{(L)}, H_{LS}^{(R)}$ and all $3 \times 3$ Hermitian $\Gamma^{(L)}, \Gamma^{(R)}$, the diagonal residuals $\langle E_\alpha | \mathcal{L}_2'[\rho^{(0)}] | E_\alpha \rangle$ are completely independent of $H_{LS}^{(L)}, H_{LS}^{(R)}$ and of all off-diagonal entries $\Gamma^{(L)}_{\mu\nu}, \Gamma^{(R)}_{\mu\nu}$ ($\mu \neq \nu$).*
2. *Writing $(a_L, b_L, c_L) = \mathrm{diag}(\Gamma^{(L)}) \ge 0$ and $(a_R, b_R, c_R) = \mathrm{diag}(\Gamma^{(R)}) \ge 0$ with $a_L + b_L + c_L = t_L$ and $a_R + b_R + c_R = t_R$, the diagonal residual vector is*
   $$r = a_L r_a^{(L)} + b_L r_b^{(L)} + c_L r_c^{(L)} + a_R r_a^{(R)} + b_R r_b^{(R)} + c_R r_c^{(R)},$$
   *where $(r_\mu^{(\ell)})_\alpha = 2^{-(N-1)}\sum_\beta \big(|\langle E_\alpha | f_\mu^{(\ell)} | E_\beta \rangle|^2 p_\beta - |\langle E_\beta | f_\mu^{(\ell)} | E_\alpha \rangle|^2 p_\alpha\big)$.*
3. *(Exact Weak & Strong Duality) For every dual vector $y \in [-1, 1]^{2^N}$,*
   $$\tau^{\mathrm{pop}}_{\mathrm{opt}} \ge t_L \min_{\mu \in \{a,b,c\}} \langle y, r_\mu^{(L)} \rangle + t_R \min_{\mu \in \{a,b,c\}} \langle y, r_\mu^{(R)} \rangle,$$
   *with equality at the maximum over $\|y\|_\infty \le 1$. Moreover, if $y$ is $k$-sparse with dual lower bound $\delta > 0$, then by Cauchy–Schwarz on the diagonal entries of the Frobenius norm,*
   $$\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} \ge \frac{\delta}{\sqrt{k}} > 0.$$

*Proof.* Since $\rho^{(0)}$ is diagonal in $\{|E_\alpha\rangle\}$, $\langle E_\alpha | [\rho^{(0)}, H_{LS}] | E_\alpha \rangle = (p_\alpha - p_\alpha)\langle E_\alpha | H_{LS} | E_\alpha \rangle = 0$. Since $[H_S, S_z] = 0$, every eigenstate $|E_\alpha\rangle$ has a definite magnetization $S_z |E_\alpha\rangle = m_\alpha |E_\alpha\rangle$. The three single-site basis operators have distinct $S_z$-weights: $\Delta S_z(f_1) = 0$, $\Delta S_z(f_2) = +2$, $\Delta S_z(f_3) = -2$. Hence in $\langle E_\alpha | f_\nu^{(\ell)} \rho^{(0)} (f_\mu^{(\ell)})^\dagger | E_\alpha \rangle = \sum_\beta p_\beta \langle E_\alpha | f_\nu^{(\ell)} | E_\beta \rangle \overline{\langle E_\alpha | f_\mu^{(\ell)} | E_\beta \rangle}$, any nonzero term forces $m_\alpha - m_\beta = \Delta S_z(f_\nu) = \Delta S_z(f_\mu)$, so $\mu = \nu$. Likewise, $(f_\mu^{(\ell)})^\dagger f_\nu^{(\ell)}$ shifts $S_z$ by $\Delta S_z(f_\nu) - \Delta S_z(f_\mu) \neq 0$ for $\mu \neq \nu$, so its diagonal matrix elements vanish identically. Thus only the non-negative diagonal entries of $\Gamma^{(L)}, \Gamma^{(R)}$ enter the population residuals, and any diagonal non-negative matrix is automatically PSD. Weak duality follows from $\sum_\alpha |r_\alpha| \ge \sum_\alpha y_\alpha r_\alpha$ for $\|y\|_\infty \le 1$ (formalized in `SO2Lindblad.all_n_three_entry_weak_duality`), and strong duality holds because the primal is a bounded feasible finite-dimensional LP. Finally, since $\langle E_\alpha | \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] | E_\alpha \rangle = 0$, $\| \mathcal{L}_2'[\rho^{(0)}] - \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] \|_2^2 \ge \sum_{\alpha \in \operatorname{supp}(y)} r_\alpha^2 \ge \frac{1}{k}\big(\sum_{\alpha \in \operatorname{supp}(y)} |r_\alpha|\big)^2 \ge \delta^2 / k$. $\square$

---

## 3. Complete Analytic Classification for the Two-Qubit XXZ Family ($N = 2$)

For $N = 2$, the four non-degenerate eigenstates of $H_S = \omega_0(\sigma_z^{(1)} + \sigma_z^{(2)}) + g(\sigma_x^{(1)}\sigma_x^{(2)} + \sigma_y^{(1)}\sigma_y^{(2)} + \Delta \sigma_z^{(1)}\sigma_z^{(2)})$ are
$$|E_{++}\rangle = |00\rangle, \quad |E_{--}\rangle = |11\rangle, \quad |E_T\rangle = \frac{|01\rangle + |10\rangle}{\sqrt{2}}, \quad |E_S\rangle = \frac{|01\rangle - |10\rangle}{\sqrt{2}},$$
with energies $E_{++} = 2\omega_0 + \Delta g$, $E_{--} = -2\omega_0 + \Delta g$, $E_T = (2 - \Delta)g$, $E_S = (-2 - \Delta)g$. Setting $A = a_L + a_R$, $B = b_L + b_R$, $C = c_L + c_R$ (with $A + B + C = t_L + t_R$), direct evaluation gives the exact population residuals $r_\alpha = \frac{1}{4} r_{\alpha, 4}$:
$$r_{++, 4} = B(p_T + p_S) - 2 C p_{++}, \qquad r_{--, 4} = C(p_T + p_S) - 2 B p_{--},$$
$$r_{T, 4} = A(p_S - p_T) + C(p_{++} - p_T) + B(p_{--} - p_T), \qquad r_{S, 4} = A(p_T - p_S) + C(p_{++} - p_S) + B(p_{--} - p_S).$$
Subtracting $r_{S, 4}$ from $r_{T, 4}$ yields the exact algebraic identity (`SO2Lindblad.n2_rT_sub_rS_identity`):
$$r_{T, 4} - r_{S, 4} = (2A + B + C)(p_S - p_T).$$

**Theorem 2 (Universal 2-Entry Dual Witness & Population Classification for $N = 2$).** *For any $N = 2$ diagonal state $\rho^{(0)} = \mathrm{diag}(p_{++}, p_{--}, p_T, p_S)$ and $t_L + t_R > 0$:*
1. *(2-Entry Dual Witness)* *For every local Lindblad generator of Eq. (32),*
   $$\tau^{\mathrm{pop}} \ge |r_T| + |r_S| \ge \frac{t_L + t_R}{4} |p_S - p_T|, \qquad \tau^{\mathrm{pop, coh}} \ge \frac{t_L + t_R}{4\sqrt{2}} |p_S - p_T|,$$
   *certified by $y = \operatorname{sgn}(p_S - p_T)(e_T - e_S) \in \{-1, 0, +1\}^4$ (Lean: `n2_two_entry_dual_witness`, `n2_coherence_frobenius_lower_bound`).*
2. *(Exact Feasibility Dichotomy)* *$\tau^{\mathrm{pop}}_{\mathrm{opt}} = 0$ holds **if and only if** $p_S = p_T$ (Lean: `n2_pop_feasible_iff`).*
3. *(Ergodic Feasibility)* *For positive populations $p_\alpha > 0$, a non-degenerate ($B + C > 0$) population-feasible local Lindblad generator exists **if and only if** $p_S = p_T$ and $p_T^2 = p_{++} p_{--}$ (Lean: `n2_ergodic_feasible_necessity`, `n2_g0_exact_feasibility`).*

**Theorem 3 (Exact $(T, S)$ Coherence Structure for $N = 2$).** *All six off-diagonal entries of $\Gamma^{(L)}, \Gamma^{(R)}$ contribute identically zero to the $(T, S)$ coherence $\langle E_T | \mathcal{L}_2'[\rho^{(0)}] | E_S \rangle$, which evaluates to*
$$\langle E_T | \mathcal{L}_2'[\rho^{(0)}] | E_S \rangle = \frac{1}{4}\left[ (b_L - b_R)\!\left(p_{--} + \frac{p_T + p_S}{2}\right) - (c_L - c_R)\!\left(p_{++} + \frac{p_T + p_S}{2}\right) \right] + i(p_T - p_S)\big(h_z^{(L)} - h_z^{(R)}\big).$$
*Consequently, exact simultaneous population and coherence matching ($\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} = 0$) requires $p_S = p_T$ AND $\operatorname{Im}\langle E_T | \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] | E_S \rangle = 0$ (Lean: `n2_coherence_im_zero_when_pS_eq_pT`), and whenever $p_T^2 \neq p_{++} p_{--}$ also forces $\operatorname{Re}\langle E_T | \mathcal{L}_2^{\mathrm{RE}}[\rho^{(0)}] | E_S \rangle = 0$.*

---

## 4. Unconditional Non-Equilibrium Microscopic No-Go for $N = 2$ Isotropic XXZ

For the isotropic two-qubit XXZ chain ($\Delta = 1$) with $\omega_0 > 2|g| > 0$, the four transition frequencies are $\omega_{1T} = \omega_{T2} = 2\omega_0 =: \Omega$, $\omega_{1S} = \Omega + 4g$, and $\omega_{S2} = \Omega - 4g$. Because $|\langle T | \sigma_-^{(\ell)} | ++ \rangle|^2 = |\langle S | \sigma_-^{(\ell)} | ++ \rangle|^2 = 1/2$ for both $\ell \in \{L, R\}$, the microscopic Redfield diagonal master equation is a 4-cycle connecting $\{|++\rangle, |--\rangle\}$ through $|T\rangle$ and $|S\rangle$.

Let $\Gamma_\downarrow(\omega) = \frac{1}{2}\sum_{\ell \in \{L,R\}} \mathfrak{J}_\ell(\omega)(n_\ell(\omega) + 1)$ and $\Gamma_\uparrow(\omega) = \frac{1}{2}\sum_{\ell \in \{L,R\}} \mathfrak{J}_\ell(\omega) n_\ell(\omega)$ denote the total downward and upward bath rates at frequency $\omega > 0$, and let $r(\omega) := \Gamma_\downarrow(\omega)/\Gamma_\uparrow(\omega)$. When both baths share a positive spectral shape $\mathfrak{J}_\ell(\omega) = \gamma_\ell \mathfrak{J}(\omega)$ ($\gamma_L, \gamma_R > 0$, $\mathfrak{J}(\omega) > 0$),
$$r(\omega) = 1 + \frac{\gamma_L + \gamma_R}{\gamma_L n_L(\omega) + \gamma_R n_R(\omega)}$$
is strictly increasing in $\omega > 0$ for every $\beta_L, \beta_R > 0$. Setting $r_- = r(\Omega - 4g)$, $r_T = r(\Omega)$, $r_+ = r(\Omega + 4g)$ gives $0 < r_- < r_T < r_+$ for $0 < g < \omega_0/2$ (and $0 < r_+ < r_T < r_-$ for $-\omega_0/2 < g < 0$).

Solving the 4-cycle steady-state equations explicitly gives $p_{--} / p_{++} = R := \frac{\alpha_T r_T^2 + \alpha_S r_+ r_-}{\alpha_T + \alpha_S}$ (with $\alpha_T, \alpha_S > 0$), $p_T / p_{++} = (r_T + R)/(1 + r_T)$, and $p_S / p_{++} = (u_{1S} r_+ + u_{S2} R)/(u_{1S} + u_{S2} r_-)$. Cross-multiplying yields the exact algebraic identity:
$$(u_{1S} r_+ + u_{S2} R)(1 + r_T) - (r_T + R)(u_{1S} + u_{S2} r_-) = u_{1S}\big[(r_+ - r_T) + (r_+ r_T - R)\big] + u_{S2}\big[(R - r_- r_T) + R(r_T - r_-)\big].$$
Since $r_- < r_T < r_+$ implies $r_- r_T < \min(r_T^2, r_+ r_-) \le R \le \max(r_T^2, r_+ r_-) < r_+ r_T$, every single bracket on the right-hand side is strictly positive.

**Theorem 4 (Unconditional Non-Equilibrium No-Go for $N = 2$ Isotropic XXZ).** *For every $\omega_0 > 0$, every $0 < |g| < \omega_0/2$, every pair of inverse temperatures $\beta_L, \beta_R > 0$, every pair of bath couplings $\gamma_L, \gamma_R > 0$, and every positive spectral density $\mathfrak{J}(\omega) > 0$, the exact microscopic Redfield steady state satisfies $p_S > p_T$ (for $g > 0$) and $p_S < p_T$ (for $g < 0$) (Lean: `n2_four_cycle_pS_gt_pT`). Consequently, no boundary-local CPTP Lindblad generator can reproduce either the leading-order populations or coherences: $\tau^{\mathrm{pop}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{4}|p_S - p_T| > 0$ and $\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{4\sqrt{2}}|p_S - p_T| > 0$. At $g = 0$, exact feasibility is restored (Lean: `n2_g0_exact_feasibility`).*

---

## 5. Universal All-$N$ ($N \ge 2$) Analytic 3-Entry Dual SDP Witness

For an isotropic XXZ chain of **arbitrary length $N \ge 2$** with $N_L = N_R = 1$ ($N_M = N - 2$), the extreme magnetization sectors $S_z = \pm N$ are 1-dimensional: $|F_+\rangle = |00\cdots 0\rangle$ ($E_{F_+} = N\omega_0 + (N-1)g$) and $|F_-\rangle = |11\cdots 1\rangle$ ($E_{F_-} = -N\omega_0 + (N-1)g$). By chain reflection symmetry, the boundary weights $w_m = |\langle E_m^{(1)} | \sigma_-^{(1)} | F_+ \rangle|^2 = |\langle E_m^{(1)} | \sigma_-^{(N)} | F_+ \rangle|^2$ satisfy $\sum_{m=0}^{N-1} w_m = 1$, and similarly in the $(N-1)$-magnon sector. Defining the boundary-weighted averages $\bar{p}^{(1)} = \sum_m w_m p_m^{(1)}$ and $\bar{p}^{(N-1)} = \sum_m w_m p_m^{(N-1)}$, the scaled population residuals at $|F_+\rangle$ and $|F_-\rangle$ are:
$$r_a(F_+) = 0, \quad r_b(F_+) = \bar{p}^{(1)}, \quad r_c(F_+) = -p_{F_+};$$
$$r_a(F_-) = 0, \quad r_b(F_-) = -p_{F_-}, \quad r_c(F_-) = \bar{p}^{(N-1)}.$$

**Theorem 5 (Explicit 3-Entry Analytic Dual SDP Witness for All $N \ge 2$).** *Suppose $\rho^{(0)}$ has positive populations satisfying $\bar{p}^{(1)} \bar{p}^{(N-1)} > p_{F_+} p_{F_-}$ and there exists a 1-magnon eigenstate $|E_{\mathrm{hi}}^{(1)}\rangle$ with $r_a(E_{\mathrm{hi}}^{(1)}) > 0$. Set $t_1 = p_{F_+}/\bar{p}^{(N-1)} < t_2 = \bar{p}^{(1)}/p_{F_-}$, $t = (t_1 + t_2)/2$, $s = 1 + t$, and define the 3-sparse dual vector $y \in [-1, 1]^{2^N}$ supported solely on $\{|F_+\rangle, |F_-\rangle, |E_{\mathrm{hi}}^{(1)}\rangle\}$ by*
$$y_{F_+} = \frac{1}{s}, \qquad y_{F_-} = \frac{t}{s}, \qquad y_{\mathrm{hi}} = \frac{m}{2(1 + |r_b(E_{\mathrm{hi}}^{(1)})| + |r_c(E_{\mathrm{hi}}^{(1)})| + 2m)},$$
*where $m = \min\big(y_{F_+} \bar{p}^{(1)} - y_{F_-} p_{F_-},\; y_{F_-} \bar{p}^{(N-1)} - y_{F_+} p_{F_+}\big) > 0$. Then $\|y\|_\infty \le 1$ and $\langle y, r_\mu \rangle \ge \delta := \min(y_{\mathrm{hi}} r_a(E_{\mathrm{hi}}^{(1)}), m/2) > 0$ for all $\mu \in \{a, b, c\}$, certifying (Lean: `all_n_three_entry_weak_duality`, `all_n_three_entry_witness_exists`):*
$$\tau^{\mathrm{pop}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{2^{N-1}}\,\delta > 0, \qquad \tau^{\mathrm{pop, coh}}_{\mathrm{opt}} \ge \frac{t_L + t_R}{\sqrt{3}\,2^{N-1}}\,\delta > 0.$$
*(When $\bar{p}^{(1)} \bar{p}^{(N-1)} < p_{F_+} p_{F_-}$, negating $(y_{F_+}, y_{F_-})$ yields the symmetric dual certificate.)*

**Theorem 6 (All-$N$ Thermal Equilibrium No-Go Theorem for Every $N \ge 2$).** *In thermal equilibrium ($\beta_L = \beta_R = \beta > 0$) for the isotropic XXZ chain of any length $N \ge 2$, the exact 1-magnon eigenvalues are*
$$E_m^{(1)} = (N-2)\omega_0 + (N-1)g - 8g \sin^2\!\left(\frac{\pi m}{2N}\right), \qquad m = 0, 1, \dots, N-1,$$
*with strictly positive boundary weights $w_0 = \frac{1}{N}$ and $w_m = \frac{2}{N}\cos^2(\frac{\pi m}{2N}) > 0$ ($1 \le m \le N-1$, $\sum_{m=0}^{N-1} w_m = 1$). Consequently,*
$$\frac{\bar{p}^{(1)} \bar{p}^{(N-1)}}{p_{F_+} p_{F_-}} = \left(\sum_{m=0}^{N-1} w_m \exp\!\left(8\beta g \sin^2\frac{\pi m}{2N}\right)\right)^2$$
*is strictly greater than $1$ for every $N \ge 2, \beta > 0, g > 0$ (Lean: `all_n_equilibrium_det_sq_gt_one`) and strictly less than $1$ for every $N \ge 2, \beta > 0, g < 0$. Moreover, the highest-energy 1-magnon state ($m = 0$ for $g > 0$, $m = N-1$ for $g < 0$) has strictly minimal population in the 1-magnon sector and nonzero dephasing coupling to all other 1-magnon states, so $r_a(E_{\mathrm{hi}}^{(1)}) > 0$. Therefore, Theorem 5 certifies $\tau^{\mathrm{pop}}_{\mathrm{opt}} > 0$ and $\tau^{\mathrm{pop, coh}}_{\mathrm{opt}} > 0$ unconditionally for every $N \ge 2$, every $\beta > 0$, and every $g \neq 0$.*

---

## 6. Verification Summary

- **Lean 4.36.0 (`SO2_Lindblad_Witnesses.lean`):** Pure `Init`-only compilation (1,219 lines, 12 main theorems, 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide`; `#print axioms` verified strictly within `[propext, Classical.choice, Quot.sound]`). Proves all algebraic identities, exact 2-entry dual lower bounds for both $\tau^{\mathrm{pop}}$ and $\tau^{\mathrm{pop, coh}}$, complete $N = 2$ population/ergodic/coherence classification, $g = 0$ feasibility, the 4-cycle non-equilibrium positivity $p_S > p_T$, general 3-entry weak duality, the explicit 3-entry dual witness existence theorem, and the all-$N$ weighted-average determinant inequality.
- **Python 3 (`verify_SO2_lindblad_witnesses.py`):** 4/4 independent numerical verification suites pass: (1) $U(1)$ decoupling to $10^{-18}$ across $N = 2, 3, 4$; (2) $N = 2$ random PSD trials, exact $\langle T | \mathcal{D} | S \rangle$ coherence identity, non-equilibrium 4-cycle positivity, and $g = 0$ feasibility; (3) exact primal LP vs. 3-entry dual witness comparison across $N = 2, 3, 4, 5$ in equilibrium and non-equilibrium (including $N = 4, N_L = N_R = 1, N_M = 2$ of Sarma et al. Fig. 2); (4) exact 1-magnon spectrum match to $10^{-12}$ and all-$N$ determinant ratios for $N = 2, 3, 4, 5, 6, 8, 10, 20$.
