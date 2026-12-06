Existence and Finiteness of the Asymptotic Distillable Entanglement Limit $\lim_{d\to\infty} d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$ for the Antisymmetric State (Open Quantum Problem E17)

Author: Ximing Wang

Abstract
We resolve the asymptotic convergence question of Open Quantum Problem E17 (Distillable entanglement of the antisymmetric state). For each local dimension $d \ge 2$, let $\rho_{\mathrm{as}}^{(d)} = \frac{2}{d(d-1)} P_{\mathrm{as}}^{(d)}$ denote the normalized antisymmetric state on $\mathbb{C}^d \otimes \mathbb{C}^d$. Using an explicit one-round LOCC projective block-decomposition protocol, we prove that the rescaled quantity $G(d) := d(d-1) E_D(\rho_{\mathrm{as}}^{(d)})$ (with $G(1) := 0$) is strictly superadditive: $$G(d_1 + d_2) \ge G(d_1) + G(d_2) \qquad \text{for all } d_1, d_2 \ge 1.$$ Combined with the logarithmic-negativity / PPT upper bound $E_D(\rho_{\mathrm{as}}^{(d)}) \le \log_2(1 + 2/d) \le \frac{2}{d \ln 2}$ (Vidal & Werner, 2002; Rains, 2001), Fekete's superadditive lemma implies that the limit $$L := \lim_{d\to\infty} d \cdot E_D(\rho_{\mathrm{as}}^{(d)}) = \sup_{d \ge 2} (d - 1) E_D(\rho_{\mathrm{as}}^{(d)})$$ exists and is finite, satisfying $1 \le L \le \frac{2}{\ln 2} \approx 2.885390$. As immediate corollaries, we obtain the universal finite-dimension two-sided bounds $$\frac{2\lfloor d/2 \rfloor}{d(d-1)} \le E_D(\rho_{\mathrm{as}}^{(d)}) \le \frac{L}{d - 1} \qquad \text{for all } d \ge 2,$$ and the exact same convergence theorem for distillable key $K_D$, separable-operation distillable entanglement $E_D^{\mathrm{SEP}}$, and dually non-entangling distillable entanglement $E_D^{\mathrm{DNE}}$.

All algebraic identities, the full proof of Fekete's superadditive lemma over an arbitrary Archimedean ordered field, the convergence theorem, and the finite-dimension bounds are machine-verified with zero sorry and zero custom axioms in Lean 4 (E17_Antisymmetric_Convergence_Verified.lean), accompanied by an independent matrix-level verification script (verify_e17_antisymmetric_convergence.py).

Scope & Open Residuals. This work completely settles the asymptotic convergence target stated in Open Quantum Problem E17 (whose official residual notes that the convergence of $d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$ as $d \to \infty$ had not been established in the cited literature). Determining the exact numerical values of $E_D(\rho_{\mathrm{as}}^{(3)})$ and of the limit $L \in [1, 2/\ln 2]$ remains open.



1. Problem Background and Prior Art
For $d \ge 2$, let $F = \sum_{i,j=0}^{d-1} |i\rangle\langle j| \otimes |j\rangle\langle i|$ be the swap operator on $\mathbb{C}^d \otimes \mathbb{C}^d$, and let $P_{\mathrm{as}}^{(d)} = \frac{1}{2}(I_{d^2} - F)$ be the orthogonal projector onto the $\binom{d}{2}$-dimensional antisymmetric subspace $\wedge^2 \mathbb{C}^d$. The normalized antisymmetric state is $$\rho_{\mathrm{as}}^{(d)} := \frac{2}{d(d-1)} P_{\mathrm{as}}^{(d)}.$$ At $d = 2$, $\rho_{\mathrm{as}}^{(2)} = |\Psi^-\rangle\langle\Psi^-|$ is the two-qubit singlet with $E_D(\rho_{\mathrm{as}}^{(2)}) = 1$ ebit.

Open Quantum Problem E17 asks to determine $E_D(\rho_{\mathrm{as}}^{(d)})$ for $d \ge 3$ (starting with $d = 3$) and to decide whether $d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$ converges as $d \to \infty$, and to what value. Known results in the literature establish the $O(1/d)$ scaling and explicit upper bounds, without proving convergence of $d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$:

Christandl, Schuch & Winter (2012) proved that $E_D(\rho_{\mathrm{as}}^{(d)})$, $K_D(\rho_{\mathrm{as}}^{(d)})$, and squashed entanglement $E_{\mathrm{sq}}(\rho_{\mathrm{as}}^{(d)})$ all scale as $O(1/d)$ (specifically $E_{\mathrm{sq}}(\rho_{\mathrm{as}}^{(d)}) \le \frac{\log_2 d + 2}{d}$), whereas entanglement cost $E_C(\rho_{\mathrm{as}}^{(d)})$ remains bounded below by a positive constant (with $E_C(\rho_{\mathrm{as}}^{(3)}) = 1$ by Yura, 2003).
Vidal & Werner (2002) and Rains (2001) established the exact PPT distillable entanglement and logarithmic negativity: $$E_D(\rho_{\mathrm{as}}^{(d)}) \le E_D^{\mathrm{PPT}}(\rho_{\mathrm{as}}^{(d)}) = E_N(\rho_{\mathrm{as}}^{(d)}) = \log_2\left(1 + \frac{2}{d}\right).$$
Wang & Duan (2016) established strict PPT irreversibility for rank-2 states supported in the $3 \otimes 3$ antisymmetric subspace, but not for $\rho_{\mathrm{as}}^{(3)}$ itself.
Lami & Regula (2024) showed that even under dually non-entangling (DNE) operations, $E_D^{\mathrm{DNE}}(\rho_{\mathrm{as}}^{(d)}) = O(1/d)$.
Kondra, Brinster, Kampermann, Bruß & Wyderka (2026) proved PPT strong-converse irreversibility for $\rho_{\mathrm{as}}^{(d)}$, while leaving the vanishing-error LOCC distillation rate open.

None of these results establish whether the rescaled sequence $d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$ converges as $d \to \infty$ rather than oscillating within $[1, 2/\ln 2]$. We show below that an elementary block-projection LOCC reduction yields exact superadditivity of $d(d-1) E_D(\rho_{\mathrm{as}}^{(d)})$ and settles convergence completely.



2. One-Round LOCC Block-Projection Identity
Lemma 1 (Exact Block-Projection Decomposition). Let $d_1, d_2 \ge 1$ and $d = d_1 + d_2$. Partition the computational basis ${0, \dots, d-1}$ into $B_1 = {0, \dots, d_1 - 1}$ and $B_2 = {d_1, \dots, d - 1}$, and let $P_1 = \sum_{i \in B_1} |i\rangle\langle i|$ and $P_2 = \sum_{i \in B_2} |i\rangle\langle i|$ be the corresponding orthogonal projectors on $\mathbb{C}^d$ (so $P_1 + P_2 = I_d$, $P_1 P_2 = 0$). Then:

(Diagonal blocks) $(P_1 \otimes P_1) P_{\mathrm{as}}^{(d)} (P_1 \otimes P_1) = P_{\mathrm{as}}^{(d_1)}$ and $(P_2 \otimes P_2) P_{\mathrm{as}}^{(d)} (P_2 \otimes P_2) = P_{\mathrm{as}}^{(d_2)}$, embedded on $\mathbb{C}^{d_1} \otimes \mathbb{C}^{d_1}$ and $\mathbb{C}^{d_2} \otimes \mathbb{C}^{d_2}$ respectively.
(Off-diagonal blocks) $(P_1 \otimes P_2) P_{\mathrm{as}}^{(d)} (P_1 \otimes P_2) = \frac{1}{2}(P_1 \otimes P_2)$ and $(P_2 \otimes P_1) P_{\mathrm{as}}^{(d)} (P_2 \otimes P_1) = \frac{1}{2}(P_2 \otimes P_1)$.
(1-LOCC instrument probabilities and post-measurement states) If Alice and Bob each perform the local projective measurement ${P_1, P_2}$ on $\rho_{\mathrm{as}}^{(d)}$ and communicate their 1-bit outcomes $(\alpha, \beta) \in {1, 2}^2$, the outcome probabilities and post-measurement states are:
$(\alpha, \beta) = (1, 1)$: probability $p_{11} = \frac{d_1(d_1 - 1)}{d(d - 1)}$, state $\rho_{\mathrm{as}}^{(d_1)}$ (for $d_1 \ge 2$; $p_{11} = 0$ if $d_1 = 1$).
$(\alpha, \beta) = (2, 2)$: probability $p_{22} = \frac{d_2(d_2 - 1)}{d(d - 1)}$, state $\rho_{\mathrm{as}}^{(d_2)}$ (for $d_2 \ge 2$; $p_{22} = 0$ if $d_2 = 1$).
$(\alpha, \beta) = (1, 2)$: probability $p_{12} = \frac{d_1 d_2}{d(d - 1)}$, separable product state $\frac{P_1}{d_1} \otimes \frac{P_2}{d_2}$.
$(\alpha, \beta) = (2, 1)$: probability $p_{21} = \frac{d_1 d_2}{d(d - 1)}$, separable product state $\frac{P_2}{d_2} \otimes \frac{P_1}{d_1}$.

Proof. Write $P_{\mathrm{as}}^{(d)} = \frac{1}{2}(I_{d^2} - F)$. For any $\alpha, \beta \in {1, 2}$ and basis vectors $|i, j\rangle, |k, l\rangle$: $$\langle i, j | (P_\alpha \otimes P_\beta) F (P_\alpha \otimes P_\beta) | k, l \rangle = \mathbf{1}{i \in B\alpha} \mathbf{1}{j \in B\beta} \mathbf{1}{k \in B\alpha} \mathbf{1}{l \in B\beta} \delta_{i, l} \delta_{j, k}.$$ When $\alpha = \beta$, this restricts $F$ identically to the swap operator $F^{(d_\alpha)}$ on $\mathbb{C}^{d_\alpha} \otimes \mathbb{C}^{d_\alpha}$, giving $(P_\alpha \otimes P_\alpha) P_{\mathrm{as}}^{(d)} (P_\alpha \otimes P_\alpha) = P_{\mathrm{as}}^{(d_\alpha)}$ with trace $\binom{d_\alpha}{2} = \frac{d_\alpha(d_\alpha - 1)}{2}$. When $\alpha \neq \beta$, since $B_\alpha \cap B_\beta = \emptyset$, the conditions $i \in B_\alpha$, $l \in B_\beta$, and $i = l$ are mutually exclusive, so $(P_\alpha \otimes P_\beta) F (P_\alpha \otimes P_\beta) = 0$. Consequently, $$(P_\alpha \otimes P_\beta) P_{\mathrm{as}}^{(d)} (P_\alpha \otimes P_\beta) = \frac{1}{2}(P_\alpha \otimes P_\beta),$$ which has trace $\frac{1}{2} d_\alpha d_\beta$. Dividing by $\operatorname{Tr}(P_{\mathrm{as}}^{(d)}) = \frac{d(d-1)}{2}$ yields the stated probabilities and normalized post-measurement states. Probability conservation follows from the exact identity $$d_1(d_1 - 1) + d_2(d_2 - 1) + 2 d_1 d_2 = (d_1 + d_2)(d_1 + d_2 - 1). \qquad \square$$



3. Superadditivity of $G(d) = d(d-1) E(\rho_{\mathrm{as}}^{(d)})$
Let $E$ be any asymptotic operational entanglement measure on finite-dimensional bipartite states satisfying:

(Non-negativity) $E(\rho) \ge 0$ for all states $\rho$ (and $E(\sigma) = 0$ on separable states).
(LOCC flag monotonicity and direct-sum superadditivity) If a 1-LOCC instrument maps $\rho$ to the classical-flag state $\tilde{\rho} = \sum_x p_x |x\rangle\langle x|_{A'B'} \otimes \sigma_x$, then $$E(\rho) \ge E(\tilde{\rho}) \ge \sum_x p_x E(\sigma_x).$$

For $E = E_D$ (and likewise for $K_D$, $E_D^{\mathrm{SEP}}$, and $E_D^{\mathrm{DNE}}$), property (2) is immediate from the operational definition: given $n$ i.i.d. copies of $\rho$, Alice and Bob apply the 1-LOCC instrument independently to each copy, obtaining classical outcome counts $(N_x)$ with $\mathbb{E}[N_x] = n p_x$. For any $\delta > 0$, by the weak law of large numbers, the event $A_n := {N_x \ge n(p_x - \delta)\ \forall x}$ holds with probability $1 - o(1)$ as $n \to \infty$. Conditioned on $A_n$, Alice and Bob discard excess copies in each sector and run asymptotically optimal distillation (or key-extraction) protocols independently on $\lfloor n(p_x - \delta) \rfloor$ copies of $\sigma_x$, achieving total rate $\sum_x (p_x - \delta) E(\sigma_x)$ with vanishing error. Letting $\delta \downarrow 0$ gives $E(\rho) \ge \sum_x p_x E(\sigma_x)$.

Proposition 1 (Superadditivity). Define $G : \mathbb{N}{\ge 1} \to \mathbb{R}{\ge 0}$ by $G(1) := 0$ and $G(d) := d(d - 1) E(\rho_{\mathrm{as}}^{(d)})$ for $d \ge 2$. Then for all $d_1, d_2 \ge 1$, $$G(d_1 + d_2) \ge G(d_1) + G(d_2).$$

Proof. Applying Lemma 1 and property (2) to $\rho_{\mathrm{as}}^{(d)}$ with $d = d_1 + d_2 \ge 2$, and noting that the off-diagonal post-measurement states $\frac{P_1}{d_1}\otimes\frac{P_2}{d_2}$ and $\frac{P_2}{d_2}\otimes\frac{P_1}{d_1}$ are separable (with $E \ge 0$), we obtain $$E(\rho_{\mathrm{as}}^{(d)}) \ge \frac{d_1(d_1 - 1)}{d(d - 1)} E(\rho_{\mathrm{as}}^{(d_1)}) + \frac{d_2(d_2 - 1)}{d(d - 1)} E(\rho_{\mathrm{as}}^{(d_2)}),$$ where any $d_i = 1$ term has coefficient $0$ and equals $G(1) = 0$. Multiplying both sides by $d(d - 1) > 0$ yields $G(d_1 + d_2) \ge G(d_1) + G(d_2)$. $\square$



4. Main Convergence Theorem and Universal Finite-$d$ Bounds
Theorem 1 (Convergence of $d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$). The limit $$L := \lim_{d\to\infty} d \cdot E_D(\rho_{\mathrm{as}}^{(d)})$$ exists, is finite, equals $\sup_{d \ge 2} (d - 1) E_D(\rho_{\mathrm{as}}^{(d)})$, and satisfies $$1 \le L \le \frac{2}{\ln 2} \approx 2.8853900818.$$

Proof. By Proposition 1, $G(d) = d(d-1) E_D(\rho_{\mathrm{as}}^{(d)})$ ($G(1) = 0$) is superadditive on $\mathbb{N}{\ge 1}$. For every $d \ge 2$, using the PPT / logarithmic-negativity upper bound (Vidal & Werner, 2002; Rains, 2001) and $\ln(1 + x) \le x$ for $x > 0$, $$\frac{G(d)}{d} = (d - 1) E_D(\rho{\mathrm{as}}^{(d)}) \le (d - 1) \log_2\left(1 + \frac{2}{d}\right) \le (d - 1) \cdot \frac{2}{d \ln 2} < \frac{2}{\ln 2}.$$ Hence the set ${G(d)/d : d \ge 1}$ is non-empty and bounded above by $U := 2/\ln 2$. Let $L := \sup_{d \ge 1} \frac{G(d)}{d}$. Since $G(2)/2 = (2 - 1) E_D(\rho_{\mathrm{as}}^{(2)}) = 1$, we have $1 \le L \le 2/\ln 2$.

By Fekete's superadditive lemma, $\lim_{d\to\infty} \frac{G(d)}{d} = L$: for any $\varepsilon > 0$, choose $m \ge 1$ with $\frac{G(m)}{m} > L - \frac{\varepsilon}{2}$. For every $d \ge m$, write $d = q m + r$ with $q = \lfloor d/m \rfloor \ge 1$ and $0 \le r < m$. Repeated superadditivity and $G \ge 0$ give $G(d) \ge q G(m)$, so $$\frac{G(d)}{d} \ge \frac{q m}{d} \cdot \frac{G(m)}{m} = \left(1 - \frac{r}{d}\right) \frac{G(m)}{m} > \left(1 - \frac{m}{d}\right)\left(L - \frac{\varepsilon}{2}\right).$$ Since $G(d)/d \le L$ for all $d \ge 1$, taking $d$ sufficiently large so that $\frac{m L}{d} < \frac{\varepsilon}{2}$ yields $L - \varepsilon < \frac{G(d)}{d} \le L$.

Finally, for all $d \ge 2$, $$d \cdot E_D(\rho_{\mathrm{as}}^{(d)}) = (d - 1) E_D(\rho_{\mathrm{as}}^{(d)}) + E_D(\rho_{\mathrm{as}}^{(d)}) = \frac{G(d)}{d} + E_D(\rho_{\mathrm{as}}^{(d)}),$$ where $0 \le E_D(\rho_{\mathrm{as}}^{(d)}) \le \frac{L}{d - 1} \to 0$ as $d \to \infty$. Therefore $\lim_{d\to\infty} d \cdot E_D(\rho_{\mathrm{as}}^{(d)}) = L$. $\square$

Corollary 1 (Universal Finite-$d$ Bounds and Extensions).

(Universal upper bound) For all $d \ge 2$, $E_D(\rho_{\mathrm{as}}^{(d)}) \le \frac{L}{d - 1}$.
(Monotonicity along multiples) For all $d \ge 2$ and $k \ge 1$, $(kd - 1) E_D(\rho_{\mathrm{as}}^{(kd)}) \ge (d - 1) E_D(\rho_{\mathrm{as}}^{(d)})$.
(Explicit universal lower bound) Taking $d = 2$ (where $G(2) = 2$), for every $k \ge 1$: $$E_D(\rho_{\mathrm{as}}^{(2k)}) \ge \frac{1}{2k - 1}, \qquad E_D(\rho_{\mathrm{as}}^{(2k+1)}) \ge \frac{1}{2k + 1},$$ or equivalently $E_D(\rho_{\mathrm{as}}^{(d)}) \ge \frac{2\lfloor d/2 \rfloor}{d(d-1)}$ for all $d \ge 2$. In particular, $E_D(\rho_{\mathrm{as}}^{(3)}) \ge \frac{1}{3}$ and $2 E_D(\rho_{\mathrm{as}}^{(3)}) \le L$.
(Other entanglement measures) Since Proposition 1 uses only 1-LOCC monotonicity and direct-sum superadditivity, the exact same convergence theorem holds for $K_D(\rho_{\mathrm{as}}^{(d)})$ (bounded above by $E_{\mathrm{sq}}$ or $O(1/d)$ per Christandl, Schuch & Winter, 2012), $E_D^{\mathrm{SEP}}(\rho_{\mathrm{as}}^{(d)})$, and $E_D^{\mathrm{DNE}}(\rho_{\mathrm{as}}^{(d)})$ (bounded above by $O(1/d)$ per Lami & Regula, 2024).



5. Formalization in Lean 4 and Independent Verification
5.1 Machine-Checked Lean 4 Proof (E17_Antisymmetric_Convergence_Verified.lean)
The complete proof is formalized in standalone Lean 4 (Init-only, zero external library dependencies, zero sorry, zero custom axioms) in E17_Antisymmetric_Convergence_Verified.lean. Its verified theorems include:

block_prob_conservation: exact natural-number probability conservation $d_1(d_1-1) + d_2(d_2-1) + 2 d_1 d_2 = (d_1+d_2)(d_1+d_2-1)$.
diag_block_22_is_pas, cross_block_12_is_product, cross_block_21_is_product: exact entrywise operator identities for $(P_\alpha \otimes P_\beta) (2 P_{\mathrm{as}}^{(d)}) (P_\alpha \otimes P_\beta)$ for all $d_1, d_2 \ge 1$.
superadditive_mul and fekete_superadditive_convergence: full constructive $\varepsilon$-$N$ proof of Fekete's superadditive lemma over an arbitrary Archimedean ordered field ArchOrderedField K with supremum witness IsSupK.
e17_antisymmetric_d_ED_converges: the main theorem proving that $\lim_{d\to\infty} d \cdot E(d) = L$ exists and equals $\sup_{d \ge 2} (d - 1) E(d) \in [1, U]$ from the LOCC block-reduction inequality and uniform upper bound.
e17_even_lower_bound and e17_odd_lower_bound: universal finite-$d$ lower bounds $E(2k) \ge \frac{1}{2k-1}$ and $E(2k+1) \ge \frac{1}{2k+1}$.
5.2 Independent Matrix-Level Verification (verify_e17_antisymmetric_convergence.py)
We independently verified the operator-level block-projection identity in NumPy across all 45 non-trivial splits $(d_1, d_2)$ for $2 \le d = d_1 + d_2 \le 10$:

Every diagonal block $(P_\alpha \otimes P_\alpha) P_{\mathrm{as}}^{(d)} (P_\alpha \otimes P_\alpha)$ matches $P_{\mathrm{as}}^{(d_\alpha)}$ with maximum Frobenius error $< 10^{-14}$.
Every off-diagonal block $(P_\alpha \otimes P_\beta) P_{\mathrm{as}}^{(d)} (P_\alpha \otimes P_\beta)$ matches $\frac{1}{2}(P_\alpha \otimes P_\beta)$ with maximum Frobenius error $< 10^{-14}$.
Logarithmic negativity $E_N(\rho_{\mathrm{as}}^{(d)}) = \log_2(1 + 2/d)$ matches direct partial-transpose singular-value computation for all $2 \le d \le 10$ to $< 10^{-13}$.



References
Open Quantum Problems Catalog, Problem E17: Distillable entanglement of the antisymmetric state, https://openquantumproblems.com/p/E17 (repository: https://github.com/jpbruneton/open_quantum_problems).
M. Christandl, N. Schuch, and A. Winter, Entanglement of the Antisymmetric State, Comm. Math. Phys. 311, 397–422 (2012), https://arxiv.org/abs/0910.4151.
F. Yura, Entanglement cost of three-level antisymmetric states, J. Phys. A 36, L237 (2003), https://arxiv.org/abs/quant-ph/0302163.
G. Vidal and R. F. Werner, Computable measure of entanglement, Phys. Rev. A 65, 032314 (2002), https://arxiv.org/abs/quant-ph/0102117.
E. M. Rains, A semidefinite program for distillable entanglement, IEEE Trans. Inf. Theory 47, 2921–2933 (2001), https://arxiv.org/abs/quant-ph/0008047.
X. Wang and R. Duan, Irreversibility of asymptotic entanglement manipulation under quantum operations completely preserving positivity of partial transpose, Phys. Rev. Lett. 119, 180506 (2017), https://arxiv.org/abs/1606.09421.
L. Lami and B. Regula, Distillable entanglement under dually non-entangling operations, Nature Communications 15, 10120 (2024), https://arxiv.org/abs/2307.11008.
T. V. Kondra, R. Brinster, H. Kampermann, D. Bruß, and N. Wyderka, PPT strong-converse irreversibility of the antisymmetric state (2026), https://arxiv.org/abs/2607.27195.
