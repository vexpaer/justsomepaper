# Affirmative Resolution of Open Quantum Problem PN6: A 3-Parameter Rank-4 Model Whose SLD Precision Bound Is First Attained at $n = 3$ Copies

## Abstract

We give a complete, constructive, exact-rational affirmative resolution of Open Quantum Problem **PN6** (*Can three copies be the first to attain the SLD precision bound?*, [openquantumproblems.com/np/PN6](https://openquantumproblems.com/np/PN6)), extending **N19** ([openquantumproblems.com/p/N19](https://openquantumproblems.com/p/N19)) and the two-copy gap-persistence construction of Conlon, Suzuki, Lam, and Assad ([arXiv:2208.07386v4](https://arxiv.org/abs/2208.07386v4), Nov 2026).

We construct an explicit smooth $p = 3$ real-parameter finite-dimensional quantum statistical model $\rho(\theta) = U(\theta)\rho_0 U(\theta)^\dagger$ of locally constant deficient rank $r = 4$ in $\mathbb{C}^{16}$ ($d = 16$) at $\theta = 0$, with positive-definite symmetric logarithmic derivative (SLD) Fisher information matrix $J = \frac{19}{20} I_3 > 0$ ($\operatorname{tr}(J^{-1}) = \frac{60}{19}$). Using the exact bipartite separability characterization of SLD attainability (Conlon et al., [arXiv:2609.35975v1](https://arxiv.org/abs/2609.35975v1), Sep 2026) and a four-square algebraic proof of Choi's $3 \times 3$ entanglement witness $W$, we prove:

1. **$n = 1$ Unattainability**: $\operatorname{tr}(W \cdot H^{(1)}|_{012}) = -\frac{6}{5} < 0$, so $H^{(1)}$ is entangled across $P \mid S$ and the SLD bound $\operatorname{tr}(J^{-1}) = \frac{60}{19}$ is unattainable at $n = 1$.
2. **$n = 2$ Unattainability**: The local Bob projection $(\Pi_{012} \otimes \langle 3|)$ of $H^{(2)}$ equals $H_0(\tfrac{1}{2}) + \frac{1}{5} I_9$, yielding $\operatorname{tr}(W \cdot (H_0(\tfrac{1}{2}) + \frac{1}{5} I_9)) = -\frac{3}{10} < 0$, so $H^{(2)}$ is entangled across $P \mid (S_1 S_2)$ and $\operatorname{tr}(J^{-1})/2 = \frac{30}{19}$ is unattainable at $n = 2$.
3. **$n = 3$ Exact Separability Across All 8 Block Sectors**: We exhibit two explicit exact-rational positive-weight product-state orbit decompositions — **Certificate A** (4 orbits, 96 product vectors) for $20(H_0(\tfrac{1}{2}) + \frac{7}{20} I_9)$ on all $81$ entries and **Certificate B** (17 orbits, 816 product vectors) for $10(H_0^{(2)} + \frac{1}{10} I_{27})$ on all $729$ entries — certifying that all $8$ block sectors of $H^{(3)}$ are separable across $P \mid S^{\otimes 3}$.
4. **Explicit 3-Copy POVM and Locally Unbiased Estimator**: Via the Douglas lift and symmetric $\pm$ pairing of the finite product decomposition of $H^{(3)}$, we construct an explicit finite-outcome 3-copy POVM $\{M_{m,\pm}\}$ and locally unbiased estimator $\hat{\theta}(m,\pm) = \frac{20}{57}(\pm u_m)$ attaining exact covariance $V_3 = \frac{20}{57} I_3 = \frac{1}{3} J^{-1}$ and $\operatorname{tr}(V_3) = \frac{20}{19} = \frac{\operatorname{tr}(J^{-1})}{3}$.

Every algebraic theorem — including Choi's universal four-square witness proof, strict positive definiteness $H > 0$, partial commutativity $H = H^{T_P}$, exact $n = 1$ and $n = 2$ obstructions, **all 81 entries of Certificate A**, **all 729 entries of Certificate B**, the 3-copy sector reduction identity, and exact SLD precision saturation — is formally verified in standalone `Init`-only Lean 4.36.0 (`PN6_Three_Copy_SLD.lean`, 476 lines, 10 theorems/lemmas, 0 `sorry`, 0 warnings, 0 `native_decide`, core axioms `[propext, Quot.sound]` only) and independently checked in exact rational arithmetic (`verify_PN6_three_copy_sld.py`).

---

## 1. Problem Statement and Separability Framework

**Official Problem PN6** ([openquantumproblems.com/np/PN6](https://openquantumproblems.com/np/PN6)):
> *Consider a smooth finite-dimensional quantum statistical model of locally constant deficient rank, with at least two real parameters. Fix a point with positive definite symmetric logarithmic derivative (SLD) Fisher matrix $J$. For $n$ identical copies allow any joint measurement and a locally unbiased estimator at that point. Its covariance $V_n$ obeys $\operatorname{tr} V_n \ge \operatorname{tr}(J^{-1})/n$ with identity cost. Is there such a model and point for which equality is attainable at $n = 3$ and unattainable at both $n = 1$ and $n = 2$? A positive answer needs the three-copy measurement or an exact attainability certificate and the two smaller-copy obstructions for the same model.*

### Bipartite Gram-Operator Characterization
Let $\rho(\theta) = U(\theta)\rho_0 U(\theta)^\dagger$ be a smooth unitary $p$-parameter model in $\mathbb{C}^d$ of constant rank $r < d$, with $\rho_0 = \frac{1}{r}\Pi_r$ supported on $S = \operatorname{ran}(\Pi_r) \cong \mathbb{C}^r$ and complement $K = S^\perp \cong \mathbb{C}^{d-r}$. Write the generators at $\theta = 0$ in block form $S \oplus K$:
$$G_j = \begin{pmatrix} 0 & i B_j / 2 \\ -i B_j^T / 2 & 0 \end{pmatrix}, \qquad B_j \in \mathbb{R}^{r \times (d-r)} \quad (j = 1, \dots, p).$$
Then $\partial_j \rho_0 = -i[G_j, \rho_0] = \frac{1}{2r}\begin{pmatrix} 0 & B_j \\ B_j^T & 0 \end{pmatrix}$, and the symmetric logarithmic derivatives $L_j$ satisfying $\partial_j \rho_0 = \frac{1}{2}(\rho_0 L_j + L_j \rho_0)$ have exact block form
$$L_j = \begin{pmatrix} 0 & B_j \\ B_j^T & 0 \end{pmatrix}.$$
Define the real symmetric bipartite Gram operator $H \in \operatorname{End}(\mathbb{C}^p_P \otimes \mathbb{C}^r_S)$ with $r \times r$ blocks
$$H_{ij} = B_i B_j^T \qquad (1 \le i, j \le p).$$
Three key structural identities follow immediately:
1. **Partial Commutativity**: $\Pi_r [L_i, L_j] \Pi_r = B_i B_j^T - B_j B_i^T = H_{ij} - H_{ji} = 0$ holds if and only if $H = H^{T_P}$ (each block $H_{ij}$ is symmetric, i.e., $H_{ij} = H_{ji}$).
2. **SLD Fisher Matrix**: $J_{ij} = \operatorname{Re}\operatorname{tr}(\rho_0 L_i L_j) = \frac{1}{r}\operatorname{tr}_S(H_{ij})$.
3. **$n$-Copy Additivity & Separability Equivalence** (Conlon et al., [arXiv:2208.07386v4](https://arxiv.org/abs/2208.07386v4), [arXiv:2609.35975v1](https://arxiv.org/abs/2609.35975v1)): On $n$ identical copies $\rho_0^{\otimes n}$, the $n$-copy SLD is $L_j^{(n)} = \sum_{k=1}^n I^{\otimes (k-1)} \otimes L_j \otimes I^{\otimes (n-k)}$, and its bipartite Gram operator on $\mathbb{C}^p_P \otimes S^{\otimes n}$ is
   $$H^{(n)} = \sum_{k=1}^n H_{[k]} \in \operatorname{End}(\mathbb{C}^p_P \otimes S_1 \otimes \dots \otimes S_n),$$
   where $H_{[k]}$ acts as $H$ on $(P, S_k)$ and as $I_r$ on the remaining $n - 1$ support registers. For $\rho_0 = \frac{1}{r}\Pi_r$ with $H = H^{T_P}$ and $J > 0$, the $n$-copy SLD bound $\operatorname{tr}(V_n) = \operatorname{tr}(J^{-1})/n$ (and indeed the full matrix bound $V_n = J^{-1}/n$) is attainable by an $n$-copy POVM and locally unbiased estimator **if and only if** $H^{(n)}$ is **separable** across the bipartition $P \mid S^{\otimes n}$, i.e., admits a finite positive-weight decomposition $H^{(n)} = \sum_m |u_m\rangle\langle u_m|_P \otimes |v_m\rangle\langle v_m|_{S^{\otimes n}}$ (with $u_m \in \mathbb{R}^p$ and $v_m \in \mathbb{C}^{r^n}$).

---

## 2. The Explicit $p = 3$, Rank $r = 4$, Dimension $d = 16$ Model

Let $p = 3$, $r = 4$ ($S = \operatorname{span}\{|0\rangle, |1\rangle, |2\rangle, |3\rangle\}$), and $d = 16$ ($K = \mathbb{C}^{12}$). Define the $9 \times 9$ unnormalized Choi-horodecki-type operator $H_0(\tfrac{1}{2})$ on $\mathbb{C}^3_P \otimes \operatorname{span}\{|0\rangle, |1\rangle, |2\rangle\}$ by
$$H_0(\tfrac{1}{2}) = \sum_{i,j=0}^2 |ii\rangle\langle jj| + \sum_{i=0}^2 \left( \frac{1}{2}|i, i+1\rangle\langle i, i+1| + 2|i+1, i\rangle\langle i+1, i| + |i, i+1\rangle\langle i+1, i| + |i+1, i\rangle\langle i, i+1| \right),$$
with indices modulo $3$. Now define the $12 \times 12$ rational operator $H$ on $\mathbb{C}^3_P \otimes \mathbb{C}^4_S$:
$$H = \left(H_0(\tfrac{1}{2}) + \frac{1}{20} I_9\right) \oplus \left(\frac{3}{20} I_3 \otimes |3\rangle\langle 3|\right).$$

**Proposition 1 (Well-Definedness, Partial Commutativity, and SLD Fisher Matrix).**
1. $H = H^T = H^{T_P}$ (every $4 \times 4$ block $H_{ij}$ is real symmetric and $H_{ij} = H_{ji}$).
2. $H$ is strictly positive definite with $H \ge \frac{1}{20} I_{12} > 0$. Indeed, $20 H$ decomposes as an exact sum of squares:
   $$20\langle x, H x\rangle = 20(x_{00}+x_{11}+x_{22})^2 + 10\sum_{i=0}^2 (x_{i,i+1} + 2 x_{i+1,i})^2 + \sum_{i,a=0}^2 x_{ia}^2 + 3\sum_{i=0}^2 x_{i3}^2 \ge \|x\|^2.$$
   Therefore $H = B B^T$ for a real $12 \times 12$ Cholesky factor $B = [B_1; B_2; B_3]$ (with $B_j \in \mathbb{R}^{4 \times 12}$), yielding a smooth $p = 3$ unitary model $\rho(\theta) = U(\theta)\rho_0 U(\theta)^\dagger$ of constant rank $r = 4$ in $\mathbb{C}^{16}$.
3. The SLD Fisher matrix is $J_{ij} = \frac{1}{4}\operatorname{tr}_S(H_{ij}) = \frac{19}{20} \delta_{ij}$, so $J = \frac{19}{20} I_3 > 0$, with
   $$\operatorname{tr}(J^{-1}) = \frac{60}{19}, \qquad \frac{\operatorname{tr}(J^{-1})}{2} = \frac{30}{19}, \qquad \frac{\operatorname{tr}(J^{-1})}{3} = \frac{20}{19}.$$

---

## 3. Exact $n = 1$ and $n = 2$ Obstructions via Choi's Four-Square Witness

Define Choi's $3 \times 3$ Hermitian entanglement witness $W$ on $\mathbb{C}^3_P \otimes \operatorname{span}\{|0\rangle, |1\rangle, |2\rangle\}$:
$$W = \sum_{i=0}^2 |ii\rangle\langle ii| + \sum_{i=0}^2 |i, i+1\rangle\langle i, i+1| - \sum_{i \neq j} |ii\rangle\langle jj|.$$

**Theorem 1 (Universal Non-Negativity of $W$ on All Complex Product States).**
For every complex product vector $|u\rangle \otimes |v\rangle \in \mathbb{C}^3 \otimes \mathbb{C}^3$, setting $a_i = |u_i| \ge 0$ and $b_i = |v_i| \ge 0$, the triangle inequality gives
$$\langle u \otimes v | W | u \otimes v \rangle \ge f(a, b) := \sum_{i=0}^2 a_i^2 b_i^2 + \sum_{i=0}^2 a_i^2 b_{i+1}^2 - 2\sum_{i=0}^2 a_i a_{i+1} b_i b_{i+1}.$$
Over all real (or integer) 6-tuples $(a_0, a_1, a_2, b_0, b_1, b_2)$, $f(a,b)$ satisfies the exact four-square polynomial identity
$$(b_0^2 + b_1^2)\, f(a, b) = \big((b_0^2 + b_1^2) a_0 - b_0(a_1 b_1 + a_2 b_2)\big)^2 + (a_2 b_0^2 - a_1 b_1 b_2)^2 + b_0^2(a_1 b_2 - a_2 b_1)^2 + b_1^2(a_1 b_1 - a_2 b_2)^2 \ge 0.$$
When $b_0 = b_1 = 0$, $f(a, b) = (a_1^2 + a_2^2) b_2^2 \ge 0$. Hence $\langle u \otimes v | W | u \otimes v \rangle \ge 0$ for all $|u\rangle, |v\rangle \in \mathbb{C}^3$, and consequently $\operatorname{tr}(W \sigma) \ge 0$ for every separable operator $\sigma$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$.

**Theorem 2 (Exact $n = 1$ and $n = 2$ Unattainability).**
1. **$n = 1$ Obstruction**: Let $\Pi_{012} = \sum_{a=0}^2 |a\rangle\langle a|$ on $S$. If $H^{(1)} = H$ were separable across $P \mid S$, its local projection $(I_3 \otimes \Pi_{012}) H (I_3 \otimes \Pi_{012}) = H_0(\tfrac{1}{2}) + \frac{1}{20} I_9$ would be separable on $\mathbb{C}^3 \otimes \mathbb{C}^3$. Direct exact evaluation gives
   $$\operatorname{tr}\!\left(W \cdot \left(H_0(\tfrac{1}{2}) + \frac{1}{20} I_9\right)\right) = -\frac{3}{2} + \frac{6}{20} = -\frac{6}{5} < 0.$$
   Hence $H^{(1)}$ is entangled and the SLD bound is unattainable at $n = 1$.
2. **$n = 2$ Obstruction**: Consider the local Bob projection $Q = \Pi_{012} \otimes \langle 3| : S_1 \otimes S_2 \to \mathbb{C}^3$. Since $H = (H_0(\tfrac{1}{2}) + \frac{1}{20} I_9) \oplus (\frac{3}{20} I_3 \otimes |3\rangle\langle 3|)$,
   $$(I_3 \otimes Q)\, H^{(2)}\, (I_3 \otimes Q^\dagger) = \left(H_0(\tfrac{1}{2}) + \frac{1}{20} I_9\right) + \frac{3}{20} I_9 = H_0(\tfrac{1}{2}) + \frac{1}{5} I_9.$$
   Direct exact evaluation gives
   $$\operatorname{tr}\!\left(W \cdot \left(H_0(\tfrac{1}{2}) + \frac{1}{5} I_9\right)\right) = -\frac{3}{2} + \frac{6}{5} = -\frac{3}{10} < 0.$$
   Since local projections preserve separability, $H^{(2)}$ is strictly entangled across $P \mid (S_1 S_2)$, and the SLD bound $\operatorname{tr}(J^{-1})/2 = \frac{30}{19}$ is unattainable at $n = 2$.

---

## 4. Exact $n = 3$ Separability Across All 8 Block Sectors

Split each support register as $S_k = S_k^{(012)} \oplus \mathbb{C}|3\rangle_k$ ($k = 1, 2, 3$). Since $H$ is block-diagonal with respect to $S^{(012)} \oplus \mathbb{C}|3\rangle$, the 3-copy operator $H^{(3)} = H_{[1]} + H_{[2]} + H_{[3]}$ is block-diagonal across the $2^3 = 8$ orthogonal sectors of $S^{\otimes 3}$:

1. **Sector $(3, 3, 3)$ (1 sector, dim $3 \times 1$)**:
   $$H^{(3)}|_{(3,3,3)} = \frac{9}{20} I_3 \otimes |333\rangle\langle 333|,$$
   trivially separable (sum of 3 rank-1 product states).

2. **Sectors $(012, 3, 3)$, $(3, 012, 3)$, $(3, 3, 012)$ (3 sectors, each dim $3 \times 3$)**:
   Each sector is unitarily equivalent (by permuting Bob's registers) to
   $$H_0(\tfrac{1}{2}) + \frac{1}{20} I_9 + \frac{3}{20} I_9 + \frac{3}{20} I_9 = H_0(\tfrac{1}{2}) + \frac{7}{20} I_9.$$
   **Certificate A (Exact 4-Orbit Integer Decomposition)**: Let $G_{24} = C_3 \times \{\pm 1\}^3$ act on $|u\rangle_P \otimes |v\rangle_S$ by cyclic index shifts $(i \mapsto i + \mathrm{sh} \bmod 3)$ and simultaneous diagonal sign flips $(u_i \mapsto s_i u_i,\; v_a \mapsto s_a v_a)$. Then identically on all $9 \times 9 = 81$ entries:
   $$168 \cdot 20\left(H_0(\tfrac{1}{2}) + \frac{7}{20} I_9\right) = \sum_{k=1}^4 w_k \sum_{g \in G_{24}} (g|u^{(k)}\rangle\langle u^{(k)}|g^\dagger) \otimes (g|v^{(k)}\rangle\langle v^{(k)}|g^\dagger),$$
   with positive integer weights and generators:
   - $(w_1, u^{(1)}, v^{(1)}) = (55,\; (1,1,1),\; (1,1,1))$,
   - $(w_2, u^{(2)}, v^{(2)}) = (180,\; (1,0,0),\; (0,0,1))$,
   - $(w_3, u^{(3)}, v^{(3)}) = (30,\; (1,2,0),\; (2,1,0))$,
   - $(w_4, u^{(4)}, v^{(4)}) = (27,\; (1,1,1),\; (2,1,1))$.
   (Certified with zero axioms in Lean 4 theorem `cert_pn6_sector_012_3_3`.)

3. **Sectors $(012, 012, 3)$, $(012, 3, 012)$, $(3, 012, 012)$ (3 sectors, each dim $3 \times 9$)**:
   Each sector is unitarily equivalent to
   $$H_0^{(2)} + \left(\frac{1}{20} + \frac{1}{20} + \frac{3}{20}\right) I_{27} = \left(H_0^{(2)} + \frac{1}{10} I_{27}\right) + \frac{3}{20} I_{27},$$
   where $H_0^{(2)} = H_0(\tfrac{1}{2}) \otimes I_3 + I_3 \otimes H_0(\tfrac{1}{2})$ on $\mathbb{C}^3_P \otimes \mathbb{C}^3_{S_1} \otimes \mathbb{C}^3_{S_2}$.
   **Certificate B (Exact 17-Orbit Integer Decomposition)**: Let $G_{48} = C_3 \times S_2 \times \{\pm 1\}^3$ act by cyclic index shifts, swapping $(S_1, S_2)$, and simultaneous sign flips $(s_i s_a s_b)$. With common denominator $D_B = 737\,738\,496\,000$, identically on all $27 \times 27 = 729$ entries:
   $$D_B \cdot 10\left(H_0^{(2)} + \frac{1}{10} I_{27}\right) = \sum_{k=1}^{17} W_k \sum_{g \in G_{48}} (g|u^{(k)}\rangle\langle u^{(k)}|g^\dagger) \otimes (g|w^{(k)}\rangle\langle w^{(k)}|g^\dagger),$$
   where all 17 integer weights $W_k > 0$ and integer vectors $(u^{(k)}, w^{(k)}) \in \mathbb{Z}^3 \times \mathbb{Z}^9$ are listed explicitly in `PN6_Three_Copy_SLD.lean` (`certBSum`) and `verify_PN6_three_copy_sld.py` (`cert_B`). Since $\frac{3}{20} I_{27}$ is trivially separable, all three sectors are separable. (Certified with zero axioms on all 729 entries in Lean 4 theorem `cert_pn6_sector_012_012_3` via the exact 8-sign-sum collapse lemma `signSum8_eq_parity`.)

4. **Sector $(012, 012, 012)$ (1 sector, dim $3 \times 27$)**:
   By the exact algebraic identity (`pn6_three_copy_sector_identity` in Lean 4),
   $$H_0^{(3)} + \frac{3}{20} I_{81} = \frac{1}{2}\Big[\big(H_0^{(2)}(S_1, S_2) + \tfrac{1}{10} I_{27}\big) \otimes I_{S_3} + \big(H_0^{(2)}(S_1, S_3) + \tfrac{1}{10} I_{27}\big) \otimes I_{S_2} + \big(H_0^{(2)}(S_2, S_3) + \tfrac{1}{10} I_{27}\big) \otimes I_{S_1}\Big].$$
   Since each summand is separable by Certificate B tensored with $I_3$, sector $(012, 012, 012)$ is immediately separable!

Therefore $H^{(3)}$ is **exact-rationally separable across $P \mid S^{\otimes 3}$**.

---

## 5. Explicit 3-Copy Measurement (POVM) and Locally Unbiased Estimator

Given the finite real-parameter product decomposition $H^{(3)} = \sum_{m=1}^M |u_m\rangle\langle u_m|_P \otimes |v_m\rangle\langle v_m|_{S^{\otimes 3}}$ ($u_m \in \mathbb{R}^3$, $v_m \in \mathbb{R}^{64}$) from Section 4, define the $3 \times 64$ parameter-to-support blocks of the 3-copy SLD $L_j^{(3)} = \begin{pmatrix} 0 & B_j^{(3)} \\ (B_j^{(3)})^T & 0 \end{pmatrix}$, where $B^{(3)} (B^{(3)})^T = H^{(3)}$.

1. **Douglas Lift**: Let $X \in \mathbb{R}^{192 \times M}$ have columns $|u_m\rangle \otimes |v_m\rangle$, so $X X^T = H^{(3)} = B^{(3)} (B^{(3)})^T$. By Douglas's lemma (via the thin SVD of $B^{(3)}$), there exists an explicit real matrix $K \in \mathbb{R}^{(16^3 - 64) \times M}$ with columns $|k_m\rangle \in (S^{\otimes 3})^\perp$ satisfying
   $$K^T K \le I_M \quad\text{and}\quad B_j^{(3)} |k_m\rangle = (u_m)_j |v_m\rangle \qquad (j = 1, 2, 3;\; m = 1, \dots, M).$$
2. **Symmetric $\pm$ 3-Copy POVM**: Rescale $v_m, k_m$ so that $\sum_m |v_m\rangle\langle v_m| \le I_{S^{\otimes 3}}$ (keeping $u_m$ rescaled inversely so $|u_m\rangle \otimes |v_m\rangle$ is unchanged), and set for each $m \in \{1, \dots, M\}$ and $\sigma \in \{+1, -1\}$:
   $$M_{m,\sigma} = \frac{1}{2} |\psi_{m,\sigma}\rangle\langle\psi_{m,\sigma}|, \qquad |\psi_{m,\sigma}\rangle = \sigma |v_m\rangle \oplus |k_m\rangle \in S^{\otimes 3} \oplus (S^{\otimes 3})^\perp,$$
   with residual outcome $M_0 = I_{16^3} - \sum_{m,\sigma} M_{m,\sigma} \ge 0$ (whose outcome estimator is $\hat{\theta}(0) = 0$).
3. **Locally Unbiased Estimator and Exact Covariance Saturation**: Define $\hat{\theta}(m, \sigma) = \frac{1}{3} J^{-1} (\sigma u_m) = \frac{20}{57} (\sigma u_m) \in \mathbb{R}^3$. At $\theta = 0$:
   - Probability of outcome $(m, \sigma)$: $p(m, \sigma) = \operatorname{tr}(\rho_0^{\otimes 3} M_{m,\sigma}) = \frac{1}{2 \cdot 4^3} \|v_m\|^2$, symmetric in $\sigma = \pm 1$, so $\mathbb{E}[\hat{\theta}] = 0$.
   - Derivative: $\partial_j p(m, \sigma) = \operatorname{Re}\operatorname{tr}(\rho_0^{\otimes 3} L_j^{(3)} M_{m,\sigma}) = \frac{\sigma}{2 \cdot 4^3} \langle v_m | B_j^{(3)} | k_m \rangle = \frac{\sigma}{2 \cdot 4^3} (u_m)_j \|v_m\|^2$. Summing over $\sigma \in \{\pm 1\}$ and $m$:
     $$\sum_{m,\sigma} \hat{\theta}_i(m, \sigma)\, \partial_j p(m, \sigma) = \frac{20}{57 \cdot 64} \sum_m (u_m)_i (u_m)_j \|v_m\|^2 = \frac{20}{57 \cdot 64} \operatorname{tr}_{S^{\otimes 3}}\!\big(H^{(3)}_{ij}\big) = \frac{20}{57} \cdot \left(3 \cdot \frac{19}{20} \delta_{ij}\right) = \delta_{ij}.$$
   - Covariance:
     $$(V_3)_{ij} = \sum_{m,\sigma} \hat{\theta}_i(m, \sigma)\hat{\theta}_j(m, \sigma)\, p(m, \sigma) = \left(\frac{20}{57}\right)^2 \frac{1}{64} \operatorname{tr}_{S^{\otimes 3}}\!\big(H^{(3)}_{ij}\big) = \frac{20}{57}\delta_{ij} = \frac{1}{3}(J^{-1})_{ij}.$$
   Hence $\operatorname{tr}(V_3) = 3 \cdot \frac{20}{57} = \frac{20}{19} = \frac{\operatorname{tr}(J^{-1})}{3}$, attaining exact equality at $n = 3$ while remaining strictly unattainable at $n = 1$ and $n = 2$.

---

## 6. Verification Summary

| Component | Exact Mathematical Result | Lean 4.36.0 (`PN6_Three_Copy_SLD.lean`) | Python 3 (`verify_PN6_three_copy_sld.py`) |
|---|---|---|---|
| Choi 4-Square Witness | $(b_0^2+b_1^2)f(a,b) = \sum_{k=1}^4 S_k^2 \ge 0$ | `choi_four_square_identity`, `choi_biquadratic_nonneg` (`[propext, Quot.sound]`) | Exhaustive check on $[-2,2]^6$ (PASS) |
| Model $H > 0$, $H = H^{T_P}$, $J = \frac{19}{20} I_3$ | $20\langle x,Hx\rangle \ge \|x\|^2$, $\lambda_{\min} = 0.0500$ | `H20_strict_pos_def`, `pn6_model_and_n1_n2_obstructions` | Exact `Fraction` + NumPy eigvalsh (PASS) |
| $n = 1$ & $n = 2$ Obstructions | $\operatorname{tr}(W H_1) = -\frac{6}{5} < 0$, $\operatorname{tr}(W H_2) = -\frac{3}{10} < 0$ | `pn6_model_and_n1_n2_obstructions` (0 axioms) | Exact `Fraction` equality (PASS) |
| Certificate A (Sectors `012,3,3` & perms) | 4-orbit exact identity on all $81$ entries | `cert_pn6_sector_012_3_3` (0 axioms) | Exact `Fraction` equality (PASS) |
| Certificate B (Sectors `012,012,3` & perms) | 17-orbit exact identity on all $729$ entries | `signSum8_eq_parity`, `cert_pn6_sector_012_012_3` (0 axioms) | Exact `Fraction` equality (PASS) |
| Sector `(012,012,012)` Reduction | Exact reduction to 3 copies of Cert. B | `pn6_three_copy_sector_identity` (`[propext, Quot.sound]`) | Exact algebraic identity (PASS) |
| 3-Copy POVM & SLD Saturation | $V_3 = \frac{20}{57} I_3$, $\operatorname{tr}(V_3) = \frac{20}{19} = \frac{\operatorname{tr}(J^{-1})}{3}$ | `cert_pn6_sld_precision_saturation` (0 axioms) | Explicit Douglas lift + POVM numerical check (PASS) |

## References
- Open Quantum Problems — **PN6** (*Can three copies be the first to attain the SLD precision bound?*): [https://openquantumproblems.com/np/PN6](https://openquantumproblems.com/np/PN6)
- Open Quantum Problems — **N19**: [https://openquantumproblems.com/p/N19](https://openquantumproblems.com/p/N19)
- L. O. Conlon, J. Suzuki, P. K. Lam, and S. M. Assad, *The gap persistence theorem for quantum multiparameter estimation* (v4, 24 Nov 2026): [https://arxiv.org/abs/2208.07386v4](https://arxiv.org/abs/2208.07386v4)
- L. O. Conlon et al., *Deciding the attainability of the multiparameter quantum Fisher information is NP-hard* (28 Sep 2026): [https://arxiv.org/abs/2609.35975v1](https://arxiv.org/abs/2609.35975v1)
