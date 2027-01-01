# Complete Unconditional Elimination of Multiplier $k = 7$ ($|X| = |Y| = 133$) for Fuglede's Spectral Set Conjecture in $\mathbb{F}_{19}^3$ (v5 Audit-Hardened)

**Formalization Status**: **Unformalized / 未形式化** (no Lean 4 formalization; no CI badge claimed). All numerical bounds are verified live from C++17 source (`-O3 -std=c++17 -Wall -Wextra -Werror`) and exact rational arithmetic (`fractions.Fraction`) with zero preset constants by `verify_k7_complete_elimination_end_to_end.py`.  
**Fixed Prior Commit (`vexpaer/justsomepaper` `main`)**:
- `b87bafca01470b835b7ee0d546d0c1d585a59313` (`papers/fuglede-f19-intermediate-multipliers/full-layer-parabolic-rigidity/`)

**Exact Scope Note (v4/v5 Correction)**: This archive proves **strictly $k = 7$ ($|X| = |Y| = 133$)** unconditionally and does **not** deduce $k = 12$ ($|S| = 228$) from full-space complementation $S \mapsto \mathbb{F}_{19}^3 \setminus S$ (since $19^3 - 133 = 6726 \neq 228$; $k = 12$ was eliminated directly in our earlier merged work).

**v5 Audit Hardening Summary** (superseding v1–v4; all `.cpp`/`.py` source files byte-for-byte identical to `dot`-verified v4):
1. **Complete per-package `SHA256SUMS.txt` & pinned prior commit**: Regenerated `SHA256SUMS.txt` covering all 11 source/doc files in this archive and pinned the exact 40-char prior commit SHA above.
2. **Zero $d = 9$ Integrality Assumption**: At $d = 9$ (slice polynomial degree $j = 9$), $z(u) = e(u)/(2p)$ is *not* assumed to be an integer (since $\sum_t f(t)^2 \equiv -a_9^2 \not\equiv 0 \pmod{19}$ yields denominator $19$). All $d = 9$ bounds use exact rational arithmetic in $\frac{1}{19}\mathbb{Z}_{\ge 0}$ via elementary degree-9 root caps ($m_{\min}(9) = 5/19$, $z_{\mathrm{cap}13}(9) = 375/19$, $z_{\mathrm{univ}}(9) = 708/19$).
3. **Unconditional $d \ge 9 \implies f \le 1$ (Zero Double-Line Casework)**: `check_k7_d9_two_full_normals.cpp` exhaustively verifies all $\binom{19}{7} = 50{,}388$ $7$-subsets ($154$ affine orbits, $23{,}716$ ordered pairs) at $\deg(H_0) \le 3$ ($d \ge 9$), finding $57$ valid $7 \times 7$ matrices, all with `max_balanced_slopes = 0`. By Peng–Wu Section 2 (`Z_S` is a blocking set in $\mathbb{P}^2(\mathbb{F}_{19})$), $f_X, f_Y \le 1$ holds unconditionally across all $d \ge 9$, eliminating all $f \ge 2$ branches.
4. **Strict Dual-Space Separation & Explicit Verifier Derivations**: Added **Appendix A** proving step-by-step every algebraic inequality implemented in `verify_k7_complete_elimination_end_to_end.py` (`get_UX` disjoint-union LP, `w_s`/`w_c`, `cap_exc_X`/`lX_short`, `BY_lb`/`BX_lb`, and `exact_z_deg_cap` at $d = 9$).

---

## 1. Setup, Dual-Space Convention, and Peng–Wu Framework

Let $p = 19$, $V = \mathbb{F}_{19}^3$, $V^* = (\mathbb{F}_{19}^3)^*$, and let $(X, Y) \subset V \times V^*$ be a spectral pair with $|X| = |Y| = N = k p = 133$ ($k = 7$, $r = p - k = 12$). Set:
$$Q_0 = p^2 + p + 1 = 381, \quad M = p k r = 1596, \quad T = N(p^2 - k) = 47082, \quad P = N(N - 1) = 17556,$$
$$H = \frac{k r}{2} = 42, \quad W = \frac{p^2 - k}{p - k} = \frac{354}{12} = \frac{59}{2}.$$
For any hyperplane normal $u \in \mathbb{P}(V^*)$ (resp. $v \in \mathbb{P}(V)$), let $n_t(u) = |X \cap H_{u, t}|$ ($t \in \mathbb{F}_{19}$), integer energy $e_X(u) = \sum_{t=0}^{18} (n_t(u) - k)^2 \in 2\mathbb{Z}_{\ge 0}$, and normalized energy $z_X(u) = e_X(u) / (2p) \in \frac{1}{19}\mathbb{Z}_{\ge 0}$.
- $Z_X = \{u \in \mathbb{P}(V^*) : e_X(u) = 0\}$ is the balanced normal set of $X$, and $B_X = \mathbb{P}(V^*) \setminus Z_X$.
- Symmetrically, $Z_Y \subset \mathbb{P}(V)$ and $B_Y = \mathbb{P}(V) \setminus Z_Y$.
- For $v \in \mathbb{P}(V)$, $K_v = \{u \in \mathbb{P}(V^*) : u \perp v\}$ is the dual projective line in $\mathbb{P}(V^*)$; symmetrically $K_u \subset \mathbb{P}(V)$ for $u \in \mathbb{P}(V^*)$.

By Peng–Wu (`hexagon:2612.01266v1`, Section 2):
1. **Unconditional Line Cap**: Every affine line in $V$ (resp. $V^*$) intersects $X$ (resp. $Y$) in at most $h = \min(k, p - k) = 7$ points.
2. **Blocking Set Property**: $Z_X \subset \mathbb{P}(V^*)$ and $Z_Y \subset \mathbb{P}(V)$ are blocking sets (every projective line $K_v \subset \mathbb{P}(V^*)$ meets $Z_X$, and every $K_u \subset \mathbb{P}(V)$ meets $Z_Y$).
3. **Orthogonal Pencil Identity**: For every $v \in B_Y$, $\sum_{u \in K_v \cap B_X} z_X(u) = H = 42$, and globally $\sum_{u \in B_X} z_X(u) = W \cdot H = 1239$.
4. **Moment Degree**: Let $d_X$ be the minimal degree of a non-vanishing homogeneous moment polynomial $P_{X, d_X}(u) = \sum_{x \in X} (u \cdot x)^{d_X} \pmod{19}$. Then $2 \le d_X \le 18$, and by Peng–Wu Theorem 2(a), $d_X, d_Y \ge k + 2 = 9$. Every $u \in B_X$ has a slice polynomial $f_u(t) \equiv n_t(u) \pmod{19}$ of degree $j \le 18 - d_X$.
5. **Cauchy–Schwarz Inequality (Peng–Wu (2.1))**: Defining $V_X(v) = \sum_{u \in K_v \cap B_X} z_X(u)^2$ for $v \in B_Y$ and $U_X = \sum_{v \in B_Y} \frac{z_Y(v)}{H} V_X(v)$,
   $$|Z_Y| \ge d_{\mathrm{lb}}(U_X) := \left\lceil \frac{P^2}{\frac{4 p^3 U_X + T^2 - Q_0 M^2 - 2 p M P}{p^2}} \right\rceil.$$
6. **Full Normals**: $F_X = \{u \in B_X : n_t(u) \in \{0, p\}\}$ ($f_X = |F_X|$), where $u \in F_X \iff z_X(u) = H = 42$. Let $m$ be the number of orthogonal pairs $(u, v) \in F_X \times F_Y$ with $u \perp v$, and set $a = f_X - m$, $b = f_Y - m$. By Parabolic Rigidity (Theorem R3, merged `b87bafca01470b835b7ee0d546d0c1d585a59313`), $d_X \ge k + 6 = 13 \implies f_X = 0$.

---

## 2. Theorem 1: Unconditional $d \ge 9 \implies f \le 1$ (Peng–Wu Blocking Set)

**Theorem 1**. *For either side $S$ of a spectral pair with $k=7$ at $p=19$, if $d_S\ge9$ then $f_S\le1$.*

**Proof**. Suppose one side $S \subset \mathbb{F}_{19}^3$ ($|S| = 133$, $d_S \ge 9$) has two distinct full normals $u_1, u_2 \in F_S$. Choose coordinates so $u_1 = (1, 0, 0)$ and $u_2 = (0, 1, 0)$, and let $I, J \subset \mathbb{F}_{19}$ ($|I| = |J| = 7$) be the projections onto the first two coordinates. Let $M_{r, c} = |S \cap \{(x_r, y_c, z) : z \in \mathbb{F}_{19}\}| \in \{0, \dots, 7\}$ (by the unconditional line cap $h = 7$). Then every row and column of $M$ sums to $19$, and since $d_S \ge 9$, $\sum_{r, c} M_{r, c} x_r^a y_c^b \equiv 0 \pmod{19}$ for all $a + b \le 8$. Equivalently, the bivariate interpolation polynomial $H_0(x, y)$ encoding $M_{r, c}$ via Lagrange denominators $g_I'(x_r) g_J'(y_c)$ satisfies $\deg(H_0) \le 2k - 2 - d_S \le 3$.

`check_k7_d9_two_full_normals.cpp` exhaustively partitions all $\binom{19}{7} = 50{,}388$ $7$-subsets of $\mathbb{F}_{19}$ into $154$ affine orbits and checks all $154^2 = 23{,}716$ ordered orbit pairs $(I, J)$ over all $\deg(H_0) \le 3$ polynomials. Exactly $57$ valid $7 \times 7$ non-negative integer matrices exist, and **all $57$ have `max_balanced_slopes = 0`** (no slope $\lambda \in \mathbb{F}_{19}^*$ gives a balanced projection $x + \lambda y$). Hence the projective line spanned by $u_1, u_2$ in $\mathbb{P}(V^*)$ contains **zero** balanced normals of $S$, contradicting the Peng–Wu Section 2 blocking-set property of $Z_S$. $\blacksquare$

---

## 3. Exact $h = 7$ Planar Direction Caps and Univariate Bounds

### 3.1 Planar Caps (`max_planar_h7_D9_to_13.cpp`)
For $u \in B_X$ whose dual line $K_u \subset \mathbb{P}(V)$ is **not** a linear factor of $P_{Y, d_Y}$, Bézout's theorem gives $|K_u \cap Z_Y| \le d_Y$, so every affine slice $X \cap H_{u, t}$ determines at most $d_Y$ directions in $AG(2, 19)$ (avoiding at least $20 - d_Y$ directions) with line cap $h = 7$. Exhaustive $PGL(2, 19)$-orbit maximum-clique enumeration in `max_planar_h7_D9_to_13.cpp` proves:
$$D = 9 \implies \mathrm{cap} = 13, \quad D = 10 \implies \mathrm{cap} = 13, \quad D = 11 \implies \mathrm{cap} = 14, \quad D = 12 \implies \mathrm{cap} = 14, \quad D = 13 \implies \mathrm{cap} = 14.$$

### 3.2 Univariate Energy Bounds: Exact Integers ($d \ge 10$) vs. Exact Rationals ($d = 9$)
- **For $d \ge 10$ ($j \le 8$)**: Every $u \in B_S$ has slice polynomial $f(t)$ of degree $j \le 8$, so $\deg(f^2) \le 16 < 18$, hence $\sum_{t=0}^{18} f(t)^2 \equiv 0 \pmod{19}$ and $z(u) = e(u)/(2p) \in \mathbb{Z}_{\ge 1}$ is **rigorously an exact integer**. Live exhaustive C++17 scans (`scan_profiles_p19.cpp`, `scan_j3_6_cap_k7.cpp`, `scan_j1_7_cap_k7.cpp`, `scan_j8_cap_k7.cpp`) prove:
  - $j = 1$ is empty; $j = 2$ has realized $z \in \{10, 13, 16\}$, which cannot partition $H = 42$ into $L \ge 4$ parts, so $d \le 15$ and every non-full-normal pencil has length $L \ge a_{\min} = 5$.
  - $m_{\min}(15, 14, 13, 12, 11, 10) = (6, 5, 4, 3, 2, 1)$.
  - $z_{\mathrm{univ}}(15, 14, 13, 12, 11, 10) = (20, 23, 27, 29, 30, 33)$.
  - Under $\mathrm{cap} \le 13$: $z_{\mathrm{cap}13}(14, 13, 12, 11, 10) = (12, 12, 15, 15, 17)$.
  - Under $\mathrm{cap} \le 14$: $z_{\mathrm{cap}14}(14, 13, 12, 11, 10) = (15, 15, 16, 18, 19)$.
- **For $d = 9$ ($j \le 9$, ZERO integrality assumption)**:
  - *Lower bound*: If $P_{S, 9}(u) \ne 0$, then $\deg(f_u) = 9$, so $f_u(t) - 7$ has at most $9$ roots in $\mathbb{F}_{19}$; hence at least $10$ values of $t$ satisfy $|n_t - 7| \ge 1$, giving $e(u) \ge 10$ and $z(u) \ge \frac{10}{38} = \frac{5}{19}$. If $P_{S, 9}(u) = 0$ and $u \in B_S$, then $\deg(f_u) \le 8$, so $z(u) \in \mathbb{Z}_{\ge 1} > \frac{5}{19}$. Thus $m_{\min}(9) = \frac{5}{19}$ unconditionally.
  - *Upper bounds (Degree-9 Root Cap)*: For any non-full-normal $u \in B_S$, $f_u(t)$ is a non-constant polynomial of degree $\le 9$, so $\#\{t : n_t \in \{0, 19\}\} = \#\{t : f_u(t) \equiv 0 \pmod{19}\} \le 9$ and $\#\{t : n_t = v\} \le 9$ for every $v \in \{1, \dots, 18\}$. Exact rational maximization over $n \in [0, c]^{19}$ with $\sum n_t = 133$ (`exact_z_deg_cap` in the Python verifier) proves:
    $$z_{\mathrm{cap}13}(9) = \frac{375}{19} \approx 19.7368, \qquad z_{\mathrm{univ}}(9) = \frac{708}{19} \approx 37.2632.$$

---

## 4. High-Degree Pencils ($d = 15, 14$), Lemma A, and Complete Elimination of $[9..14]^2$

1. **Elimination of $d = 15$**: `verify_k7_d15_L5_L6_L7_complete.cpp` proves $0$ survivors for $L \in \{6, 7\}$ (and $L \ge 8$ is impossible since $8 \cdot 6 = 48 > 42$, while $L \le 4$ is impossible since $a_{\min} = 5$ and $f_X = 0$ by Parabolic Rigidity). Hence *every* $v \in B_Y$ has $|K_v \cap B_X| = 5$, forcing $|B_X| = \frac{1}{H} \sum_{v \in B_Y} 5 z_Y(v) = 5 W = \frac{295}{2} \notin \mathbb{Z}$ — an immediate arithmetic contradiction eliminating $d = 15$ unconditionally.
2. **Envelope at $d = 14$**: `verify_k7_d14_len6.cpp` uses exact simultaneous centering $c_3 = 0$ on minimum-length $L = 6$ ordinary pencils at $j = 4$ to prove $V_o(14, L = 6) \le 358$. Since $L \ge 7$ satisfies $\max \sum_{i=1}^7 z_i^2 \le 12^2 + 6 \cdot 5^2 = 294 \le 358$, every ordinary pencil at $d = 14$ satisfies $V_X(v) \le 358$.
3. **Lemma A (Coupled Full-Normal Multiplicity Bound)**: When $m = 1$ ($u_0 \in F_X, v_0 \in F_Y, u_0 \perp v_0$), choose coordinates $u_0 = (0, 0, 1)$, $v_0 = (1, 0, 0)$. For any $r \le d_X - k$, reducing $c^{d_X - r}$ modulo $\prod_{c_0 \in A_0} (c - c_0)$ (degree $k = 7$) writes the coefficient of $z^{d_X - r}$ in $P_{X, d_X}(x, y, z)$ as a linear combination of moments of total degree $\le (k - 1) + r < d_X$, all of which vanish mod $19$. Hence $\mathrm{mult}_{u_0}(P_{X, d_X}) \ge d_X - k + 1$. Since $K_{u_0} \cap B_Y = \{v_0\}$, every linear factor $K_v$ of $P_{X, d_X}$ with $v \in B_Y \setminus \{v_0\}$ avoids $u_0$, leaving at most $k - 1 = 6$ such factors.
4. **Disjoint-Union Pencil Excess & Final Sweep**: `verify_k7_complete_elimination_end_to_end.py` checks all $21$ unordered pairs in $[9..14]^2$ using exact rational arithmetic and confirms $\min(\mathrm{gap}_{XY}, \mathrm{gap}_{YX}) \le -3 < 0$ across all $21$ pairs — completing the unconditional elimination of all $153/153$ unordered degree pairs for $k = 7$ ($|X| = |Y| = 133$) in $\mathbb{F}_{19}^3$. $\blacksquare$

---

## Appendix A: Explicit Derivations of Verifier Bounds (`verify_k7_complete_elimination_end_to_end.py`)

### A.1 Disjoint-Union Linear-Programming Upper Bound `get_UX(dA, dB, fA, fB, m_, lA_s, cap_e)`
Let $(A, B) = (X, Y)$ with degrees $(d_A, d_B) \in [9..14]^2$, $f_A, f_B \le 1$, $m \in \{0, 1\}$ coupled full-normal pairs, and $a = f_A - m$, $b = f_B - m$.
1. **Full-normal contribution:** Each $u_0 \in F_A$ satisfies $K_{u_0} \cap B_B \neq \emptyset$ and $\sum_{v \in K_{u_0} \cap B_B} \frac{z_B(v)}{H} = 1$ (Lemma B2), with $V_A(v) = H^2$ for every $v \in K_{u_0} \cap B_B$ (since $z_A(u_0) = H$ exhausts $\sum_{u \in K_v \cap B_A} z_A(u) = H$). Let $B_B^{\mathrm{rem}} = B_B \setminus \bigcup_{u_0 \in F_A} (K_{u_0} \cap B_B)$; then
   $$\sum_{v \in B_B^{\mathrm{rem}}} \frac{z_B(v)}{H} = W - f_A, \qquad U_A = f_A H^2 + \sum_{v \in B_B^{\mathrm{rem}}} \frac{z_B(v)}{H} V_A(v).$$
2. **Classification of $v \in B_B^{\mathrm{rem}}$ into four disjoint regions:**
   Define two subsets of $B_B^{\mathrm{rem}}$:
   - $S_{\mathrm{short}} := \{v \in B_B^{\mathrm{rem}} : |K_v \cap B_A| < L_{\mathrm{ord}} = 20 - d_A\}$. By Bézout's theorem, $v \in S_{\mathrm{short}} \implies K_v$ is a linear factor of $P_{A, d_A}$ (so $|S_{\mathrm{short}}| \le \ell_A := d_A - m - a_{\min} a$, tightened to $\min(\ell_A, 6)$ only when $m = 1, a = 0$ by Lemma A). Every $v \in S_{\mathrm{short}}$ has weight $z_B(v)/H \le 1$ if $v \in F_B \setminus \{v_0\}$ (at most $b$ such points) and $z_B(v)/H \le z_{\mathrm{univ}}(d_B)/H$ otherwise. Thus the total weight of $S_{\mathrm{short}}$ satisfies:
     $$W_s := \sum_{v \in S_{\mathrm{short}}} \frac{z_B(v)}{H} \le w_s := \min(\ell_A, b) \cdot 1 + \max(0, \ell_A - b) \frac{z_{\mathrm{univ}}(d_B)}{H}.$$
   - $S_{\mathrm{cap}} := \{v \in B_B^{\mathrm{rem}} : K_v \cap \mathcal{E}_A \neq \emptyset\}$, where $\mathcal{E}_A \subset B_A \setminus F_A$ is the set of non-full normals $u$ whose dual line $K_u$ is a linear factor of $P_{B, d_B}$ (so $u$ is exempt from the opposite-side planar cap $z_c$ indexed by $d_B$). Conservatively $|\mathcal{E}_A| \le \mathrm{cap\_e} := d_B - m$ (never subtracting $a_{\min} b$; tightened to $\min(d_B - 1, 6)$ only when $m = 1, b = 0$ by Lemma A). Since each $u \in \mathcal{E}_A$ has $\sum_{v \in K_u \cap B_B} \frac{z_B(v)}{H} = 1$,
     $$W_c := \sum_{v \in S_{\mathrm{cap}}} \frac{z_B(v)}{H} \le w_c := \begin{cases} \mathrm{cap\_e} & \text{if } z_c < z_{\mathrm{univ}}(d_A), \\ 0 & \text{if } z_c = z_{\mathrm{univ}}(d_A). \end{cases}$$
3. **Exact region envelopes $(V_{oc}, V_{on}, V_{sc}, V_{sn})$ and exact LP maximization:**
   - For $v \notin S_{\mathrm{short}}$, $|K_v \cap B_A| \ge L_{\mathrm{ord}} = 20 - d_A$, giving $V_A(v) \le V_{oc}$ on $B_B^{\mathrm{rem}} \setminus (S_{\mathrm{short}} \cup S_{\mathrm{cap}})$ (with $V_{oc} \le 358$ at $d_A = 14$ from `verify_k7_d14_len6.cpp`) and $V_A(v) \le V_{on}$ on $S_{\mathrm{cap}} \setminus S_{\mathrm{short}}$.
   - For $v \in S_{\mathrm{short}}$, $|K_v \cap B_A| \ge a_{\min} = 5$, giving $V_A(v) \le V_{sc}$ on $S_{\mathrm{short}} \setminus S_{\mathrm{cap}}$ and $V_A(v) \le V_{sn}$ on $S_{\mathrm{short}} \cap S_{\mathrm{cap}}$.
   - Let $x = \sum_{v \in S_{\mathrm{short}} \cap S_{\mathrm{cap}}} \frac{z_B(v)}{H} \in [0, \min(W_c, W_s)]$. Expanding the four disjoint region weights $(W - f_A - W_c - W_s + x,\; W_c - x,\; W_s - x,\; x)$ yields the exact identity:
     $$\sum_{v \in B_B^{\mathrm{rem}}} \frac{z_B(v)}{H} V_A(v) \le (W - f_A) V_{oc} + W_c (V_{on} - V_{oc}) + W_s (V_{sc} - V_{oc}) + x (V_{sn} - V_{on} - V_{sc} + V_{oc}).$$
   - Since $V_{on} \ge V_{oc}$, $V_{sc} \ge V_{oc}$, $W_c \le w_c$, $W_s \le w_s$, and $x \le \min(W_c, W_s) \le \min(w_c, w_s)$, maximizing over $(W_c, W_s, x)$ yields the exact closed-form LP upper bound implemented in `get_UX`:
     $$U_A \le f_A H^2 + (W - f_A) V_{oc} + w_c \max(0, V_{on} - V_{oc}) + w_s \max(0, V_{sc} - V_{oc}) + \min(w_c, w_s) \max(0, V_{sn} - V_{on} - V_{sc} + V_{oc}).$$

### A.2 Exact Incidence Lower Bound `BY_lb` (Conservative `cap_exc_X`)
From the exact incidence identity $|B_Y| H = \sum_{u \in B_X} z_X(u) |K_u \cap B_Y|$, every $u \in B_X \setminus (F_X \cup \mathcal{E}_X)$ has $|K_u \cap B_Y| \ge 20 - d_Y$. Subtracting the maximum deficit below $20 - d_Y$ on:
- $m$ coupled full normals ($|K_u \cap B_Y| = 1$, deficit $19 - d_Y$, weight $1$);
- $a$ uncoupled full normals ($|K_u \cap B_Y| \ge a_{\min} = 5$, deficit $\le 20 - d_Y - a_{\min}$, weight $1$);
- at most $\mathrm{cap\_exc}_X = d_Y - m$ non-full linear factors of $P_{Y, d_Y}$ (conservatively never subtracting $a_{\min} b$; tightened to $\min(d_Y - 1, 6)$ only when $m = 1, b = 0$ by Lemma A; each with weight $\le z_{\mathrm{univ}}(d_X)/H$);
gives the exact integer lower bound:
$$|B_Y| \ge \left\lceil (20 - d_Y) W - m(19 - d_Y) - a(20 - d_Y - a_{\min}) - \frac{\mathrm{cap\_exc}_X (20 - d_Y - a_{\min})}{H} z_{\mathrm{univ}}(d_X) \right\rceil,$$
and hence $|Z_Y| \le Q_0 - |B_Y|_{\mathrm{lb}}$. Comparing against $d_{\mathrm{lb}}(U_{X,\max})$ yields $\mathrm{gap}_{XY} = (Q_0 - |B_Y|_{\mathrm{lb}}) - d_{\mathrm{lb}}(U_{X,\max})$.

### A.3 Exact Zero-Integrality Degree-9 Root-Cap Bound (`exact_z_deg_cap`)
At $d = 9$, any non-full $u \in B_S$ has a non-constant slice polynomial $f_u(t) \equiv n_t(u) \pmod{19}$ of degree $\le 9$. Hence each residue class mod $19$ is attained at most $9$ times on $\mathbb{F}_{19}$, so $n_t \in [0, c]$ ($c \in \{13, 19\}$) satisfies $\sum_{t=0}^{18} n_t = 133$, $\#\{t : n_t \in \{0, 19\}\} \le 9$, and $\#\{t : n_t = v\} \le 9$ for each $v \in \{1..18\}$. Since $(n_t - 7)^2$ is strictly convex, the maximum of $e(u) = \sum (n_t - 7)^2$ is achieved at an extreme point:
- For $c = 13$: placing the maximum allowed $9$ zeros leaves $10$ entries summing to $133$ with max $13$, which is impossible ($10 \cdot 13 = 130 < 133$); the exact extreme vector is $(13^9, 12^1, 4^1, 0^8)$ (satisfying $\#\{0\} = 8 \le 9$, $\#\{13\} = 9 \le 9$), giving $e_{\max} = 9 \cdot 6^2 + 5^2 + 3^2 + 8 \cdot 7^2 = 750 \implies z_{\mathrm{cap}13}(9) = \frac{750}{38} = \frac{375}{19}$.
- For $c = 19$ (universal): $7 \cdot 19 = 133$ would force $12$ zeros ($7 + 12 = 19 > 9$ roots of $f_u \equiv 0$, impossible for non-full $u$). Maximizing $\sum_{t=0}^{18} (n_t - 7)^2$ over all integer vectors $n \in [0, 19]^{19}$ with $\sum n_t = 133$, $\#\{t : n_t \in \{0, 19\}\} \le 9$, and $\#\{t : n_t = v\} \le 9$ ($v \in \{1..18\}$) via `exact_z_deg_cap` yields the exact maximum $e_{\max} = 1416 \implies z_{\mathrm{univ}}(9) = \frac{1416}{38} = \frac{708}{19}$.


### Independent audit addition (January 2)
The degree-nine count maximum is now computed by exact dynamic programming over number of entries, mass and each residue multiplicity, including 0/19 jointly. For cap 13 and cap 19 the certified bounds remain 375/19 and 708/19. The same complete end-to-end 153/153 replay passes. The four-region energy formula uses positive parts of every coefficient and conservative factor counts; full-normal claims apply to sides of a spectral pair, not general sets.
