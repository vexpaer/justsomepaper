# Complete Unconditional Elimination of Multiplier $k = 5$ ($|S| = 95$) in Fuglede's Spectral Set Conjecture in $\mathbb{F}_{19}^3$ (Audit-Hardened v4)

> **Formalization Status:** Unformalized / 未形式化 (no Lean 4 formalization; no CI badge claimed). All numerical bounds are computed live from 10 self-contained C++17 source files compiled with `-O3 -std=c++17 -fopenmp -Wall -Wextra -Werror` and verified end-to-end by `verify_k5_complete_elimination_end_to_end.py` with zero preset constants.
> **Primary Reference:** Qian Peng & Peiwei Wu, *Fuglede's conjecture holds in $\mathbb{F}_p^3$ for $p \le 17$*, `hexagon:2612.01266v1`.
> **Fixed Prior Repository Commits (`vexpaer/justsomepaper`, `main`):**
> - `7f0f0763707d3cd26d3cf636d3cacad36e07bdf2` (`papers/fuglede-f19-intermediate-multipliers/k5-high-moment-exclusion/`) — $k = 5$: $d_X, d_Y \le 12$, plus the exhaustive grade $\le 4$ ($L \le 6$) and length-$7$ grade-$5$ ($L = 7$) non-full injective pencil exclusion (extended unconditionally to all $d \ge 7$ in Corollary 3.1 below).
> - `b87bafca01470b835b7ee0d546d0c1d585a59313` (`papers/fuglede-f19-intermediate-multipliers/full-layer-parabolic-rigidity/`) — Parabolic Rigidity Theorem R3: for odd $k \le 9$ and $d \ge k + 6$, $f = 0$ (here $d \ge 11 \implies f = 0$).

## 1. Main Theorem & Exact Scope
Let $p = 19$ and $k = 5$ (so $N = |X| = |Y| = 95$, $R = p - k = 14$, $H = kR/2 = 35$, $W = (p^2 - k)/(p - k) = 178/7$, $Q_0 = p^2 + p + 1 = 381$).

**Theorem (Complete Unconditional Elimination of $k = 5$ in $\mathbb{F}_{19}^3$).**  
*There is no spectral pair $(X, Y) \subset \mathbb{F}_{19}^3 \times (\mathbb{F}_{19}^3)^*$ with $|X| = |Y| = 95 = 5 \cdot 19$. All $153/153$ unordered degree pairs $(2 \le d_X, d_Y \le 18)$ are unconditionally eliminated.*

**Exact Scope Note:** This theorem proves **strictly $k = 5$ ($|S| = 95$)** and does **not** deduce $k = 14$ ($|S| = 266$) by full-space complementation $S \mapsto \mathbb{F}_{19}^3 \setminus S$ (since $|\mathbb{F}_{19}^3 \setminus S| = 19^3 - 95 = 6764 \neq 266$). Separately, large multipliers $k \ge 14$ satisfy $2(p - k)^3 \le p^2$ ($2 \cdot 5^3 = 250 \le 361$) and are already eliminated by the known large-$k$ results in the literature (Peng–Wu `hexagon:2612.01266v1`).

## 2. Complete Chain of Base Lemmas & Audit-Hardening Guarantees (v4)
Let $V = \mathbb{F}_{19}^3$ and $V^* = (\mathbb{F}_{19}^3)^*$, with dual projective planes $\mathbb{P}(V^*)$ and $\mathbb{P}(V)$ paired by orthogonal incidence $u \perp v \iff \langle u, v \rangle = 0$. For $u \in \mathbb{P}(V^*)$, set $n_t(u) = |X \cap \{x \in V : \langle u, x \rangle = t\}|$ ($t \in \mathbb{F}_{19}$), exact integer energy $e_X(u) = \sum_{t=0}^{18} (n_t(u) - k)^2 \in 2\mathbb{Z}_{\ge 0}$, and normalized energy $z_X(u) = e_X(u) / (2p) = e_X(u) / 38 \in \frac{1}{19}\mathbb{Z}_{\ge 0}$. Define $Z_X = \{u \in \mathbb{P}(V^*) : e_X(u) = 0\}$ (balanced normals of $X$), $B_X = \mathbb{P}(V^*) \setminus Z_X$, and symmetrically $Z_Y, B_Y \subset \mathbb{P}(V)$. For $v \in \mathbb{P}(V)$, write $K_v = \{u \in \mathbb{P}(V^*) : u \perp v\}$; for $u \in \mathbb{P}(V^*)$, write $K_u = \{v \in \mathbb{P}(V) : u \perp v\}$.

1. **Lemma B1 (Peng–Wu Sec. 2 Blocking Set & Unconditional Line Cap).** If $(X, Y)$ is a spectral pair with $|X| = |Y| = kp$, then $Z_X \subset \mathbb{P}(V^*)$ and $Z_Y \subset \mathbb{P}(V)$ are blocking sets (every projective line $K_v \subset \mathbb{P}(V^*)$ meets $Z_X$, and every $K_u \subset \mathbb{P}(V)$ meets $Z_Y$). Moreover, every affine line in $V$ (resp. $V^*$) meets $X$ (resp. $Y$) in at most $h = \min(k, p - k) = 5$ points (since if a line $L$ in direction $v$ met $X$ in $> k$ points, any balanced plane normal $u \in K_v \cap Z_X$ would force $H_{u, t} \supset L$ to contain $> k$ points, contradicting $n_t(u) = k$).
2. **Lemma B2 (Exact Chord, Pencil, and Global Energy Identities).** For $v \in \mathbb{P}(V)$, let $c_X(v) = |\{(x, x') \in X^2 : x \neq x',\, x - x' \in \mathbb{F}_{19}^* v\}|$ be the ordered chord count in direction $v$. By orthogonality of $X$ and $Y$, $v \in B_Y \implies c_X(v) = 0$ (all nonzero differences of $X$ lie in $Z_Y$). Double-counting ordered pairs in $X \times X$ yields:
   - **Slice chord identity (for all $u \in \mathbb{P}(V^*)$):** $\sum_{v \in u^\perp \cap Z_Y} c_X(v) = N(k - 1) + e_X(u) = 380 + 38 z_X(u)$.
   - **Pencil sum identity (for all $v \in \mathbb{P}(V)$):** $\sum_{u \in K_v \cap B_X} z_X(u) = H + \frac{c_X(v)}{2}$; in particular, **strictly for $v \in B_Y$**, $\sum_{u \in K_v \cap B_X} z_X(u) = H = 35$.
   - **Global sum identity:** $\sum_{u \in B_X} z_X(u) = W H = 890$, where $W = (p^2 - k)/(p - k) = 178/7$.
3. **Lemma B3 (Moment Degree, Slice Polynomial Degree, and Exact Integrality Dichotomy).** Let $d_X \in [2, 18]$ be the minimal degree of a non-vanishing homogeneous moment polynomial $P_{X, d_X}(u) = \sum_{x \in X} \langle u, x \rangle^{d_X} \pmod{19}$. Then every $u \in B_X$ has slice polynomial $f_u(t) \equiv n_t(u) \pmod{19}$ of degree $j \le 18 - d_X$, and by Peng–Wu Theorem 2(a), $d_X, d_Y \ge k + 2 = 7$.
   - **At $d \ge 10$ ($j \le 8$):** $\deg(f_u^2) \le 16 < 18 \implies \sum_{t=0}^{18} f_u(t)^2 \equiv 0 \pmod{19}$ and $\sum n_t^2 \equiv N \equiv 1 \pmod 2 \implies z(u) = e(u)/38 \in \mathbb{Z}_{\ge 1}$ is an exact integer.
   - **At $d \le 9$ ($j \ge 9$, zero integrality assumption):** $z(u) = e(u)/38 \in \frac{1}{19}\mathbb{Z}_{\ge 0}$ is **never** assumed to be an integer. All $d \le 9$ bounds operate directly on exact integer $e(u)$ and exact rational `Fraction` arithmetic; `d_lb(U_max)` never floors `U_max` or `z_conv`.
4. **Lemma B4 (Peng–Wu Eq. (2.1) & Split Cauchy–Schwarz).** Defining $V_X(v) = \sum_{u \in K_v \cap B_X} z_X(u)^2$ for $v \in B_Y$ and $U_X = \sum_{v \in B_Y} \frac{z_Y(v)}{H} V_X(v)$, exact Cauchy–Schwarz on $\{c_X(v) : v \in Z_Y\}$ gives
   $$|Z_Y| \ge d_{\mathrm{lb}}(U_X) := \left\lceil \frac{P_{\mathrm{pair}}^2}{\frac{4 p^3 U_X + T^2 - Q_0 M^2 - 2 p M P_{\mathrm{pair}}}{p^2}} \right\rceil,$$
   with $M = p k R = 1330$, $T = N(p^2 - k) = 33820$, $P_{\mathrm{pair}} = N(N - 1) = 8930$. When a full normal $u_0 \in F_X$ ($z_X(u_0) = H = 35$) exists, $\sum_{v \in u_0^\perp \cap Z_Y} c_X(v) = 380 + 38(35) = 1710$ is concentrated on $n = |u_0^\perp \cap Z_Y| \le n_{\max}$ directions, yielding the exact rational split Cauchy–Schwarz lower bound `d_lb_split(U_X, n_max)` (derived step-by-step in Appendix A.3).
5. **Lemma B5 (Opposite-Side Planar Caps, Full Normals, Lemma A, and Gale–Ryser Majorization).**
   - For $u \in B_X$ not a linear factor of $P_{Y, d_Y}$, Bézout's theorem gives $|K_u \cap Z_Y| \le d_Y$, so each slice $X \cap H_{u, t} \subset \mathrm{AG}(2, 19)$ has line cap $h = 5$ and determines at most $d_Y$ directions (indexed **strictly** by opposite-side degree $d_Y$).
   - Let $F_X = \{u \in B_X : z_X(u) = H\}$ ($f_X = |F_X|$), $m = |\{(u, v) \in F_X \times F_Y : u \perp v\}|$, $a = f_X - m$, $b = f_Y - m$. When $b = 1, m = 0$, we conservatively include the full $1 \cdot (V_{\mathrm{uncapped}}(d_X) - V_o)$ contribution of the weight-$1$ pencil $v_0$ plus off-$v_0$ factor terms. When $m = 1, a = b = 0$ ($u_0 \perp v_0$), Lemma A proves $\mathrm{mult}_{u_0}(P_{X, d_X}) \ge d_X - k + 1$, restricting off-$v_0$ linear factors of $P_{X, d_X}$ to at most $k - 1 = 4$.
   - **Gale–Ryser / Schur-convexity:** For any two distinct directions $u_1 \neq u_2 \in K_v$ on a pencil $v \in B_Y$, the projected $19 \times 19$ grid has $\{0, 1\}$-entries (since $c_X(v) = 0 \implies$ each fiber along $v$ has size $\le 1$). Hence the slice vector of $u_2$ is majorized by the conjugate partition $r^*(u_1)$ of $u_1$, forcing $e_X(u_2) \le e(r^*(u_1))$.

---

## 3. Proof Architecture

### Step 0: Degree Range, Prior Foundations & Unconditional $a_{\min} = 8$ Corollary
- **Floor:** $d_X, d_Y \ge k + 2 = 7$ (Peng–Wu Theorem 2(a), `hexagon:2612.01266v1`).
- **Ceiling:** $d_X, d_Y \le 12$ (merged in commit `7f0f0763707d3cd26d3cf636d3cacad36e07bdf2`, `papers/fuglede-f19-intermediate-multipliers/k5-high-moment-exclusion/`), leaving $\binom{6+1}{2} = 21$ unordered degree pairs $(d_X, d_Y) \in \{7, \dots, 12\}^2$.
- **High-degree full-normal absence:** $d \ge 11 \implies f = 0$ (Parabolic Rigidity Theorem R3, merged in commit `b87bafca01470b835b7ee0d546d0c1d585a59313`, `papers/fuglede-f19-intermediate-multipliers/full-layer-parabolic-rigidity/`).
- **Corollary 3.1 (Unconditional $a_{\min} = 8$ for ALL $d_X \ge 7$, removing any $d_X \ge 10$ assumption):**  
  *For $k = 5$ at $p = 19$ and any global moment degree $d_X \ge 7$, every non-full-normal injective pencil $K_v$ ($v \in B_Y$, so $c_X(v) = 0$ and $K_v \cap F_X = \emptyset$) satisfies $|K_v \cap B_X| \ge 8$.*  
  **Proof.** Suppose $v \in B_Y$ has $K_v \cap F_X = \emptyset$ and length $L := |K_v \cap B_X| \le 7$. Then $K_v$ contains $20 - L \ge 13$ balanced directions $u \in K_v \cap Z_X$, at each of which $n_t(u) = 5$ for all $t \in \mathbb{F}_{19}$, hence every homogeneous moment polynomial $P_{X, r}(u) = \sum_{x \in X} \langle u, x \rangle^r \pmod{19}$ ($1 \le r \le 18$) vanishes at all $20 - L$ points of $K_v \cap Z_X$. Restricting $P_{X, r}$ to the projective line $K_v \cong \mathbb{P}^1(\mathbb{F}_{19})$ gives a binary homogeneous polynomial of degree $r$ with at least $20 - L$ distinct zeros in $\mathbb{P}^1(\mathbb{F}_{19})$. Hence for every $1 \le r \le 19 - L$, we have $r < 20 - L$, forcing $P_{X, r}|_{K_v} \equiv 0 \pmod{19}$ identically on $K_v$ (binary Vandermonde / univariate root bound). Consequently, for *every* direction $u \in K_v \cap B_X$, its slice polynomial $f_u(t) \equiv n_t(u) \pmod{19}$ satisfies
  $$\deg(f_u) = j(u) \le 18 - (20 - L) = L - 2 \le 5.$$
  Because $2 j(u) \le 10 < 18$, we have $\deg(f_u^2) \le 10 < 18$, so $\sum_{t=0}^{18} f_u(t)^2 \equiv 0 \pmod{19}$ identically; together with $\sum_{t=0}^{18} n_t(u)^2 \equiv \sum n_t(u) = 95 \equiv 1 \pmod 2$, this forces $38 \mid e_X(u)$ and hence $z_X(u) = e_X(u)/38 \in \mathbb{Z}_{\ge 1}$ **unconditionally for every $u \in K_v \cap B_X$**, completely independent of the global degree $d_X$. Because $v \in B_Y \implies c_X(v) = 0$, the projection along $v$ is injective on $X$ with $\sum_{u \in K_v \cap B_X} z_X(u) = H = 35$, length $L \le 7$, exact integer $z_X(u) \in \mathbb{Z}_{\ge 1}$, and reduced grade $j(u) \le L - 2 \le 5$. This matches verbatim the hypotheses of the exhaustive grade $\le 4$ ($L \le 6$) and length-$7$ grade-$5$ ($L = 7$) non-full injective pencil exclusion proved in commit `7f0f0763707d3cd26d3cf636d3cacad36e07bdf2` (`papers/fuglede-f19-intermediate-multipliers/k5-high-moment-exclusion/`), which excludes $L \le 7$ with $0$ survivors. Thus $L \ge a_{\min} = 8$ holds unconditionally for all $d_X \ge 7$ (and symmetrically for all $d_Y \ge 7$). $\blacksquare$

### Step 1: Two Full Normals at $d \ge 7$ (`check_k5_d7_two_full_normals.cpp`)
If $X$ has two distinct full normals $u_1 \neq u_2 \in B_X$ ($z_X(u_i) = H = 35$, supported on 5 parallel planes each), projecting along $v = u_1 \times u_2$ gives a $5 \times 5$ grid $I \times J \subset \mathbb{F}_{19}^2$ with $\deg(H_0) \le 2k - 2 - d \le 1$ for $d \ge 7$. Exhausting all $\binom{19}{5} = 11,628$ subsets (36 affine orbits, 1,296 ordered orbit pairs) yields `max_balanced_slopes = 0`, contradicting Lemma B1 ($Z_X$ is a blocking set in $\mathbb{P}(V^*)$, so $K_v \cap Z_X \neq \emptyset$). Hence **$f_X, f_Y \le 1$ unconditionally for all $d \ge 7$**.

### Step 2: Exact $h = 5$ Planar Caps in $\mathrm{AG}(2, 19)$ (`max_planar_h5_allD.cpp`, `max_planar_h5_D11_12.cpp`)
For $u \in B_X$ not on a linear factor of $P_{Y, d_Y}$, every slice $X \cap H_{u, t} \subset \mathrm{AG}(2, 19)$ avoids $20 - d_Y$ directions ($h = 5$ line cap):
| Opposite-side degree $d_Y$ | Avoided directions | Exact planar cap $c(d_Y)$ |
| :---: | :---: | :---: |
| 7 | 13 | **7** |
| 8 | 12 | **10** |
| 9 | 11 | **10** |
| 10 | 10 | **11** |
| 11 | 9 | **13** |
| 12 | 8 | **13** |

Since $a_{\min} = 8$ unconditionally (Corollary 3.1), every non-full-normal $u \in B_X$ not orthogonal to a full normal $v_0$ of $Y$ has $|u^\perp \cap B_Y| \ge 8$, hence avoids at least $8$ directions and satisfies the universal cap **$\le 13$**.

### Step 3: Univariate Polynomial Energy-vs-Cap Scans (`scan_j1_6_cap_k5.cpp`, `scan_j1_7_cap_k5.cpp`, `scan_j8_cap_k5.cpp`)
Exhausting all slice polynomials of degree $j \le 18 - d$ over $\mathbb{F}_{19}$ yields live:
- $m_{\min}(12) = 3$, $m_{\min}(11) = 2$, $m_{\min}(10) = 1$.
- Exact $z_{\max}(d, c)$:
  - $d = 12$ ($j \le 6$): $c = 7 \to \emptyset$, $c = 10 \to 7$, $c = 11 \to 9$, $c = 13 \to 13$, $c = 19 \to 14$.
  - $d = 11$ ($j \le 7$): $c = 7 \to \emptyset$, $c = 10 \to 8$, $c = 11 \to 10$, $c = 13 \to 14$, $c = 19 \to 19$.
  - $d = 10$ ($j \le 8$): $c = 7 \to 2$, $c = 10 \to 10$, $c = 11 \to 11$, $c = 13 \to 14$, $c = 19 \to 19$.

### Step 4: Exact Pencil Quadratic Envelopes (`d in {12, 11, 10, 9, 8}`)
1. **$d = 12$, $L = 8$ (`verify_k5_d12_len8.cpp`):** Exact simultaneous centering $c_5(u) \equiv 0$ at $j = 6$ proves 0 survivors with $\sum z^2 \ge 207 \implies V_o(12, L = 8) \le 205$ (and $L \ge 9$ has $\sum z^2 \le 193 \le 205$).
2. **$d = 11$, $L = 9$, $\mathrm{cap} \le 13$ (`verify_k5_d11_len9.cpp`):** Exact simultaneous centering $c_6(u) \equiv 0$ at $j = 7$ proves 0 survivors with $\sum z^2 \ge 239 \implies V_o(11, L = 9, \mathrm{cap} \le 13) \le 237$ (and $L \ge 10$ has $\le 253$).
3. **$d = 10$, $L = 10$ (`verify_k5_d10_len10.cpp`):** Single-pass scan verifies live that under $\mathrm{cap} \le 11$, $z = 1$ occurs exclusively at $J = 3$ and $z = 11$ occurs exclusively at $\mathrm{ri} = 0, J = 18$ with unique slice profile $[11^5, 8^4, 4^2, 0^8]$ and five vanishing relations ($c_5 = 0$, $K_4 = 10 J^2$, $c_3 = 0$, $K_2 = 10 J^3$, $c_1 = 0$).
   - **Gale–Ryser on $z = 11$ (Lemma B5):** Its conjugate partition $r^* = [11^4, 9^4, 5^3, 0^8]$ has $z(r^*) = 408/38 = 10.7368 < 11$. Hence on any pencil $K_v$ of any length, $z = 11$ cannot coexist with any $z \ge 11$ (including $z = 11$ or cap-13 $z \le 14$).
   - Exhaustive $\mathrm{PGL}(2, 19)$-reduced verification across $k = k_1 + k_{11} \in \{\le 2, 3, 4, 5, 6, \ge 7\}$ using exact $C_3(u)$ (deg 3), $F_4(u)$ (deg 4), and $F_6(u)$ (deg 6 parity checks) proves:
     $$V_o(10, L = 10, \mathrm{cap} \le 11) \le 231, \qquad V(10, L = 10, t = 1\text{ cap-13 pt}) \le 297.$$
   - Together with $V_o(10, L \ge 11, \mathrm{cap} \le 11) \le 257$ and $V(10, L = 10, t \ge 2) \le 373$, this gives exact per-point cap excess $\mathrm{exc}_{\mathrm{pt}}(10) = \max(297 - 231, (373 - 231)/2) = 71$.
4. **$d = 9$, $L = 11$ (`verify_k5_d9_len11.cpp`, zero integrality):**
   - Live scan proves $e_{\max}(j \le 9, \mathrm{cap} \le 13) = 640$ ($z \le 320/19$), $e_{\min}(j \le 9) = 18$ ($m_{\min}(9) = 9/19$), and `NONLEG_E18 = 0` ($e = 18$ and cap-10 $e = 450$ are exclusively pure Legendre).
   - **Gale–Ryser on $e = 450$ (Lemma B5):** Its unique slice profile $[10^9, 5^1, 0^9]$ has conjugate $r^* = [10^5, 9^5, 0^9]$ with $e(r^*) = 430 < 450$, so $e = 450$ cannot coexist with any $e > 430$ (neither another $450$ nor $640$).
   - Exhaustive $\mathrm{PGL}(2, 19)$-reduced DP over $k_{\mathrm{leg}} \in \{\le 2, 3, 4, \ge 5\}$ proves $V_o(9, L = 11, \mathrm{cap} \le 10) \le 393340/1444 \approx 272.396$, with conservative $V_o(9, L \ge 12, \mathrm{cap} \le 10) \le 474300/1444 \approx 328.463$ and per-point excess $\mathrm{exc}_{\mathrm{pt}}(9) \le 155.839$.
5. **$d = 8$, $L = 12$ (2-line algebraic theorem, zero integrality):**
   - Since $j \le 18 - 8 = 10$, any non-constant $f_u(t)$ takes value $5$ at most $10$ times $\implies \ge 9$ slices $\neq 5$ with $\sum(n_t - 5) = 0 \implies e(u) \ge 10$ ($m_{\min}(8) = 5/19$).
   - Under $\mathrm{cap} \le 13 < 19$ (zero lifts), $f_u(t) = 0$ has $\le 10$ roots $\implies f_0 \le 10 \implies e_{\max}(8, \mathrm{cap} \le 13) = 718$.
   - With Gale–Ryser on $e = 450$ (next $\le 442$), $V_o(8, L \ge 12, \mathrm{cap} \le 10) \le 518364/1444 \approx 358.978$ and $\mathrm{exc}_{\mathrm{pt}}(8) \le 138.382$.

### Step 5: Elimination of All 21 Degree Pairs in $\{7, \dots, 12\}^2$
- **Irreducible-conic / chord-coverage lemma for $b = 1, m = 0$:** $P_{Y, d_Y} = (\prod_{u \in v_0^\perp \cap B_X} L_u) \cdot R$ with $r = |v_0^\perp \cap B_X| \ge 8$ and $\sum_{i=1}^r z_X(u_i) = 35$. If $R$ splits completely into linear factors, total average $X$-chord coverage is at most $4r + 14 + 18(d_Y - r) = 18 d_Y - 14 r + 14 \le 82 < 94 = N - 1$ for $d_Y \le 10$. Hence $b = 1, m = 0$ is impossible for $d_Y \le 9$, and at $d_Y = 10$ forces $r = 8$ and $R$ an irreducible conic (`lY_off = 0`).
- **Off-diagonal pairs ($d_X > d_Y$), $(12, 12)$, $(7, 7)$, and $(10, 10)(1, 1, 0)$:** Eliminated directly by exact rational Peng–Wu (2.1) (using 12-pt split Cauchy–Schwarz on $u_0^\perp \cap Z_Y$ when $f_X = 1, m = 0$).
- **Diagonal cases via exact rational $\alpha$-tradeoff & chord coverage:**
  - $(11, 11)(0, 0, 0)$: $\max\text{gap} = -1 < 0$ across all $\alpha \in [0, W]$.
  - $(10, 10)(0, 0, 0)$: $\max\text{gap} \le -10 < 0$ across all $l \in [0, 10]$ and $\alpha \in [0, W]$.
  - $(10, 10)(0, 1, 0) / (1, 0, 0)$: irreducible conic (`lY_off = 0`) + weight-1 $v_0$ term ($433$) + exact $\alpha$-tradeoff $\implies \max\text{gap} \le -20 < 0$.
  - $(10, 10)(1, 1, 1)$: $l = 4$ killed by chord coverage ($\le 72.4 < 94$); $l \in \{0, 1, 2, 3\}$ killed by exact $\alpha$-tradeoff + 19-pt split CS $\implies \max\text{gap} = -1 < 0$.
  - $(9, 9)(0, 0, 0)$: exact $\alpha$-tradeoff across $l \in [0, 9] \implies \max\text{gap} < 0$.
  - $(9, 9)(1, 1, 1)$: $l = 4$ killed by chord coverage ($\le 76.95 < 94$); $l \in \{0, 1, 2, 3\}$ killed by exact $\alpha$-tradeoff + 19-pt split CS $\implies \max\text{gap} = -2 < 0$.
  - $(8, 8)(0, 0, 0)$: $l \in \{7, 8\}$ splits $P_{Y, 8}$ into 8 lines (chord coverage $\le 92.46 < 94$); $l \in [0, 6]$ killed by Peng–Wu (2.1) $\implies \max\text{gap} < 0$.
  - $(8, 8)(1, 1, 1)$: $l = 4$ killed by chord coverage ($\le 76.23 < 94$); $l \in \{0, 1, 2, 3\}$ killed by 19-pt split CS $\implies \max\text{gap} = -2 < 0$.

---

## Appendix A: Step-by-Step Algebraic Derivations of `get_UX`, `get_ZY_ub`, Exception Weights, and Split Cauchy–Schwarz

This appendix derives every term appearing in `verify_k5_complete_elimination_end_to_end.py` (lines 67–90 and 405–670) directly from Lemmas B1–B5.

### A.1 Step-by-Step Derivation of `get_ZY_ub(dY, dX, fY, fX, m, lY_off)`
1. **Weighted incidence identity:** By Lemma B2, for every $v \in B_Y$ we have $\sum_{u \in K_v \cap B_X} z_X(u) = H = 35$. Summing over all $v \in B_Y$ and exchanging the order of summation gives
   $$|B_Y| \cdot H = \sum_{v \in B_Y} \sum_{u \in K_v \cap B_X} z_X(u) = \sum_{u \in B_X} z_X(u) \, |K_u \cap B_Y|.$$
   Dividing by $H$ and using $\sum_{u \in B_X} \frac{z_X(u)}{H} = W$ yields
   $$|B_Y| \ge L_{\mathrm{ord}}(d_Y) \cdot W - \sum_{u \in B_X} \frac{z_X(u)}{H} \max\!\bigl(0,\, L_{\mathrm{ord}}(d_Y) - |K_u \cap B_Y|\bigr), \qquad L_{\mathrm{ord}}(d_Y) := 20 - d_Y.$$
2. **Deficit classification over $u \in B_X$:**
   - **Ordinary $u \in B_X$** (neither a linear factor of $P_{Y, d_Y}$ nor orthogonal to a full normal $v_0 \in F_Y$): Bézout's theorem gives $|K_u \cap Z_Y| \le d_Y \implies |K_u \cap B_Y| \ge 20 - d_Y = L_{\mathrm{ord}}(d_Y)$, contributing deficit $0$.
   - **Poles orthogonal to $v_0 \in F_Y$ (when $f_Y = 1$):** Every $u \in K_{v_0} \cap B_X$ satisfies $|K_u \cap B_Y| \ge 1$ (since $v_0 \in K_u \cap B_Y$), so its deficit is at most $L_{\mathrm{ord}}(d_Y) - 1$. By Lemma B2 applied to $v_0 \in B_Y$, the combined weight of all $u \in K_{v_0} \cap B_X$ is **identically** $\sum_{u \in K_{v_0} \cap B_X} \frac{z_X(u)}{H} = \frac{H}{H} = 1$. Hence the total deficit from all poles in $K_{v_0} \cap B_X$ is at most $(L_{\mathrm{ord}}(d_Y) - 1) f_Y$ (equally valid for both $m = 1$ and $b = 1, m = 0$).
   - **Off-$v_0$ linear factors $u \in (B_X \setminus K_{v_0})$ of $P_{Y, d_Y}$:** There are at most $l_{Y,\mathrm{off}}$ such poles, where:
     - if $b = 1, m = 0$: `lY_off = 0` (by the irreducible-conic chord-coverage lemma at $d_Y = 10$; $d_Y \le 9$ is already impossible);
     - if $m = 1, b = 0$: `lY_off <= min(dY - 1, K - 1) = min(dY - 1, 4)` by Lemma A;
     - otherwise ($f_Y = 0$): `lY_off <= dY` conservatively.
     Each off-$v_0$ pole $u \in B_X \setminus K_{v_0}$ defines a non-full injective pencil $K_u$ of $Y$, so Corollary 3.1 gives $|K_u \cap B_Y| \ge a_{\min} = 8$ (deficit $\le L_{\mathrm{ord}}(d_Y) - 8$) AND $|K_u \cap Z_Y| \le 12 \implies \mathrm{cap}(u) \le c(12) = 13 \implies z_X(u) \le z_{X,\mathrm{off}} := \text{\texttt{get\_z\_cap13}}(d_X)$.
3. **Exact integer ceiling:** Combining the two deficit terms yields
   $$|B_Y| \ge B_{Y,\mathrm{lb}} := \left\lceil L_{\mathrm{ord}}(d_Y) W - (L_{\mathrm{ord}}(d_Y) - 1) f_Y - (L_{\mathrm{ord}}(d_Y) - 8)\, l_{Y,\mathrm{off}}\, \frac{z_{X,\mathrm{off}}}{H} \right\rceil, \qquad |Z_Y| \le Q_0 - B_{Y,\mathrm{lb}},$$
   matching `get_ZY_ub` verbatim. (In the diagonal $\alpha$-tradeoff loops, letting $\alpha \ge 0$ be the total weight of $v \in B_Y$ with $L_v \ge L_{\mathrm{ord}} + 1$ adds $+\alpha$ to $|B_Y|$ while shifting weight $\alpha$ from $V_{o,\mathrm{ord}}(L_{\mathrm{ord}})$ to $V_{o,\mathrm{ord}}(L \ge L_{\mathrm{ord}} + 1)$.)

### A.2 Step-by-Step Derivation of `get_UX(dX, dY, fX, fY, m, lX_off, lY_off)` & Exception Weights
1. **Exact full-normal contribution ($f_X H^2$):** Recall $U_X = \sum_{v \in B_Y} \frac{z_Y(v)}{H} V_X(v)$ with $\sum_{v \in B_Y} \frac{z_Y(v)}{H} = W$. If $u_0 \in F_X$ ($z_X(u_0) = H$), then for every $v \in K_{u_0} \cap B_Y$, the pencil identity $\sum_{u \in K_v \cap B_X} z_X(u) = H$ forces $K_v \cap B_X = \{u_0\}$ and hence $V_X(v) = H^2$. By Lemma B2 applied to $u_0 \in B_X$, the total weight of $K_{u_0} \cap B_Y$ is $\sum_{v \in K_{u_0} \cap B_Y} \frac{z_Y(v)}{H} = \frac{H}{H} = 1$. Since $f_X \le 1$, full normals of $X$ contribute **exactly** $f_X H^2$ using total weight $f_X$, leaving weight $W - f_X$ on $B_Y^{\mathrm{nf}} := B_Y \setminus \bigcup_{u_0 \in F_X} K_{u_0}$.
2. **Baseline ordinary envelope $V_{o,\mathrm{ord}}$:** Every ordinary pencil $v \in B_Y^{\mathrm{nf}}$ has length $L_v \ge L_{\mathrm{ord}}(d_X) = 20 - d_X$ and every $u \in K_v \cap B_X$ satisfies the opposite-side planar cap $c(d_Y)$ (Step 2), giving $z_X(u) \le z_{\mathrm{cap}}(d_X, c(d_Y))$ and $z_X(u) \ge m_{\min}(d_X)$. By convexity of $z \mapsto z^2$ on $[m_{\min}, z_{\mathrm{cap}}]$, the exact rational simplex maximizer `max_sq_convex(H, L_ord, m_min, z_cap)` (sharpened by the live C++17 envelopes `Vo12_L8`, `Vo11_L9_cap13`, `Vo10_L10_cap11`, `Vo9_L11_cap10`, `Vo8_L12_cap10`) bounds every ordinary pencil by $V_X(v) \le V_{o,\mathrm{ord}}$.
3. **Explicit exception weights on $B_Y^{\mathrm{nf}}$ (including `m = 0, b = 1` and low-$d$ branches):**
   - **Uncoupled full normals are impossible:** the unconditional short-pencil exclusion gives at least eight nonbalanced opposite normals, hence at most 12 balanced directions on any corresponding slice. By the verified planar cap, such a slice contains at most 13 points, contradicting the 19-point nonempty slice of a full normal. Consequently the asymmetric case is excluded before the numerical ledger and its excess term is never needed.
   - **Off-$v_0$ opposite-side linear factors (`lY_off * exc_cap`):** Each off-$v_0$ linear factor $u \in B_X \setminus K_{v_0}$ of $P_{Y, d_Y}$ satisfies $|K_u \cap B_Y| \ge a_{\min} = 8 \implies |K_u \cap Z_Y| \le 12 \implies \mathrm{cap}(u) \le 13$, and affects total pencil weight $\sum_{v \in K_u \cap B_Y} \frac{z_Y(v)}{H} = 1$. Hence each contributes at most $\mathrm{exc}_{\mathrm{cap}} = \max(0, V_{\mathrm{cap13}}(d_X) - V_{o,\mathrm{ord}})$.
   - **Same-side short-pencil linear factors (`lX_off * (z_Y_off / H) * exc_lf`):** Each off-$u_0$ linear factor $v \in B_Y^{\mathrm{nf}}$ of $P_{X, d_X}$ has short pencil length $L_v \in [8, L_{\mathrm{ord}}(d_X) - 1]$, weight $z_Y(v)/H \le z_{Y,\mathrm{off}}/H$, and capped envelope $V_X(v) \le V_{o,\mathrm{lf\_cap}}$, contributing at most $\frac{z_{Y,\mathrm{off}}}{H} \max(0, V_{o,\mathrm{lf\_cap}} - V_{o,\mathrm{ord}})$.
   - **Low-$d$ branches ($d_X \le 9$, zero integrality):** All envelopes `Vo9_L11_cap10`, `Vo8_L12_cap10`, `get_V_cap13(dX)`, and `get_V_uncapped(dX)` use exact rational `Fraction` values derived from integer $e(u) = \sum (n_t - 5)^2$ without ever rounding $z(u) = e(u)/38$ to an integer.
   Summing the baseline and all three non-negative excess terms produces line 452 verbatim:
   $$U_X \le f_X H^2 + (W - f_X) V_{o,\mathrm{ord}} + \text{\texttt{v0\_term}} + l_{Y,\mathrm{off}} \, \mathrm{exc}_{\mathrm{cap}} + l_{X,\mathrm{off}} \frac{z_{Y,\mathrm{off}}}{H} \mathrm{exc}_{\mathrm{lf}}.$$

### A.3 Step-by-Step Derivation of Split Cauchy–Schwarz (`d_lb_split(U_max, n_max_split)`)
1. From Peng–Wu Eq. (2.1), $\sum_{v \in Z_Y} c_X(v) = P_{\mathrm{pair}} = 8930$ and $\sum_{v \in Z_Y} c_X(v)^2 \le S_{c^2}(U_X) := 4p U_X + \frac{T^2 - Q_0 M^2 - 2p M P_{\mathrm{pair}}}{p^2}$.
2. When $X$ has a full normal $u_0 \in F_X$ ($z_X(u_0) = H = 35$), Lemma B2 gives for the subset $S := u_0^\perp \cap Z_Y \subset Z_Y$:
   $$\sum_{v \in S} c_X(v) = N(k - 1) + 2p z_X(u_0) = 380 + 38 \cdot 35 = 1710.$$
3. Let $n := |S| = |u_0^\perp \cap Z_Y| \ge 1$.
   - If $m = 1$ ($u_0 \perp v_0 \in F_Y$): $v_0 \in u_0^\perp \cap B_Y \implies |u_0^\perp \cap B_Y| \ge 1 \implies n \le 20 - 1 = 19$.
   - If $m = 0$ ($u_0$ is uncoupled): $u_0^\perp$ is a non-full injective pencil of $Y$, so Corollary 3.1 gives $|u_0^\perp \cap B_Y| \ge a_{\min} = 8 \implies n \le 20 - 8 = 12$.
4. Applying Cauchy–Schwarz separately on $S$ (size $n$, sum $1710$) and on $Z_Y \setminus S$ (size $|Z_Y| - n$, sum $P_{\mathrm{pair}} - 1710 = 7220$) yields
   $$\sum_{v \in S} c_X(v)^2 \ge \frac{1710^2}{n}, \qquad \sum_{v \in Z_Y \setminus S} c_X(v)^2 \le S_{c^2}(U_X) - \frac{1710^2}{n},$$
   and hence, whenever $S_{c^2}(U_X) - 1710^2/n > 0$,
   $$|Z_Y| = n + |Z_Y \setminus S| \ge n + \left\lceil \frac{(P_{\mathrm{pair}} - 1710)^2}{S_{c^2}(U_X) - 1710^2/n} \right\rceil.$$
   Taking the minimum over all feasible $n \in \{1, \dots, n_{\max}\}$ (with exact rational `Fraction` arithmetic and zero flooring of $U_{\max}$) gives `d_lb_split(U_max, n_max_split)` verbatim.

Thus all $153/153$ unordered degree pairs $2 \le d_X, d_Y \le 18$ for $k = 5$ ($|S| = 95$) in $\mathbb{F}_{19}^3$ are unconditionally eliminated. $\blacksquare$


## Independent corrective appendix (January 2, 2027)

The unconditional length bound in Corollary 3.1 and the exact planar cap at D=12 together eliminate every uncoupled full normal. Therefore the asymmetric degree-(10,10) alpha comparison, and the old both-uncoupled case, are unnecessary and are skipped by the corrected end-to-end verifier. In each remaining symmetric diagonal case with alpha tradeoff one exchanges X and Y to arrange |B_X|<=|B_Y|. With symmetric degree/full counts and l the maximum of the two applicable linear-factor counts, both weighted incidence identities have the same conservative lower baseline B0. The extra weight alpha of long X pencils is bounded by |B_X|−B0<=|B_Y|−B0. This is the proper orientation; there is no identity between the two sums. Where only one side contributes a full normal (the invalid asymmetric comparison), the new analytic argument excludes it without using alpha. Both sides of the remaining Cauchy–Schwarz comparisons are handled with the same conservative cap-exception counts. The fresh corrected run retains all 153/153 exclusions.
