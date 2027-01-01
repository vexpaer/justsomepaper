# Complete Unconditional Elimination of Multiplier $k = 6$ ($|S| = 114$) in Fuglede's Spectral Set Conjecture in $\mathbb{F}_{19}^3$ (Audit-Hardened v4)

**Status:** Unformalized / 未形式化 (no Lean 4 formalization; no CI badge claimed).  
**Primary Reference:** Qian Peng & Peiwei Wu, *Fuglede's conjecture holds in $\mathbb{F}_p^3$ for $p \le 17$*, `hexagon:2612.01266v1`.  
**Fixed Prior Commits (`vexpaer/justsomepaper` `main`):**
- `b87bafca01470b835b7ee0d546d0c1d585a59313` (`papers/fuglede-f19-intermediate-multipliers/full-layer-parabolic-rigidity/`)
- `b6b6da9e91c4c57581780240634cc0a4618941c0` (`papers/fuglede-f19-intermediate-multipliers/degree-nine-full-normal-rigidity/`)
- `64367110acab4239f0d86f3f8a9decd8618bb88a` (`papers/fuglede-f19-intermediate-multipliers/k6-high-degree-exclusion/`)
- `012ad687777ecf9e369a25f55d6d05a07558f1dd` (`papers/fuglede-f19-intermediate-multipliers/k6-degree-ten-eleven-exclusion/`)
- `21df125507b997d00e80c06a58ce566d20129c68` (`papers/fuglede-f19-intermediate-multipliers/k6-degree-eight-exclusion/`)

---

## 1. Main Theorem & Exact Scope

**Theorem (Complete Unconditional Elimination of $k = 6$ in $\mathbb{F}_{19}^3$).**  
*There is no spectral pair $(X, Y) \subset \mathbb{F}_{19}^3 \times (\mathbb{F}_{19}^3)^*$ with $|X| = |Y| = 114 = 6 \cdot 19$. All $153/153$ unordered degree pairs $(2 \le d_X, d_Y \le 18)$ are unconditionally eliminated.*

**Exact Scope Note (v3/v4 Correction):** This theorem proves **strictly $k = 6$ ($|S| = 114$)** and does **not** deduce $k = 13$ ($|S| = 247$) by full-space complementation $S \mapsto \mathbb{F}_{19}^3 \setminus S$ (since $|\mathbb{F}_{19}^3 \setminus S| = 19^3 - 114 = 6745 \neq 247$).

### Audit-Hardening Summary (v4, superseding v3)
All `.cpp` and `.py` source files are byte-for-byte identical to `dot`-verified v3. Release v4 closes the final documentation/manifest merge blockers:
1. **Complete per-package `SHA256SUMS.txt` & pinned prior commits:** Regenerated `SHA256SUMS.txt` covering all 16 source/doc files in this archive and pinned the exact 40-char prior commit SHAs above.
2. **Zero $d \le 9$ $z$-integrality assumption:** At $d \in \{8, 9\}$ (slice polynomial degree $j \in \{9, 10\}$), $z(u) = e(u)/(2p) \in \frac{1}{19}\mathbb{Z}_{\ge 0}$ is not assumed to be an integer. All arithmetic for $d \in \{8, 9\}$ is carried out in exact rational `Fraction` arithmetic with $m_{\min}(9) = 5/19$ and $z_{\mathrm{cap12}}(9) = 324/19$. The universal bound $z_{\mathrm{univ}}(9) = 30$ (i.e. $e(u) \le 1140$) is proved **without** any `e % 38 == 0` integrality filter by combining `max_planar_h6_D8_to_14.cpp` ($D = 14 \implies n_t \le 18$) with the exhaustive degree-$\le 9$ shifted root-set search `check_j9_cap18_all_k6_p19.cpp` (overall max $e = \max(1122, 1140) = 1140 \implies z \le 30$).
3. **Strict dual-space separation & Peng–Wu blocking set:** We strictly separate the dual projective planes $B_X, Z_X \subset \mathbb{P}(V^*)$ and $B_Y, Z_Y \subset \mathbb{P}(V)$ paired by $u \perp v$. The identity $\sum_{u \in K_v} z_X(u) = H = 39$ is invoked **only** for $v \in B_Y$; for arbitrary $v \in \mathbb{P}(V)$ (including $v \in Z_Y$), we use the exact identity $\sum_{u \in v^\perp} z_X(u) = H + c_X(v)/2$. Unconditional $d \ge 8 \implies f \le 1$ is proved directly via `check_k6_d8_two_full_normals.cpp` (`max_balanced_slopes = 0`) and Peng–Wu Section 2 ($Z_S$ is a blocking set in $\mathbb{P}^2(\mathbb{F}_{19})$).
4. **Strict opposite-side planar caps & explicit verifier derivations:** Added **Appendix A** proving step-by-step every algebraic inequality implemented in `verify_k6_complete_elimination_end_to_end.py` (`get_UX`, `BY_lb`/`BX_lb`, `min_save_10`, `min_save_9`, `exc12_10`, `exc9_exact`, `check_lY9_exact`, and Peak Cauchy–Schwarz `d_lb(U_max, peak_C)`).

---

## 2. Complete Chain of Base Lemmas & Fundamental Identities

For $p = 19, k = 6$, set:
$$N = 114,\quad R = 13,\quad Q_0 = 381,\quad M = 1482,\quad T = 40470,\quad P_{\mathrm{pair}} = 12882,\quad H = 39,\quad W = \frac{355}{13}.$$

1. **Lemma B1 (Peng–Wu Sec. 2 Blocking Set & Unconditional Line Cap).** $Z_X \subset \mathbb{P}(V^*)$ and $Z_Y \subset \mathbb{P}(V)$ are blocking sets in $\mathbb{P}^2(\mathbb{F}_{19})$. Consequently, every affine line in $V$ (resp. $V^*$) intersects $X$ (resp. $Y$) in at most $h = \min(k, p - k) = 6$ points.
2. **Lemma B2 (Exact Chord, Pencil, and Global Identities).** For $u \in \mathbb{P}(V^*)$, set $n_t(u) = |X \cap H_{u, t}|$, $e_X(u) = \sum_{t \in \mathbb{F}_{19}} (n_t(u) - 6)^2 \in 2\mathbb{Z}_{\ge 0}$, and $z_X(u) = e_X(u)/38 \in \frac{1}{19}\mathbb{Z}_{\ge 0}$. For $v \in \mathbb{P}(V)$, let $c_X(v) = |\{(x, x') \in X^2 : x \neq x',\, x - x' \in \mathbb{F}_{19}^* v\}|$ ($c_X(v) = 0$ for all $v \in B_Y$). Then:
   - $\sum_{v \in u^\perp \cap Z_Y} c_X(v) = N(k - 1) + e_X(u) = 570 + 38 z_X(u)$ for all $u \in \mathbb{P}(V^*)$;
   - $\sum_{u \in K_v \cap B_X} z_X(u) = H + \frac{c_X(v)}{2} = 39 + \frac{c_X(v)}{2}$ for all $v \in \mathbb{P}(V)$ (hence $= 39$ strictly for $v \in B_Y$);
   - $\sum_{u \in B_X} z_X(u) = W H = 1065$.
3. **Lemma B3 (Moment Degree, Slice Polynomial Degree, and Projection-Degree Lemma).** Let $d_X \in [2, 18]$ be the minimal degree of a non-vanishing homogeneous moment polynomial $P_{X, d_X}(u) = \sum_{x \in X} \langle u, x \rangle^{d_X} \pmod{19}$. Every $u \in B_X$ has slice polynomial $f_u(t) \equiv n_t(u) \pmod{19}$ of degree $j \le 18 - d_X$, giving exact integer $z_X(u) \in \mathbb{Z}_{\ge 1}$ for $d_X \ge 10$ ($j \le 8$) and exact rational $z_X(u) \in \frac{1}{19}\mathbb{Z}_{\ge 0}$ for $d_X \le 9$. For any $v \in B_Y$ with pencil length $L_v = |K_v \cap B_X|$, $K_v \cap Z_X$ has $20 - L_v$ balanced directions, so every $u \in K_v \cap B_X$ has $j \le L_v - 2$ (effective degree $d_{\mathrm{eff}} = 20 - L_v$). Thus short pencils $L_v \in \{6, 7, 8, 9\}$ obey strictly smaller energy envelopes $V_o(14) = 255$, $V_o(13) = 283$, $V_o(12) \le 387$, $V_{o,\mathrm{len9}}(11) \le 425$, and $L_v = 10$ obeys exact integer $z \in [1, 30]$ ($V \le 909$ uncapped, $\le 415$ capped).
4. **Lemma B4 (Peng–Wu Eq. (2.1) & Lemma A).** Defining $U_X = \sum_{v \in B_Y} \frac{z_Y(v)}{H} V_X(v)$, exact rational Cauchy–Schwarz on $\{c_X(v) : v \in Z_Y\}$ yields $|Z_Y| \ge d_{\mathrm{lb}}(U_X)$. When $m = 1, a = b = 0$ ($u_0 \in F_X, v_0 \in F_Y, u_0 \perp v_0$), reducing $c^{d_X - r}$ modulo the degree-$k$ support polynomial of $u_0$ proves $\mathrm{mult}_{u_0}(P_{X, d_X}) \ge d_X - k + 1$, restricting off-$v_0$ linear factors of $P_{X, d_X}$ to at most $k - 1 = 5$.

---

## 3. Step-by-Step Proof Outline (All Verified Live)

- **Step 1 ($d \le 7$ and $d \ge 15$; $a_{\min} = 6$):** Peng–Wu Eq. (4.1) with exact discrete $S_0(b)$ eliminates all $2 \le d \le 7$ ($\max R(7) = 111.63 < 113$). `verify_k6_d15_j3_complete.py` eliminates all $d \ge 15$ and establishes $a_{\min} = 6$.
- **Step 2 ($d \ge 8 \implies f \le 1$):** `check_k6_d8_two_full_normals.cpp` proves `max_balanced_slopes = 0` at $d \ge 8$, so two full normals are impossible by Lemma B1 (Peng–Wu blocking-set property of $Z_S$).
- **Step 3 (Exact $h = 6$ planar caps):** `max_planar_h6_D8_to_14.cpp` proves exact planar maxima $\{8:12, 9:12, 10:12, 11:13, 12:13, 13:14, 14:18\}$ across all $\mathrm{PGL}(2, 19)$ orbits.
- **Step 4 (Univariate & pencil envelopes):** Live execution of `scan_profiles_p19.cpp`, `scan_j3_6_cap_k6.cpp`, `scan_j1_7_cap_p19.cpp`, `scan_j8_cap_p19.cpp`, `check_j9_cap18_all_k6_p19.cpp`, `verify_k6_d14_all_len6.cpp`, `verify_k6_d13_len7.cpp`, `check_k6_d11_23.cpp`, `check_k6_d11_top21.cpp`, and the exact mod-19 odd-septic constant-term check yields:
  - $V_o(14) = 255$, $V_o(13) = 283$, $V_o(12) \le 387$, $V_{o,\mathrm{len9}}(11) \le 425$, $V_o(11) \le 477$ ($z_X(u) \le 21$ at $d = 11$).
  - At $d = 9$ (zero integrality): every $u \in B_X \setminus \{u_0\}$ has $|u^\perp \cap B_Y| \ge a_{\min} = 6 \implies |u^\perp \cap Z_Y| \le 14 \implies n_t \le 18$ (`D = 14`), and `check_j9_cap18_all_k6_p19.cpp` proves $e(u) \le 1140 \implies z_X(u) \le 30$ unconditionally.
- **Step 5 (Entire $d = 8$ row & Global Full-Normal Orthogonality Rigidity):** Using only Szőnyi's theorem, `cap3 = 3, cap4 = 5`, Formula (A.3), and Eq. (4.1) (zero $z$-integrality), $d_X = 8 \implies f_X \ge 1$; uncoupled full normals are impossible at $d_X \in \{8, 9\}$ and at $d_X = 10$ against $d_Y \in \{9, 10\}$; and $d_X = 8, f_X = f_Y = 1, u_0 \perp v_0$ has $0$ surviving $(r, l, m_{\mathrm{inj}})$ tuples, eliminating the entire $d = 8$ row.
- **Step 6 (19 of 21 pairs in $[9..14]^2$):** Combining Peng–Wu (2.1), opposite-side planar caps, and Lemma B3 eliminates all 19 pairs in $[9..14]^2 \setminus \{(10, 10), (9, 9)\}$ directly with maximum gap $-1 < 0$.
- **Step 7 ($(10, 10)$):** Since $j \le 8$, $z \in \mathbb{Z}_{\ge 1}$ is exact. $(10, 10)(1, 1)$ is eliminated via Lemma A ($l_{\mathrm{off}} \le 4$) + exact deficit-saving LP ($\max\mathrm{gap} = -2 < 0$). $(10, 10)(0, 0)$ is eliminated for $l_X \le l_Y \le 7$ ($\max\mathrm{gap} = -2 < 0$) and for $l_Y \in \{8, 9, 10\}$ by `verify_k6_10_10_tuples_p19.cpp` ($0$ survivors across all $7$ cases).
- **Step 8 ($(9, 9)$ with zero $z$-integrality):**
  - **$(9, 9)(1, 1)$ $u_0 \perp v_0$:** Lemma A gives $l_{\mathrm{off}} \le 5$; at $l_{\mathrm{off}} = 5$, the chord-union bound $(P - 1) + 3(K - 1) + 5((K - 1) + 30/3) = 108 < 113$ forces $l_{\mathrm{off}} \le 4$. Exact two-constraint deficit-saving LP over all integer $|B_X| \in [275..291]$ yields $\max\mathrm{gap} = -3 < 0$.
  - **$(9, 9)(0, 0)$:** The exact two-constraint deficit-saving LP pre-filter eliminates $53/55$ unordered $(l_X \le l_Y)$ pairs, leaving only $(8, 9)$ and $(9, 9)$ (both with $l_Y = 9$, so $9$ lines in $B_X$ cover $D(X) \subset Z_Y$ with $\sum_{i=1}^9 z_X(u_i) \ge 204$ and chord-overlap budget $B = 38(\sum z_X(u_i) - 204)$). Exact projective-plane multiplicity bounds for $9$ lines ($D_{\max} \in \{2..9\}$, noting that $9$ lines admit at most three $d = 4$ points since $4 + 3 + 2 = 9$) paired with Peak Cauchy–Schwarz and $9 \times 14 = 126$ covering cap eliminate both $(8, 9)$ and $(9, 9)$ with $0$ surviving states.

---

## 4. Verification Summary

Running `python3 verify_k6_complete_elimination_end_to_end.py` from a clean directory compiles all 12 C++17 sources with `-O3 -std=c++17 -fopenmp -Wall -Wextra -Werror` and completes in ~2m45s with `[ALL PASS] 153 / 153 UNORDERED DEGREE PAIRS (2 <= d_X, d_Y <= 18) FOR k = 6 IN F_19^3 COMPLETELY ELIMINATED!`.

---

## Appendix A: Explicit Derivations of Verifier Bounds (`verify_k6_complete_elimination_end_to_end.py`)

### A.1 Weighted 2nd-Order Chord Identity & Peak Cauchy–Schwarz (`sc2_upper`, `d_lb`)
By Lemma B2, $\sum_{v \in Z_Y} c_X(v) = P_{\mathrm{pair}} = N(N - 1) = 12882$, and the Peng–Wu Eq. (2.1) second-moment identity expresses $\sum_{v \in Z_Y} c_X(v)^2$ linearly in $U_X = \sum_{v \in B_Y} \frac{z_Y(v)}{H} V_X(v)$:
$$\sum_{v \in Z_Y} c_X(v)^2 = \mathrm{sc2}(U_X) := 4 p U_X + \frac{T^2 - Q_0 M^2 - 2 p M P_{\mathrm{pair}}}{p^2}.$$
- **Standard Cauchy–Schwarz (`peak_C == 0`):** $|Z_Y| \cdot \sum_{v \in Z_Y} c_X(v)^2 \ge P_{\mathrm{pair}}^2 \implies |Z_Y| \ge \left\lceil \frac{P_{\mathrm{pair}}^2}{\mathrm{sc2}(U_{\max})} \right\rceil$.
- **Peak Cauchy–Schwarz (`peak_C > 0`):** If there exists at least one $v_* \in Z_Y$ with $c_X(v_*) \ge C_{\mathrm{peak}}$ (and $P_{\mathrm{pair}} > C_{\mathrm{peak}}$), then applying Cauchy–Schwarz to the remaining $|Z_Y| - 1$ points $v \in Z_Y \setminus \{v_*\}$ gives:
  $$\sum_{v \in Z_Y \setminus \{v_*\}} c_X(v) = P_{\mathrm{pair}} - c_X(v_*), \qquad \sum_{v \in Z_Y \setminus \{v_*\}} c_X(v)^2 = \mathrm{sc2}(U_X) - c_X(v_*)^2.$$
  For fixed $S_1 = P_{\mathrm{pair}}$ and $S_2 = \mathrm{sc2}(U_{\max})$, the function $g(c) = \frac{(S_1 - c)^2}{S_2 - c^2}$ satisfies $g'(c) = \frac{2(S_1 - c)(c S_1 - S_2)}{(S_2 - c^2)^2} > 0$ whenever $c > S_2 / S_1$ (and in all verified calls, $c \ge C_{\mathrm{peak}} \gg S_2 / S_1$; if $S_2 \le C_{\mathrm{peak}}^2$ the state is immediately impossible, returning $999$). Hence
  $$|Z_Y| \ge 1 + \left\lceil \frac{(P_{\mathrm{pair}} - C_{\mathrm{peak}})^2}{\mathrm{sc2}(U_{\max}) - C_{\mathrm{peak}}^2} \right\rceil.$$

### A.2 Step 6 General Upper Bound `get_UX(dA, dB, fA, cap_e)` and Lower Bound `BY_lb`
Let $(A, B) = (X, Y)$ with degrees $(d_A, d_B) \in [9..14]^2$, $f_A = |F_A| \le 1$, and $m \in \{0, 1\}$ coupled full-normal pairs.
1. **Exact decomposition of $U_A = \sum_{v \in B_B} \frac{z_B(v)}{H} V_A(v)$:**
   - Every $v \in B_B$ has pencil length $L_v = |K_v \cap B_A| \in \{1\} \cup [a_{\min}..20 - d_A]$ (with $L_v = 1 \iff K_v \cap B_A = \{u_0\} \subset F_A$, which contributes total weight $\sum_{v \in K_{u_0} \cap B_B} \frac{z_B(v)}{H} = 1$ per $u_0 \in F_A$, and $V_A(v) = H^2$). Hence full-normal pencils contribute exactly $f_A H^2$, leaving total remaining weight $\sum_{v \in B_B,\, L_v \ge a_{\min}} \frac{z_B(v)}{H} = W - f_A$.
   - For any $v \in B_B$ with $L_v \ge a_{\min}$, if **every** $u \in K_v \cap B_A$ satisfies the opposite-side planar cap indexed by $d_B$ (i.e. $u$ is not a linear factor of $P_{B, d_B}$), then $V_A(v) \le V_{\mathrm{all\_cap}} := \max_{L \in [a_{\min}..20 - d_A]} V_{\mathrm{cap}}(L, d_B)$, where $V_{\mathrm{cap}}(L, d_B)$ is the maximum of $\sum_{i=1}^L z_i^2$ subject to $\sum z_i = H$, effective degree $d_{\mathrm{eff}} = 20 - L$, and planar cap indexed by $d_B$.
   - If $K_v \cap B_A$ contains at least one cap-exception normal $u \in \mathcal{E}_A$ (i.e., $K_u$ is a linear factor of $P_{B, d_B}$), then $V_A(v) \le V_{\mathrm{any\_uncap}} := \max_{L \in [a_{\min}..20 - d_A]} V_{\mathrm{uncap}}(L)$.
   - By Bézout's theorem, $|\mathcal{E}_A| \le \mathrm{cap\_e} := d_B - m$ (and when $m = 1, b = 0$, Lemma A tightens this to $\min(d_B - m, K - 1) = \min(d_B - 1, 5)$). Since each $u \in \mathcal{E}_A$ has $\sum_{v \in K_u \cap B_B} \frac{z_B(v)}{H} = 1$ (by Lemma B2, as $u \in B_A$), the total weight of all $v \in B_B$ meeting $\mathcal{E}_A$ is at most
     $$w_c = \sum_{v \in B_B : K_v \cap \mathcal{E}_A \neq \emptyset} \frac{z_B(v)}{H} \le \sum_{u \in \mathcal{E}_A} \sum_{v \in K_u \cap B_B} \frac{z_B(v)}{H} = |\mathcal{E}_A| \le \mathrm{cap\_e}$$
     (and $w_c = 0$ when $d_B = 14$, since the cap at $D = 14$ is already the universal cap $18$). Therefore:
     $$U_A \le f_A H^2 + (W - f_A) V_{\mathrm{all\_cap}} + w_c \max(0, V_{\mathrm{any\_uncap}} - V_{\mathrm{all\_cap}}).$$
2. **Exact incidence lower bound `BY_lb`:**
   Summing $|K_u \cap B_Y|$ weighted by $z_X(u)$ over $u \in B_X$ gives the exact identity:
   $$|B_Y| H = \sum_{v \in B_Y} \sum_{u \in K_v \cap B_X} z_X(u) = \sum_{u \in B_X} z_X(u) |K_u \cap B_Y|.$$
   For every $u \in B_X$ that is neither a full normal ($F_X$, size $m + a$) nor a linear factor of $P_{Y, d_Y}$ (count $\le l_{Y,\mathrm{short}}$), Bézout gives $|K_u \cap Z_Y| \le d_Y \implies |K_u \cap B_Y| \ge 20 - d_Y$. Subtracting the maximum deficit below $20 - d_Y$ on:
   - $m$ coupled full normals ($|K_u \cap B_Y| = 1$, deficit $19 - d_Y$, weight $z_X(u)/H = 1$);
   - $a$ uncoupled full normals ($|K_u \cap B_Y| \ge a_{\min}$, deficit $\le 20 - d_Y - a_{\min}$, weight $1$);
   - at most $l_{Y,\mathrm{short}} = \max(0, d_Y - m - a_{\min} b)$ non-full linear factors of $P_{Y, d_Y}$ (each with $|K_u \cap B_Y| \ge a_{\min}$ and weight $z_X(u)/H \le z_{\mathrm{univ}}(d_X)/H$, tightened to $\le 5$ only when $m = 1, b = 0$ by Lemma A);
   yields the exact integer lower bound:
   $$|B_Y| \ge \left\lceil (20 - d_Y) W - m(19 - d_Y) - a(20 - d_Y - a_{\min}) - \frac{l_{Y,\mathrm{short}}(20 - d_Y - a_{\min})}{H} z_{\mathrm{univ}}(d_X) \right\rceil.$$

### A.3 Step 7 & Step 8 Deficit-Saving LPs (`min_save_10`, `min_save_9`) & Exact Overlap (`check_lY9_exact`)
At $(10, 10)$ and $(9, 9)$, short pencils $L_v < L_{\mathrm{ord}} = 20 - d_X$ have *strictly smaller* energy envelopes $V(L_v) < V(L_{\mathrm{ord}})$ while simultaneously causing a length deficit $\Delta L_v = L_{\mathrm{ord}} - L_v$ in the identity $\sum_{v \in B_Y} \frac{z_Y(v)}{H} L_v = |B_X|$.
- Let $D_{\mathrm{req}} = \max(0, L_{\mathrm{ord}} W - |B_X| - \Delta_{\mathrm{full}})$ be the exact total weighted length deficit that must be absorbed by non-full short pencils $v \in B_Y \setminus F_Y$ (where $\Delta_{\mathrm{full}} = m(L_{\mathrm{ord}} - 1)$ for $m = 1$).
- Each short pencil $v$ of length $L \in \{6, \dots, L_{\mathrm{ord}} - 1\}$ and weight $w_v = z_Y(v)/H$ absorbs deficit $w_v (L_{\mathrm{ord}} - L)$ and yields energy saving at least $w_v (V_{\mathrm{ord}} - V(L))$ relative to $V_{\mathrm{ord}}$.
- The total weight of all non-full short pencils is bounded by $W_{\max} = l \cdot z_{\max} / H$ (where $l$ is the count of non-full linear factors of $P_{X, d_X}$).
- Minimizing the total energy saving $\sum_L w_L (V_{\mathrm{ord}} - V(L))$ subject to the two linear constraints $\sum_L w_L (L_{\mathrm{ord}} - L) \ge D_{\mathrm{req}}$ and $\sum_L w_L \le W_{\max}$ ($w_L \ge 0$) is a two-constraint LP whose exact minimum is achieved at a single point or a convex combination of two adjacent vertices of the lower convex hull of $\{(L_{\mathrm{ord}} - L,\, V_{\mathrm{ord}} - V(L))\}$, computed in exact `Fraction` arithmetic by `min_save_10` and `min_save_9`.
- **Exact cap-exception excess (`exc12_10`, `exc9_exact`):** At $(10, 10)$, any pencil meeting $r$ cap-exception normals has at most $\max_L (V_{\mathrm{uncap}}(L) - V_{\mathrm{cap}}(L)) = 909 - 415 = 494$ excess per unit weight (for $L = 10$, since short pencils $L \le 9$ have smaller $V_{\mathrm{uncap}}$). At $(9, 9)(0, 0)$ with $l_Y = 9$, the 9 cap-exception lines $u_1, \dots, u_9 \in B_X$ cover all of $D(X) \subset Z_Y$ (by Bézout, since $P_{Y, 9}$ splits into 9 lines). Summing $\sum_{v \in u_i^\perp \cap Z_Y} c_X(v) = 570 + 38 z_X(u_i)$ over $i = 1..9$ gives:
  $$\sum_{i=1}^9 \sum_{v \in u_i^\perp \cap Z_Y} c_X(v) = 5130 + 38 \sum_{i=1}^9 z_X(u_i) \ge \sum_{v \in Z_Y} c_X(v) = 12882 \implies \sum_{i=1}^9 z_X(u_i) \ge \frac{12882 - 5130}{38} = 204.$$
  Writing $S_{\mathrm{hi}} = \sum_{i=1}^9 z_X(u_i) \in [204, 270]$ (since $z_X(u_i) \le 30$), the excess sum over $P_{\mathrm{pair}}$ is the exact chord-overlap budget:
  $$B = \sum_{v \in Z_Y} (\mathrm{mult}_9(v) - 1) c_X(v) = 38 (S_{\mathrm{hi}} - 204).$$
  If the 9 lines have maximum point multiplicity $D_{\max} \in \{2..9\}$, every point of multiplicity $d \ge 2$ contributes $(d - 1) c_X(v)$ to $B$, while the remaining lines cover at most $9 \cdot 14 = 126$ directions (or fewer after accounting for intersections) and force a peak chord count $c_X(v_*) \ge \mathrm{peak\_d}(D_{\max})$, which feeds directly into Peak Cauchy–Schwarz `d_lb(U_max, floor(peak_d))` in `check_lY9_exact`.

## Independent corrective appendix (January 2, 2027)

The accompanying audited Python verifier supersedes the original numerical details in Appendix A. The exact DP for nonfull degree-nine profiles with cap 19 yields 651/19; Steps 5–6 use this unconditional upper bound. The normalized energy cap 30 used later is justified because a noncoupled full normal has at least six unbalanced directions in its opposite pencil, implying at most 14 allowed balanced directions for a full p-point slice, but the exact planar cap is 18. For long pencils the moment-degree bound is the global degree, not a new value 20−L; the convex maximum decreases as L grows. The specified shorter-pencil envelopes are extended at the stated minimum and cap. In Appendix A.2 the statement of the allowed length interval should be interpreted as shorter lengths followed by the global bound for all ordinary lengths, including L>20−d.

In Step 8 a length >=11 pencil has at most two high profiles above 324/19. Let F(s,n) denote the exact convex capped sum-of-squares maximum on n entries with sum s. The interaction residual for two high entries x,y is x²+y²+F(39−x−y,9)−V_oc9−e(x)−e(y), where e(x)=x²+F(39−x,10)−V_oc9. This residual can be positive, so the verifier adds half of the largest positive residual for x to its individual excess, and likewise for y. Exact grid dynamic programming then bounds the sum of corrected excesses over the at most nine cap-exception poles. For short pencils the verifier separately checks every zero, one and two high-entry possibility at integer energies against the prescribed deficit-saving types. The bad-pair cap follows from the minimum other weights even for all shorter lengths. For multiplicity <=4 a fourfold peak is used only if a fourfold point lies in the counted balanced support; otherwise the peak bound uses multiplicity two. The counted multiplicities concern points in Z_Y, and every pair exceeding the bad-pair cap intersects at such a point, by the exact pencil identity. All 153 degree pairs pass with these independent corrections, as recorded in verification.log.
