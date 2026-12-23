#!/usr/bin/env python3
"""
Round 221 Independent Strict Interval-Arithmetic Verifier
Author: Ximing Wang (AI-assisted computational verification)
Status: Unformalized (strict outward-rounded mpmath.iv certification; ZERO float(), ZERO float literals, ZERO numpy/scipy)

Verifies:
  PART 1 (Theorem 2.1): Parity-Orbit Identity s_odd(G) <= S_{-G} and Universal
      Linear Off-Mid-Rank Deficit Barrier Delta_G(r) >= delta - 2 across all odd
      primes 3 <= p <= 29 (elliptic, split/hyperbolic, unipotent, and even-order
      <F,-I>) plus composite odd d in {9, 15, 21, 25}, with exact sharpness.
  PART 2 (Proposition 3.1 & Theorem 3.1): Certified order-15 split/hyperbolic
      permutation-symmetric continuous WH(31) 15-SIC family P_{31,15}(t) and
      complement Q_{31,16}(t) (exact stabilizer Z/15Z, PEC(31)-orbit 3,813,248).
"""

import mpmath as mp

mp.mp.dps = 100
mp.iv.dps = 100


# ==============================================================================
# Strict Outward-Rounded Interval Arithmetic Primitives (100% mp.iv)
# ==============================================================================

def iv_real(s):
    return mp.iv.mpf(s)

def iv_zero():
    return mp.iv.mpf(0)

def iv_one():
    return mp.iv.mpf(1)

def iv_c0():
    return mp.iv.mpc(0, 0)

def iv_c1():
    return mp.iv.mpc(1, 0)

def iv_ci():
    return mp.iv.mpc(0, 1)

def iv_conj(z):
    return mp.iv.mpc(z.real, -z.imag)

def iv_sqr(x):
    """Exact outward-rounded interval square, guaranteed nonnegative lower bound."""
    if x.a >= 0:
        return x * x
    if x.b <= 0:
        nx = -x
        return nx * nx
    m = -x.a if (-x.a) > x.b else x.b
    top = mp.iv.mpf([m, m])
    sq = top * top
    return mp.iv.mpf([0, sq.b])

def iv_abs2(z):
    return iv_sqr(z.real) + iv_sqr(z.imag)

def iv_abs(x):
    if x.a >= 0:
        return x
    if x.b <= 0:
        return -x
    m = -x.a if (-x.a) > x.b else x.b
    return mp.iv.mpf([0, m])

def hi(x):
    return mp.mpf(x.b)

def lo(x):
    return mp.mpf(x.a)

def iv_exp_i_theta(theta):
    return mp.iv.mpc(mp.iv.cos(theta), mp.iv.sin(theta))

def iv_mat_inv(A_iv):
    """Build point-interval preconditioner R = [C, C] for subsequent strict mp.iv Krawczyk bound."""
    n = len(A_iv)
    M = [[(mp.mpf(A_iv[i][j].a) + mp.mpf(A_iv[i][j].b)) / 2 for j in range(n)] for i in range(n)]
    aug = [M[i][:] + [mp.mpf(1) if i == j else mp.mpf(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, 2 * n):
            aug[col][j] /= pv
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                if fac != 0:
                    for j in range(col, 2 * n):
                        aug[r][j] -= fac * aug[col][j]
    return [[mp.iv.mpf([aug[i][n + j], aug[i][n + j]]) for j in range(n)] for i in range(n)]


# ==============================================================================
# PART 1: Theorem 2.1 (Parity-Orbit Identity & Universal Linear Barrier)
# ==============================================================================

def verify_part1_theorem21():
    print("=== PART 1: Theorem 2.1 (Parity-Orbit Identity & Linear Off-Mid-Rank Barrier) ===")
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    total_cases = 0
    sharp_cases = 0

    for p in primes:
        families = []
        # (a) Odd elliptic k | (p+1), k >= 1, and even-order <F, -I> of order 2k
        for k in range(1, p + 2, 2):
            if (p + 1) % k == 0:
                m = (p + 1) // k
                ms = [m - 1] + [m] * (k - 1)
                S_G = (p * p - 1) // k + 1
                S_negG = 1
                assert sum(x * x for x in ms) == S_G
                assert sum(x % 2 for x in ms) <= S_negG
                families.append(("elliptic", k, ms, S_G, S_negG))
                ms_2k = [m // 2] * k + [m // 2 - 1] + [m // 2] * (k - 1)
                assert sum(ms_2k) == p
                S_G_2k = (S_G + S_negG) // 2
                assert sum(x * x for x in ms_2k) == S_G_2k
                families.append(("elliptic_2k", 2 * k, ms_2k, S_G_2k, S_G_2k))

        # (b) Odd split k | (p-1), k >= 3
        for k in range(3, p, 2):
            if (p - 1) % k == 0:
                m = (p - 1) // k
                ms = [m + 1] + [m] * (k - 1)
                S_G = (p * p - 1) // k + 1
                S_negG = 1
                assert sum(x * x for x in ms) == S_G
                assert sum(x % 2 for x in ms) <= S_negG
                families.append(("split", k, ms, S_G, S_negG))

        # (c) Unipotent k = p
        ms_u = [1] + [2] * ((p - 1) // 2) + [0] * ((p - 1) // 2)
        S_G_u = 2 * p - 1
        S_negG_u = 1
        assert sum(x * x for x in ms_u) == S_G_u
        assert sum(x % 2 for x in ms_u) == 1 <= S_negG_u
        families.append(("unipotent", p, ms_u, S_G_u, S_negG_u))

        for (kind, k_ord, ms, S_G, S_negG) in families:
            O_G = (S_G + S_negG) // 2 - 1
            dp = {0: 0}
            for mj in ms:
                ndp = {}
                for s, val in dp.items():
                    for rj in range(mj + 1):
                        ns = s + rj
                        nv = val + 2 * rj * (mj - rj)
                        if ns not in ndp or nv > ndp[ns]:
                            ndp[ns] = nv
                dp = ndp
            for r in range(1, p):
                delta = abs(p - 2 * r)
                Delta_min = (O_G - 1) - dp[r]
                assert Delta_min >= delta - 2
                total_cases += 1
                if kind in ("elliptic", "split") and k_ord >= (delta + 1) // 2:
                    assert Delta_min == delta - 2
                    sharp_cases += 1

    comp_cases = 0
    for (p1, p2) in [(3, 3), (3, 5), (3, 7), (5, 5)]:
        d = p1 * p2
        m1 = [1] + [2] * ((p1 - 1) // 2)
        m2 = [1] + [2] * ((p2 - 1) // 2)
        ms = [a * b for a in m1 for b in m2]
        assert sum(ms) == d
        S_G = (2 * p1 - 1) * (2 * p2 - 1)
        S_negG = 1
        assert sum(x * x for x in ms) == S_G
        assert sum(x % 2 for x in ms) == 1 <= S_negG
        O_G = (S_G + S_negG) // 2 - 1
        dp = {0: 0}
        for mj in ms:
            ndp = {}
            for s, val in dp.items():
                for rj in range(mj + 1):
                    ns = s + rj
                    nv = val + 2 * rj * (mj - rj)
                    if ns not in ndp or nv > ndp[ns]:
                        ndp[ns] = nv
            dp = ndp
        for r in range(1, d):
            delta = abs(d - 2 * r)
            Delta_min = (O_G - 1) - dp[r]
            assert Delta_min >= delta - 2
            comp_cases += 1

    print(f"  [PASS] Verified Delta_G(r) >= delta - 2 and s_odd(G) <= S_{{-G}} on {total_cases} prime-dim cases (0 violations).")
    print(f"  [PASS] Verified exact sharpness Delta*_G = delta - 2 on all {sharp_cases} cyclic cases with k >= (delta+1)/2.")
    print(f"  [PASS] Verified composite odd-dim abelian Weil subgroups (d in {{9,15,21,25}}): {comp_cases} rank cases (0 violations).")


# ==============================================================================
# PART 2: Proposition 3.1 & Theorem 3.1 (Order-15 Split WH(31) 15-SIC Family)
# ==============================================================================

X0_STRS = ['-1.105848226011406543610705904384393770376257892270637806651381167915866569455146271651', '3.204747202311273722687904500451690899253655643967410003612601172334218375304232767847', '-0.2092000758349861741793134320831865958670838023033078078755071615982649871837970108889', '-0.9151747514109870488212832441817673009465437363454226312762008435167179181494738355623', '-0.6090139662748093347949481648901962061364672306801766220075700566350671939066595615089', '-0.1897803310677686708489309997734698942632614526912083454488495879853927745650636491947', '-0.4656601758272859574982483589506757009053952314913195511043678254264605039621372930173', '-0.6104493671068663141910075762253830360931829891490600807810218465334290173024157422159', '4.034127084660879095178743617691176623550158333667597731672968060979748961449519796185', '-1.710841093232936966670907407541348188261580660046016492355873956293821627912670265829', '0.6656881579514160169794533601775494172773176246796181807536592793437113932275440533702', '-0.6511898500433350994514546542573298348894811266034151970487029494351149384827574411176', '-0.05537415326094646897832279221308768145586704539746317479675726925201938906877402601167', '-0.6144250008023458349189363956730665406454911784227544952389545735967843191440844359775', '1.28307022926778394716266040557487516652382006037476535750212099632517956312365584203', '-0.3874457315480508078614961993825148675243150068520301942268325419488512491643302977687', '0.8084863975701222993109873797918225737786565489487284681767475640569169915624095325089', '-0.7541261687092798957129928213241347098796595051224706458269467654547273561334268611637', '0.7529860626785338507032001545025717942567266942724839690632655449501541005276083849025', '0.3001917776454542009106011368459233775386502945805837315606235952767559258115483957136', '-0.01601697484498823087202522453647562642209747561479702229961872430206894051872047639703', '-0.6011956149023589238915944455170946535255798845247251999063716870729202928262358102859', '-0.1761318754893317371867582088915266150735905144473356520263786908362575486727850785655', '0.2495816998492506363487765628244422930503768529356820814864937403623893299449936620324', '-0.5785452744091026223125985065691073198451443874492596135087418901175444068373237991545', '0.6273661522767297182477580698139901846317924932331334898748115016571734980743923891187', '-0.5531889691515253860052457361846082972756536166853660520662430218629523799579892225741', '-1.424944662059502868878591671547117905147347996764245772800522405486136510802675949045', '-2.282702233901638628544632111585082663571072085173950920482834408189521100544513060014', '-0.217799936636948246998105232857120422415117035781213148425903770718486685498784956759', '-0.6991121915585921436099123730571127607597263827195307574993212930186752232467090113841']

def verify_part2_theorem31():
    print("\n=== PART 2: Theorem 3.1 (Order-15 Split Permutation WH(31) 15-SIC Family) ===")
    p = 31
    r = 15
    a_gen = 9
    k = 15
    a_inv = pow(a_gen, -1, p)
    assert a_inv == 7
    assert pow(a_gen, k, p) == 1 and pow(a_gen, 3, p) != 1 and pow(a_gen, 5, p) != 1

    perm = [(a_gen * j) % p for j in range(p)]
    cur = list(range(p))
    for s in range(1, k + 1):
        cur = [perm[x] for x in cur]
        tr_s = sum(1 for j in range(p) if cur[j] == j)
        if s < k:
            assert tr_s == 1
        else:
            assert tr_s == p and cur == list(range(p))
    print("  [PASS] Exact permutation U_F |j> = |9j mod 31>: U_F^15 = I_31, Tr(U_F^s) = +1 (1 <= s <= 14).")

    orbits = []
    seen = {0}
    for z in range(1, p):
        if z in seen:
            continue
        orb = []
        c = z
        for _ in range(k):
            orb.append(c)
            seen.add(c)
            c = (c * a_gen) % p
        orbits.append(orb)
    assert len(orbits) == 2

    two_pi = iv_real(2) * mp.iv.pi
    inv_sqrt_k = iv_one() / mp.iv.sqrt(iv_real(k))
    wk_pows = [iv_exp_i_theta(two_pi * iv_real(m) / iv_real(k)) for m in range(k)]

    B = []
    for t in range(k):
        cols = []
        if t == 0:
            e0 = [iv_c0()] * p
            e0[0] = iv_c1()
            cols.append(e0)
        for orb in orbits:
            v = [iv_c0()] * p
            for s, idx in enumerate(orb):
                v[idx] = wk_pows[(-s * t) % k] * inv_sqrt_k
            cols.append(v)
        B.append(cols)

    orth_err = mp.mpf(0)
    eig_err = mp.mpf(0)
    for t in range(k):
        lam = wk_pows[t]
        for c_idx, col in enumerate(B[t]):
            for j in range(p):
                diff = col[j] - lam * col[(a_gen * j) % p]
                e = hi(mp.iv.sqrt(iv_abs2(diff)))
                if e > eig_err:
                    eig_err = e
            for c2_idx, col2 in enumerate(B[t]):
                ip = iv_c0()
                for j in range(p):
                    ip = ip + iv_conj(col[j]) * col2[j]
                tgt = iv_c1() if c_idx == c2_idx else iv_c0()
                e = hi(mp.iv.sqrt(iv_abs2(ip - tgt)))
                if e > orth_err:
                    orth_err = e
    assert eig_err < mp.mpf('1e-90') and orth_err < mp.mpf('1e-90')
    print(f"  [PASS] Eigenbasis B_0..B_14 verified in 100-digit mp.iv: eig_err <= {mp.nstr(eig_err, 4)}, orth_err <= {mp.nstr(orth_err, 4)}.")

    orb_reps = []
    orb_map = {}
    oid = 0
    for u in range(p):
        for v in range(p):
            if (u, v) == (0, 0) or (u, v) in orb_map:
                continue
            orb_reps.append((u, v))
            for s in range(k):
                for sgn in (1, -1):
                    uu = (sgn * pow(a_gen, s, p) * u) % p
                    vv = (sgn * pow(a_inv, s, p) * v) % p
                    orb_map[(uu, vv)] = oid
            oid += 1
    assert oid == 32 and len(orb_map) == p * p - 1

    wp_pows = [iv_exp_i_theta(two_pi * iv_real(m) / iv_real(p)) for m in range(p)]
    D_coeffs = []
    for (u, v) in orb_reps:
        coeffs = [wp_pows[(16 * u * v + v * b) % p] for b in range(p)]
        D_coeffs.append((u, coeffs))

    cW = iv_one() / iv_real(4)
    x_fixed = iv_one() / iv_real(2)
    x0 = [iv_real(s) for s in X0_STRS]

    def eval_P_and_derivs(xvec, x31_val):
        P = [[iv_c0()] * p for _ in range(p)]
        dP_info = []
        z1 = mp.iv.mpc(xvec[0], xvec[1])
        z2 = mp.iv.mpc(xvec[2], xvec[3])
        s0 = iv_one() + iv_sqr(xvec[0]) + iv_sqr(xvec[1]) + iv_sqr(xvec[2]) + iv_sqr(xvec[3])
        inv_s0 = iv_one() / s0
        inv_s0_2 = inv_s0 * inv_s0
        u0 = [B[0][0][i] + B[0][1][i] * z1 + B[0][2][i] * z2 for i in range(p)]
        for i in range(p):
            ui = u0[i] * inv_s0
            for j in range(p):
                P[i][j] = P[i][j] + ui * iv_conj(u0[j])
        du0_list = [
            B[0][1],
            [iv_ci() * c for c in B[0][1]],
            B[0][2],
            [iv_ci() * c for c in B[0][2]],
        ]
        for m_i in range(4):
            dP_info.append((m_i, u0, du0_list[m_i], inv_s0, iv_real(2) * xvec[m_i] * inv_s0_2))
        for t in range(1, k):
            idx = 4 + 2 * (t - 1)
            xr = xvec[idx]
            xi = xvec[idx + 1] if (idx + 1) < 31 else x31_val
            zt = mp.iv.mpc(xr, xi)
            st = iv_one() + iv_sqr(xr) + iv_sqr(xi)
            inv_st = iv_one() / st
            inv_st_2 = inv_st * inv_st
            ut = [B[t][0][i] + B[t][1][i] * zt for i in range(p)]
            for i in range(p):
                ui = ut[i] * inv_st
                for j in range(p):
                    P[i][j] = P[i][j] + ui * iv_conj(ut[j])
            dP_info.append((idx, ut, B[t][1], inv_st, iv_real(2) * xr * inv_st_2))
            if idx + 1 < 31:
                dP_info.append((idx + 1, ut, [iv_ci() * c for c in B[t][1]], inv_st, iv_real(2) * xi * inv_st_2))
            else:
                dP_info.append((31, ut, [iv_ci() * c for c in B[t][1]], inv_st, iv_real(2) * xi * inv_st_2))
        return P, dP_info

    def eval_F_J(xvec, x31_val, need_col31=False):
        P, dP_info = eval_P_and_derivs(xvec, x31_val)
        F_iv = [iv_zero()] * 31
        ncols = 32 if need_col31 else 31
        J_iv = [[iv_zero()] * ncols for _ in range(31)]
        for eq_i in range(31):
            u_sh, coeffs = D_coeffs[eq_i]
            ov = iv_c0()
            for b in range(p):
                ov = ov + P[b][(b + u_sh) % p] * coeffs[b]
            F_iv[eq_i] = iv_abs2(ov) - cW
            for (v_idx, uvec, duvec, inv_s, coef_s) in dP_info:
                if v_idx >= ncols:
                    continue
                t_uu = iv_c0()
                t_du = iv_c0()
                for b in range(p):
                    bu = (b + u_sh) % p
                    cb = coeffs[b]
                    t_uu = t_uu + uvec[b] * iv_conj(uvec[bu]) * cb
                    t_du = t_du + (duvec[b] * iv_conj(uvec[bu]) + uvec[b] * iv_conj(duvec[bu])) * cb
                dov = t_du * inv_s - t_uu * coef_s
                J_iv[eq_i][v_idx] = iv_real(2) * (ov.real * dov.real + ov.imag * dov.imag)
        return F_iv, J_iv, P

    F0, J0, P0 = eval_F_J(x0, x_fixed, need_col31=False)
    res0_iv = iv_zero()
    for val in F0:
        a = iv_abs(val)
        if hi(a) > hi(res0_iv):
            res0_iv = a
    print(f"  [PASS] Center residual ||F(x_0)||_inf <= {mp.nstr(hi(res0_iv), 5)}.")

    R_iv = iv_mat_inv(J0)
    RF0_max = mp.mpf(0)
    for i in range(31):
        s = iv_zero()
        for j in range(31):
            s = s + R_iv[i][j] * F0[j]
        h = hi(iv_abs(s))
        if h > RF0_max:
            RF0_max = h

    rho = iv_real('1e-30')
    xB = [x0[i] + mp.iv.mpf([-rho.b, rho.b]) for i in range(31)]
    FB, JB, PB = eval_F_J(xB, x_fixed, need_col31=True)

    alpha_iv = iv_zero()
    for i in range(31):
        row_sum = iv_zero()
        for j in range(31):
            prod = iv_zero()
            for l in range(31):
                prod = prod + R_iv[i][l] * JB[l][j]
            entry = (iv_one() - prod) if i == j else (-prod)
            row_sum = row_sum + iv_abs(entry)
        if hi(row_sum) > hi(alpha_iv):
            alpha_iv = row_sum

    kraw_rhs = mp.iv.mpf([RF0_max, RF0_max]) + alpha_iv * rho
    assert hi(alpha_iv) < mp.mpf(1)
    assert hi(kraw_rhs) < lo(rho)
    print(f"  [PASS] Krawczyk certified on slice x_31 = 1/2, rho = 1.0e-30:")
    print(f"         ||R F(x_0)||_inf <= {mp.nstr(RF0_max, 5)}, alpha_31 <= {mp.nstr(hi(alpha_iv), 5)},")
    print(f"         ||R F(x_0)||_inf + alpha_31 * rho <= {mp.nstr(hi(kraw_rhs), 5)} < 1.0e-30.")

    max_ov_err = mp.mpf(0)
    for eq_i in range(32):
        u_sh, coeffs = D_coeffs[eq_i]
        ov = iv_c0()
        for b in range(p):
            ov = ov + PB[b][(b + u_sh) % p] * coeffs[b]
        e = hi(iv_abs(iv_abs2(ov) - cW))
        if e > max_ov_err:
            max_ov_err = e
    assert max_ov_err < mp.mpf('1e-26')
    print(f"  [PASS] All 960 non-zero WH(31) overlaps across B: max | |Tr(P D_p)|^2 - 1/4 | <= {mp.nstr(max_ov_err, 5)}.")

    tr_err = hi(iv_abs(sum((PB[i][i].real for i in range(p)), iv_zero()) - iv_real(r)))
    idem_err = mp.mpf(0)
    comm_err = mp.mpf(0)
    for i in range(p):
        for j in range(p):
            s = iv_c0()
            for l in range(p):
                s = s + PB[i][l] * PB[l][j]
            e = hi(mp.iv.sqrt(iv_abs2(s - PB[i][j])))
            if e > idem_err:
                idem_err = e
            ec = hi(mp.iv.sqrt(iv_abs2(PB[(a_gen * i) % p][(a_gen * j) % p] - PB[i][j])))
            if ec > comm_err:
                comm_err = ec
    assert tr_err < mp.mpf('1e-26') and idem_err < mp.mpf('1e-26') and comm_err < mp.mpf('1e-26')
    print(f"  [PASS] Projector axioms across B: |Tr(P)-15| <= {mp.nstr(tr_err, 4)}, ||P^2-P|| <= {mp.nstr(idem_err, 4)}, ||[P,U_F]|| <= {mp.nstr(comm_err, 4)}.")

    def compute_vP_and_grad(P_mat, dP_info_full=None):
        vPs = []
        dI_dx = [iv_zero()] * 32 if dP_info_full is not None else None
        for (u, v) in orb_reps:
            Q = [[P_mat[(i - u) % p][(j - u) % p] * wp_pows[(v * (i - j)) % p] for j in range(p)] for i in range(p)]
            M = [[iv_c0()] * p for _ in range(p)]
            for i in range(p):
                for j in range(p):
                    s = iv_c0()
                    for l in range(p):
                        s = s + P_mat[i][l] * Q[l][j]
                    M[i][j] = s
            vp = iv_zero()
            for i in range(p):
                for j in range(p):
                    vp = vp + (M[i][j] * M[j][i]).real
            vPs.append(vp)
            if dP_info_full is not None:
                QM = [[iv_c0()] * p for _ in range(p)]
                MP = [[iv_c0()] * p for _ in range(p)]
                for i in range(p):
                    for j in range(p):
                        s1 = iv_c0(); s2 = iv_c0()
                        for l in range(p):
                            s1 = s1 + Q[i][l] * M[l][j]
                            s2 = s2 + M[i][l] * P_mat[l][j]
                        QM[i][j] = s1
                        MP[i][j] = s2
                G_mat = [[QM[i][j] + MP[(i + u) % p][(j + u) % p] * wp_pows[(v * (j - i)) % p] for j in range(p)] for i in range(p)]
                fac_orb = iv_real(120) * vp
                for (v_idx, uvec, duvec, inv_s, coef_s) in dP_info_full:
                    Gu = [iv_c0()] * p
                    for i in range(p):
                        s = iv_c0()
                        for j in range(p):
                            s = s + G_mat[i][j] * uvec[j]
                        Gu[i] = s
                    uGu = iv_zero()
                    duGu = iv_zero()
                    for i in range(p):
                        uGu = uGu + (iv_conj(uvec[i]) * Gu[i]).real
                        duGu = duGu + (iv_conj(duvec[i]) * Gu[i]).real
                    dP_tr = iv_real(2) * duGu * inv_s - uGu * coef_s
                    dI_dx[v_idx] = dI_dx[v_idx] + fac_orb * dP_tr
        return vPs, dI_dx

    _, dP_B = eval_P_and_derivs(xB, x_fixed)
    vPs_B, dI_dx_B = compute_vP_and_grad(PB, dP_B)
    I2sq_B = iv_real(30) * sum((iv_sqr(v) for v in vPs_B), iv_zero())

    y0_iv = [iv_zero()] * 31
    y0_norm = mp.mpf(0)
    for i in range(31):
        s = iv_zero()
        for j in range(31):
            s = s - R_iv[i][j] * JB[j][31]
        y0_iv[i] = s
        h = hi(iv_abs(s))
        if h > y0_norm:
            y0_norm = h
    tang_err = (alpha_iv / (iv_one() - alpha_iv)) * mp.iv.mpf([y0_norm, y0_norm])
    err_rad = hi(tang_err)
    dx_dt_iv = [y0_iv[i] + mp.iv.mpf([-err_rad, err_rad]) for i in range(31)] + [iv_one()]

    dI_dt_iv = iv_zero()
    for i in range(32):
        dI_dt_iv = dI_dt_iv + dI_dx_B[i] * dx_dt_iv[i]
    dI_dt_abs_lo = lo(iv_abs(dI_dt_iv))
    assert dI_dt_abs_lo > mp.mpf(1)
    print(f"  [PASS] Certified PEC-invariant I_{{2,sq}}(P*_{{31,15}}) in [{mp.nstr(lo(I2sq_B), 16)}, {mp.nstr(hi(I2sq_B), 16)}].")
    print(f"  [PASS] Certified non-constancy: |dI_{{2,sq}}/dt| >= {mp.nstr(dI_dt_abs_lo, 5)} > 0 (uncountable PEC(31)-orbits).")

    min_gap = mp.mpf('1e9')
    for i in range(32):
        for j in range(i + 1, 32):
            gap = lo(iv_abs(vPs_B[i] - vPs_B[j]))
            assert gap > 0
            if gap < min_gap:
                min_gap = gap
    print(f"  [PASS] All 32 orbit values of v_P strictly disjoint (min gap >= {mp.nstr(min_gap, 6)}).")

    id_10 = orb_map[(1, 0)]
    id_01 = orb_map[(0, 1)]
    id_11 = orb_map[(1, 1)]
    v10 = vPs_B[id_10]
    v01 = vPs_B[id_01]
    v11 = vPs_B[id_11]
    gap_10 = [lo(iv_abs(vPs_B[o] - v10)) for o in range(32)]
    gap_01 = [lo(iv_abs(vPs_B[o] - v01)) for o in range(32)]
    gap_11 = [lo(iv_abs(vPs_B[o] - v11)) for o in range(32)]

    total_gl = 0
    excluded_gl = 0
    cand_gl = 0
    min_cand_gap = mp.mpf('1e9')
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0:
                continue
            for c in range(p):
                for det in (1, p - 1):
                    if a != 0:
                        d_vals = [((det + b * c) * pow(a, -1, p)) % p]
                    else:
                        if (b * c + det) % p == 0:
                            d_vals = range(p)
                        else:
                            d_vals = ()
                    for dv in d_vals:
                        total_gl += 1
                        o1 = orb_map[(a, c)]
                        o2 = orb_map[(b, dv)]
                        o3 = orb_map[((a + b) % p, (c + dv) % p)]
                        g = max(gap_10[o1], gap_01[o2], gap_11[o3])
                        if g > 0:
                            excluded_gl += 1
                            if g < min_cand_gap:
                                min_cand_gap = g
                        else:
                            cand_gl += 1
    assert total_gl == 59520 and excluded_gl == 59490 and cand_gl == 30
    print(f"  [PASS] Exhaustive v_P filter over all {total_gl:,} elements of GL_{{+-1}}(2, F_31):")
    print(f"         excluded all {excluded_gl:,} non-<F,-I> elements (incl. all 29,760 anti-unitary), min gap >= {mp.nstr(min_cand_gap, 6)}.")

    max_negI = mp.mpf('-1e9')
    for u in range(p):
        S_u = [iv_c0()] * p
        for i in range(p):
            ui = (u - i) % p
            for j in range(p):
                d_idx = (j - i) % p
                S_u[d_idx] = S_u[d_idx] + PB[i][j] * PB[(u - j) % p][ui]
        for v in range(p):
            val = iv_zero()
            for d_idx in range(p):
                val = val + (S_u[d_idx] * wp_pows[(v * d_idx) % p]).real
            h = hi(val)
            if h > max_negI:
                max_negI = h
    margin_negI = mp.mpf(r) - max_negI
    assert margin_negI > mp.mpf(5)
    print(f"  [PASS] Direct -I exclusion over all 961 displacements: max Re Tr <= {mp.nstr(max_negI, 6)} < 15 (margin >= {mp.nstr(margin_negI, 6)}).")

    orbit_size = (p * p * total_gl) // k
    assert orbit_size == 3813248
    print(f"  [PASS] Exact stabilizer Stab_{{PEC(31)}}(P*_{{31,15}}) = <U_F> ~= Z/15Z; exact PEC-orbit size = {orbit_size:,}.")
    print("\nALL ROUND 221 VERIFICATIONS PASSED (ZERO FLOATS, 100% STRICT MP.IV CERTIFIED).")


if __name__ == "__main__":
    verify_part1_theorem21()
    verify_part2_theorem31()
