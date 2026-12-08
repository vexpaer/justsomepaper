import numpy as np
from scipy.integrate import quad
from scipy.special import erfcx

# Test Theorem 27 (Cluster-Split + Walsh Coincidence + Scale-sqrt(beta) Dichotomy)
# with lam_pm-upgraded Theorem 21b at m = 5e7 and m = 5e8 for r1 in [15, 150]!
def thm21b_analytic_pm(r1, X):
    if X <= 0.0 or X >= r1:
        return 0.0
    ds = np.linspace(0.0, r1 - 1.0, 250)
    w_min = np.maximum(1.0, r1 - ds)
    f1 = np.log((abs(r1 - X) + ds) / w_min)
    f2 = np.log(1.0 + X / w_min)
    fg = np.minimum(f1, f2)
    lams = list(np.linspace(0.5 * np.log1p(X) / r1, 2.0 * np.log1p(X) / (r1 - 1.0), 12))
    lams.append(0.5 * (np.log1p(X) - np.log(max(1e-6, abs(1.0 - X)))) / r1)
    best = 0.0
    for lam in lams:
        if lam <= 0: continue
        val = lam + np.max(fg - lam * ds) + 0.002
        if val < best:
            best = val
    return best

def check_r1_analytic(m, r1, lam=0.25):
    beta = r1 / m
    s2 = beta * (1.0 + 2.0/r1) + 4.0/m
    s3 = beta**2 * (1.0 + 2.0/r1) + 8.0/(m*m)
    Kmax_b = 1.0 / (1.0 - lam)
    c_G = 1.0 - (Kmax_b + 1.0/lam) / r1
    S_B = 1.0 + Kmax_b / r1
    if c_G <= 0.25:
        return False, f"c_G={c_G:.2f}"

    X_grid = np.linspace(0.20, 6.0, 60)
    u21b_grid = np.array([thm21b_analytic_pm(r1, X) for X in X_grid])
    def b_tail(u):
        X = beta * u
        bB = (1.0/beta) * (-c_G * X + Kmax_b * np.log1p((S_B / Kmax_b) * X))
        b21 = 0.0
        if X <= 1.0 / 6.0:
            b21 = -0.20 * (X * X / beta)
        elif X <= 0.50:
            b21 = -(1.0 / 6.0) * (X * X / (r1 * beta))
        if 0.20 <= X <= 5.9:
            idx = min(int((X - 0.20) / (5.80 / 59.0)), 58)
            u_hi = max(u21b_grid[idx], u21b_grid[idx + 1]) + 0.002
            b21 = min(b21, m * u_hi)
        return min(bB, b21)

    bands = [(0.08, 0.15), (0.15, 0.25), (0.25, 0.40), (0.40, 2.0)]
    max_band = 0.0
    for (dlo, dhi) in bands:
        if dlo >= 0.40:
            def logF(u):
                bA = -dlo * u + 0.5 * s2 * u * u
                return min(bA, b_tail(u))
            L = min(0.30 / beta, 16.0 / dlo)
        else:
            t1 = max(0.0, 1.0 - dhi - 4.0/r1)
            cv = t1*t1 - 2.0*(dhi + 6.0/r1) - 4.0/r1
            X_max = min(0.30, 0.60 * max(cv, 0.05)) if cv > 0 else 0.25
            def logF(u):
                X = beta * u
                bt = b_tail(u)
                if X <= X_max:
                    bA = -dlo * u - 0.5 * cv * beta * u**2 + (s3 / (3.0*(1.0 - X_max))) * u**3
                    return min(bA, bt)
                return bt
            L = min(X_max / beta, 16.0 / dlo)
        em, _ = quad(lambda u: (0.0 if logF(u) < -700 else np.exp(logF(u))) * (s2 * u / (1.0 - beta*u)), 0, L, limit=200)
        eb = 0.0 if logF(L) < -700 else np.exp(logF(L))
        et, _ = quad(lambda u: 0.0 if logF(u) < -700 else np.exp(logF(u)), L, m, points=[0.3/beta, 1.0/beta, 3.0/beta], limit=200)
        tot = em + eb + 2.0 * et
        if tot > max_band: max_band = tot

    delta_hi = 0.08
    t1_B2 = max(0.0, 1.0 - delta_hi - 4.0/r1)
    cv_B2 = t1_B2*t1_B2 - 2.0*(delta_hi + 6.0/r1) - 4.0/r1
    if cv_B2 <= 0.05:
        return False, f"cv_B2={cv_B2:.3f}"
    X_max_B2 = min(0.30, 0.60 * cv_B2)
    def logF2(u):
        X = beta * u
        bt = b_tail(u)
        if X <= X_max_B2:
            bA = -0.5 * cv_B2 * beta * u**2 + (s3 / (3.0*(1.0 - X_max_B2))) * u**3
            return min(bA, bt)
        return bt
    L2 = min(X_max_B2 / beta, 10.0 / np.sqrt(cv_B2 * beta))
    F_L2 = 0.0 if logF2(L2) < -700 else np.exp(logF2(L2))
    tail2, _ = quad(lambda u: 0.0 if logF2(u) < -700 else np.exp(logF2(u)), L2, m, points=[X_max_B2/beta, 1.0/beta, 3.0/beta], limit=200)
    dL = 1.0 - beta * L2
    g1_L = s2 * L2 / dL; g1p_L = s2 / (dL*dL)
    ibp3, _ = quad(lambda u: (0.0 if logF2(u) < -700 else np.exp(logF2(u))) * ((s2*u/(1-beta*u))**3 + 3*(s2*u/(1-beta*u))*(s2/(1-beta*u)**2) + 2*s3/(1-beta*u)**3), 0, L2, limit=200)
    A_cut = 8.0
    M_min = A_cut * np.sqrt(beta)
    err_B2 = s2/(M_min**2) + F_L2*(1 + g1_L/M_min + (g1_L**2+g1p_L)/(M_min**2)) + ibp3/(M_min**2) + 2.0*tail2

    d_B1 = min(delta_hi, A_cut * np.sqrt(beta))
    t1_B1 = max(0.0, 1.0 - d_B1 - 4.0/r1)
    cv_B1 = t1_B1*t1_B1 - 2.0*(d_B1 + 6.0/r1) - 4.0/r1
    v_abs_max = s2 / beta
    min_g = 1e9
    for rm in np.linspace(0, A_cut, 7):
        im_m = np.sqrt(max(0.0, A_cut**2 - rm**2))
        for im in np.linspace(-im_m, im_m, 7):
            mh = rm + 1j * im
            for rv in [cv_B1, 0.5*(cv_B1+v_abs_max), v_abs_max]:
                iv_m = np.sqrt(max(0.0, v_abs_max**2 - rv**2))
                for iv in [-iv_m, 0.0, iv_m]:
                    sv = np.sqrt(2.0 * (rv + 1j*iv))
                    if sv.real < 0: sv = -sv
                    gh = abs(np.sqrt(np.pi)/sv * erfcx(mh/sv))
                    if gh < min_g: min_g = gh
    main_B1 = min_g / np.sqrt(beta)
    L1 = min(0.25/beta, 8.0/np.sqrt(cv_B1*beta))
    em1, _ = quad(lambda u: 0.0 if -0.5*cv_B1*beta*u**2 + s3/(3*(1-beta*u))*u**3 < -700 else np.exp(-0.5*cv_B1*beta*u**2)*np.expm1(s3/(3*(1-beta*u))*u**3), 0, L1, limit=200)
    gt1, _ = quad(lambda u: np.exp(-0.5*cv_B1*beta*u**2), L1, L1 + 20.0/np.sqrt(cv_B1*beta), limit=100)
    rB1 = (em1 + gt1 + tail2) / main_B1
    ok = (max_band < 0.99 and err_B2 < 0.99 and rB1 < 0.99)
    return ok, f"bands<={max_band:.3f}, B1={rB1:.3f}, B2={err_B2:.3f}"

failed_target = False
for m in [50000000.0, 500000000.0]:
    print(f"=== m = {m:.0e} ===")
    for r1 in [15, 20, 25, 30, 40, 60, 100]:
        best = None
        for lam in [0.15, 0.20, 0.25, 0.30]:
            ok, msg = check_r1_analytic(m, r1, lam)
            if ok:
                best = (lam, msg); break
        if best:
            print(f"  r1={r1:3d}: PASS (lam={best[0]:.2f}, {best[1]})")
        else:
            _, msg = check_r1_analytic(m, r1, 0.25)
            print(f"  r1={r1:3d}: FAIL ({msg})")
            if r1 >= 40:
                failed_target = True
if failed_target:
    raise SystemExit("Target-domain numerical smoke test failed")
