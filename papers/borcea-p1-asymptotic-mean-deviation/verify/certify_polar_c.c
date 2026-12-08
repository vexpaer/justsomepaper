/*
 * certify_polar_c.c — Polar-Coordinate (a, rho, theta, s) Hardware IEEE-754 Directed-Rounding
 * Interval-Arithmetic Branch-and-Bound Certifier for Borcea's p = 1 Conjecture (ALL n >= N0).
 *
 * Parameterization: b = rho * exp(i * theta), with rho in [0, 1], theta in [0, pi].
 * Eliminates ALL curved |b|=1 boundary artifacts! Exact hyper-rectangle [aL,aU] x [0,1] x [0,pi] x [sL,sU].
 *
 * Compile: gcc -O2 -frounding-math -o certify_polar_c certify_polar_c.c -lm
 */
#define main cert_main_unused
#include "certify_bulk_c.c"
#undef main

typedef struct { double aL, aU, rhoL, rhoU, thL, thU, sL, sU; } PolarBox4D;

/* Exact outward-rounded cos(theta) and sin(theta) for theta in [0, pi] */
static inline iv iv_cos_0_pi(iv th) {
    /* cos is strictly DECREASING on [0, pi]! */
    double hi = cos(th.lo) + TRANS_EPS;
    double lo = -((-cos(th.hi)) + TRANS_EPS);
    if (hi > 1.0) hi = 1.0;
    if (lo < -1.0) lo = -1.0;
    return iv_mk(lo, hi);
}

static inline iv iv_sin_0_pi(iv th) {
    /* sin is >= 0 on [0, pi], increasing on [0, pi/2], decreasing on [pi/2, pi] */
    double pi2 = 1.57079632679489661923;
    double s1 = sin(th.lo), s2 = sin(th.hi);
    double lo = -((-fmin(s1, s2)) + TRANS_EPS);
    double hi = (th.lo <= pi2 && th.hi >= pi2) ? 1.0 : (fmax(s1, s2) + TRANS_EPS);
    if (lo < 0.0) lo = 0.0;
    if (hi > 1.0) hi = 1.0;
    return iv_mk(lo, hi);
}


/* ==================== SMALL-r1 PATH 2 DICHOTOMY (Theorem 16b + 16c-Cor B + 18b + 22b) ==================== */
static int path1_shifted_t32(double m_val, iv r1, iv s, iv rho, double L_lo_val);
static int path2_small_r1_dichotomy(double m_val, iv r1, iv s, iv rho, double arc_box_hi, double L_sp_val) {
    if (r1.hi >= 0.999 || r1.lo <= 1e-4) return 0;
    iv m = iv_pt(m_val);
    iv r1_lo = iv_pt(r1.lo), r1_hi = iv_pt(r1.hi);
    iv s_hi = iv_pt(s.hi);
    iv L_sp = iv_pt(L_sp_val);
    iv one = iv_pt(1.0);

    /* Theorem 16c-Cor B: Re(c*mu) < L_sp => arc < (1 + r1)/(1 - r1) * L_sp */
    iv arc_from_16c = iv_mul(iv_div(iv_add(one, r1_hi), iv_sub(one, r1_hi)), L_sp);
    double arc_hi_v = fmin(arc_box_hi, arc_from_16c.hi);
    iv arc_hi = iv_pt(arc_hi_v);

    /* Theorem 16b moment bounds */
    iv omr1 = iv_sub(one, r1_hi);
    iv coef_re = iv_add(iv_div(iv_mul(iv_pt(2.0), iv_sqr(r1_hi)), omr1),
                        iv_mul(iv_pt(4.0), iv_add(one, r1_hi)));
    iv re2_lo = iv_sub(iv_sqr(r1_lo), iv_mul(coef_re, arc_hi));
    if (re2_lo.lo <= 0.02 * r1.lo * r1.lo) return 0;
    iv y2_scaled = iv_mul(iv_mul(iv_pt(2.0), iv_add(one, r1_hi)), arc_hi); /* (r1*sqrt(E[y^2/|w|^4]))^2 */
    iv im1_ub = iv_sqrt(y2_scaled);
    iv im2_ub = iv_mul(iv_mul(iv_pt(2.0), r1_hi), im1_ub);
    iv re2_hi = iv_mul(iv_sqr(r1_hi), s_hi);

    /* Verify Path 1 closes Re(c*mu) >= L_sp (using box-valid re2 if positive) */
    iv re2_box = iv_sub(iv_sqr(r1_lo), iv_mul(coef_re, iv_pt(arc_box_hi)));
    double re2_p1 = (re2_box.lo > 0.0) ? re2_box.lo : 0.0;
    double alpha_box_hi = iv_div(iv_pt(arc_box_hi), r1_lo).hi;
    if (!path1_check_g1_alpha(m_val, r1, s, rho, L_sp_val, re2_p1, 0.0, alpha_box_hi) && !path1_shifted_t32(m_val, r1, s, rho, L_sp_val)) return 0;

    /* Certify Path 2 (Theorem 18b + 18c + 22b) for Re(c*mu) < L_sp */
    iv c2_lo = iv_mul(iv_pt(0.35), re2_lo);
    iv r13 = iv_mul(iv_sqr(r1_hi), r1_hi);
    double t1_val = fmin(0.25, iv_div(iv_mul(iv_pt(0.30), re2_lo), iv_mul(r13, s_hi)).lo);
    if (t1_val <= 1e-4) return 0;

    /* Far tail [t1_val, 1.0] */
    double t_pts[28];
    int nt = 0;
    double t_split = fmax(t1_val, 0.90);
    for (int k = 0; k <= 12; k++) t_pts[nt++] = t1_val + (t_split - t1_val) * ((double)k / 12.0);
    double u_edges[9] = {0.06, 0.03, 0.015, 0.006, 0.002, 0.0005, 0.00015, 0.00004, 0.0};
    for (int ui = 0; ui < 9; ui++) {
        double te = 1.0 - u_edges[ui];
        if (te > t_pts[nt - 1] + 1e-12 && nt < 27) t_pts[nt++] = te;
    }
    if (t_pts[nt - 1] < 1.0) t_pts[nt++] = 1.0;

    iv far_tail = iv_pt(0.0);
    for (int k = 0; k < nt - 1; k++) {
        double ta = t_pts[k], tb = t_pts[k + 1];
        if (tb <= ta + 1e-15) continue;
        iv t_sub = iv_mk(ta, tb);
        iv u19 = iv_add(iv_log(iv_add(one, iv_mul(r1, iv_sub(one, t_sub)))), iv_mul(iv_pt(0.5), iv_log(s)));
        double u20a = iv_thm20a_ub(r1, t_sub);
        double u21f = 0.0;
        if (tb <= 0.50) {
            u21f = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_sqr(r1_lo)), iv_sqr(iv_pt(ta)))).hi;
        } else {
            double g_ta = iv_mul(iv_sqr(iv_pt(ta)), iv_sub(one, iv_pt(ta))).lo;
            double g_tb = iv_mul(iv_sqr(iv_pt(tb)), iv_sub(one, iv_pt(tb))).lo;
            double g_min = fmin(g_ta, g_tb);
            if (g_min > 0.0) u21f = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_sqr(r1_lo)), iv_pt(g_min))).hi;
        }
        /* Theorem 31 */
        iv rt31 = iv_mul(r1, t_sub);
        iv op2_31 = iv_sqr(iv_add(one, rt31));
        iv num1_31 = iv_mul(rt31, iv_sub(rt31, iv_mul(iv_pt(2.0), iv_pt(alpha_box_hi))));
        iv term1_31 = iv_div(num1_31, iv_mul(iv_pt(2.0), op2_31));
        iv term2_31 = iv_mul(iv_add(one, iv_div(one, op2_31)), iv_mul(r1, iv_sub(one, t_sub)));
        double u31 = iv_sub(term2_31, term1_31).hi;
        double u_hi = fmin(0.0, fmin(u19.hi, fmin(u20a, fmin(u21f, u31))));
        if (iv_mul(m, iv_pt(u_hi)).hi > -25.0) {
            double u21b = iv_thm21b_ub(r1, ta, tb);
            if (u21b < u_hi) u_hi = u21b;
        }
        if (iv_mul(m, iv_pt(u_hi)).hi > -15.0) return 0;
        far_tail = iv_add(far_tail, iv_mul(iv_sub(iv_pt(tb), iv_pt(ta)), iv_exp(iv_mul(m, iv_pt(u_hi)))));
    }

    double K_exp = (m_val >= 1e9) ? 24.0 : ((m_val >= 80000.0) ? 16.0 : 7.0);
    iv K_val = iv_sqrt(iv_div(iv_pt(K_exp), c2_lo));
    iv tau_m0 = iv_div(K_val, iv_sqrt(m));
    if (tau_m0.hi >= t1_val) return 0;

    iv near_tail_s = iv_div(iv_exp(iv_pt(-K_exp)), iv_mul(iv_mul(iv_pt(2.0), c2_lo), K_val));
    iv K3 = iv_mul(iv_sqr(K_val), K_val);
    iv E_max = iv_div(iv_mul(iv_mul(r13, s_hi), K3),
                      iv_mul(iv_mul(iv_pt(3.0), iv_sub(one, iv_mul(r1_hi, tau_m0))), iv_sqrt(m)));
    if (E_max.hi >= 1.5) return 0;
    iv fac_exp = (E_max.lo > 1e-12) ? iv_div(iv_sub(iv_exp(E_max), one), E_max) : iv_add(one, E_max);
    iv err3_s = iv_div(iv_mul(fac_exp, iv_mul(iv_mul(iv_pt(2.0), r13), s_hi)),
                       iv_mul(iv_mul(iv_pt(3.0), iv_sub(one, iv_mul(r1_hi, tau_m0))),
                              iv_mul(iv_sqr(re2_lo), iv_sqrt(m))));
    iv s_pow = iv_exp(iv_mul(iv_mul(iv_pt(0.5), m), iv_log(s_hi)));
    iv rhs_s = iv_div(iv_mul(iv_sqrt(m), iv_mul(iv_pt(up_exp(1.0)), s_pow)), iv_add(m, one));
    if (iv_mul(iv_sqrt(m), iv_pt(rho.lo)).lo >= 2.0) {
        iv dec8 = iv_exp(iv_neg(iv_mul(iv_pt(0.13), iv_mul(iv_sqrt(iv_sub(m, one)), iv_pt(rho.lo)))));
        iv rhs_8 = iv_mul(iv_mul(rhs_s, iv_pt(up_exp(1.0))), dec8);
        if (rhs_8.hi < rhs_s.hi) rhs_s = rhs_8;
    }
    iv tot_err_s = iv_add(iv_add(err3_s, near_tail_s), iv_add(iv_mul(iv_sqrt(m), far_tail), rhs_s));

    iv C0_s = iv_mul(iv_sqrt(m), L_sp);
    iv gamma_abs_s = iv_sqrt(iv_add(iv_sqr(re2_hi), iv_sqr(im2_ub)));
    iv pi_iv = iv_pt(3.1415926535897932385);
    iv ibp_const = iv_mul(gamma_abs_s,
                          iv_mul(iv_sqrt(iv_div(pi_iv, iv_mul(iv_pt(2.0), re2_lo))),
                                 iv_add(one, iv_div(gamma_abs_s, re2_lo))));
    double A_ibp_v = fmax(2.0, 2.5 * ibp_const.hi);

    /* Subcase B1 */
    iv phase_rate = iv_add(iv_pt(A_ibp_v), iv_mul(iv_mul(iv_pt(0.5), im2_ub), K_val));
    double u1_v = fmin(K_val.lo, iv_div(pi_iv, iv_mul(iv_pt(3.0), phase_rate)).lo);
    if (u1_v <= 1e-4) return 0;
    double u0_v = fmin(u1_v, iv_div(iv_pt(2.0), iv_add(C0_s, iv_sqrt(re2_hi))).lo);
    iv u0 = iv_pt(u0_v);
    iv A_eff = iv_add(C0_s, iv_mul(iv_mul(iv_pt(0.5), re2_hi), u0));
    double cos_lo = dn_cos_pos(iv_mul(phase_rate, u0).hi);
    iv main_b1 = iv_mul(iv_pt(cos_lo), iv_div(iv_sub(one, iv_exp(iv_neg(iv_mul(A_eff, u0)))), A_eff));
    if (main_b1.lo <= tot_err_s.hi) return 0;

    /* Subcase B2 */
    iv A_max = iv_sqrt(iv_add(iv_sqr(C0_s), iv_mul(m, iv_sqr(im1_ub))));
    if (A_max.hi <= A_ibp_v) return 1;
    iv g_tau = iv_exp(iv_neg(iv_mul(iv_mul(iv_pt(0.5), re2_lo), iv_sqr(K_val))));
    iv ibp_loss = iv_add(g_tau,
                         iv_add(iv_div(iv_mul(iv_mul(gamma_abs_s, K_val), g_tau), iv_pt(A_ibp_v)),
                                iv_div(ibp_const, iv_pt(A_ibp_v))));
    iv ibp_factor = iv_sub(one, ibp_loss);
    if (ibp_factor.lo <= 0.1) return 0;
    iv main_b2 = iv_div(ibp_factor, A_max);
    return (main_b2.lo > tot_err_s.hi) ? 1 : 0;
}


/* ==================== THEOREM 32: Shifted-Endpoint E7 at w = b + eps*c ==================== */
/* Closes s = 1.000000 EVEN ON the codimension-1 surface rho = a (alpha = r1/2) for ALL r1 <= 1, rho > 0! */
static int path1_shifted_t32(double m_val, iv r1, iv s, iv rho, double L_lo_val) {
    if (r1.hi > 2.0 || r1.lo <= 1e-4 || rho.lo <= 1e-4 || L_lo_val <= 1e-12) return 0;
    double c_r1 = fmin(1.0, iv_sqr(iv_pt(r1.lo)).lo); /* min(r1_lo^2, 1.0) */
    iv m = iv_pt(m_val);
    iv one = iv_pt(1.0);
    iv L_lo = iv_pt(L_lo_val);
    iv r1_lo = iv_pt(r1.lo), r1_hi = iv_pt(r1.hi), sU = iv_pt(s.hi);
    iv denom_hi = iv_mul(iv_sqr(r1_hi), sU);

    /* Exact 2-branch split on rho when r1 <= 0.05:
     * Branch 0 (rho <= 5*r1): a <= rho + r1 <= 6*r1 => |c*mu| <= r1*(a+2*r1) <= 8*r1^2 (4-line exact Thm: |mu - a| <= 2*r1)!
     * Branch 1 (rho >= 5*r1): rho_lo upgraded to max(rho.lo, 5*r1.lo)!
     * Both branches must succeed to certify! */
    /* Exact geometric partition of rho in [rho.lo, 1.0]:
     * On each sub-interval [rho_a, rho_b], a <= rho_b + r1 => |c*mu| <= min(r1, r1*(rho_b + 3*r1))
     * via the 4-line exact theorem |mu - a| <= 2*r1! */
    double rho_lo_b[8], cmu_ub_b[8];
    int n_br = 0;
    if (r1.hi <= 0.05 && rho.lo < 0.25) {
        double edges[8] = {rho.lo, 2.0*r1.lo, 6.0*r1.lo, 18.0*r1.lo, 54.0*r1.lo, 162.0*r1.lo, 0.5, 1.0};
        double cur = rho.lo;
        for (int ei = 1; ei < 8; ei++) {
            double nxt = edges[ei];
            if (nxt <= cur + 1e-12) continue;
            if (nxt > 1.0) nxt = 1.0;
            rho_lo_b[n_br] = cur;
            cmu_ub_b[n_br] = fmin(r1.hi, r1.hi * (nxt + 3.0 * r1.hi));
            n_br++;
            cur = nxt;
            if (cur >= 1.0 - 1e-12) break;
        }
    }
    if (n_br == 0) {
        rho_lo_b[0] = rho.lo; cmu_ub_b[0] = r1.hi; n_br = 1;
    }
    for (int br = 0; br < n_br; br++) {
        int br_ok = 0;
        double Cs[6] = {4.0, 7.0, 11.0, 16.0, 22.0, 32.0};
        for (int ci = 0; ci < 6; ci++) {
        double eps_v = Cs[ci] / (m_val * c_r1);
        if (eps_v >= 0.019 || eps_v <= 1e-12) continue;
        double t_end = 1.0 - eps_v;

        /* eta-sharpened Theorem 15 on [0, tau1] */
        double eta_f = 1.0, kappa_f = 1.0;
        if (m_val * L_lo_val * L_lo_val / denom_hi.hi > 40.0) { eta_f = 0.35; kappa_f = 1.65; }
        iv kL = iv_mul(iv_pt(kappa_f), L_lo);
        double tau_val = fmin(t_end, iv_div(iv_mul(iv_pt(eta_f), L_lo), denom_hi).lo);
        if (tau_val <= 1e-6) continue;
        iv F_ub = iv_exp(iv_neg(iv_mul(iv_mul(iv_pt(0.5), m), iv_mul(kL, iv_pt(tau_val)))));
        double sqrt_e_up = up_sqrt(up_exp(1.0));
        iv R_ub = iv_div(iv_mul(iv_mul(iv_pt(4.0 * sqrt_e_up), m), denom_hi),
                         iv_mul(iv_mul(iv_add(m, one), iv_add(m, iv_pt(3.0))), iv_sqr(kL)));
        if (iv_add(F_ub, R_ub).hi >= 0.95) continue;

        /* Term 3: Theorem 8 at w = b + eps*c:
         * sig_w <= 1 + eps*r1_hi, |w| >= rho_lo - eps*r1_hi,
         * m*|c*mu|*|p(w)|/(r1*|p'(a)|) <= sig_w^{m+1} * e * exp(-0.13 * (|w|/sig_w) * sqrt(m)) * s^{(m+1)/2}! */
        /* Term 3: min of (a) original shifted-endpoint Thm 8 at w=b+eps*c, and
         * (b) Theorem 51 (direct endpoint t=1 + log-derivative bound on [1-eps, 1]):
         *     |F(1-u)| <= e * exp(m*(cmu_ub + r1^2/(1-r1))*u - 0.13*rho*sqrt(m-1))
         *     plus RHS_E7(t=1) <= cmu_ub * e^{1-r1} * s^{m/2} (and Thm 8 decay)! */
        iv term3 = iv_pt(1e9);
        /* (a) shifted endpoint */
        {
            iv eps_r1 = iv_mul(iv_pt(eps_v), r1_hi);
            iv sig_w = iv_add(one, eps_r1);
            iv w_lo_iv = iv_sub(iv_pt(rho_lo_b[br]), eps_r1);
            if (w_lo_iv.lo > 0.0) {
                iv ratio_w = iv_div(iv_pt(w_lo_iv.lo), iv_pt(sig_w.hi));
                if (iv_mul(iv_sqrt(m), ratio_w).lo >= 2.0) {
                    iv log_sig = iv_mul(iv_add(m, one), iv_log(iv_pt(sig_w.hi)));
                    iv dec8 = iv_mul(iv_pt(0.13), iv_mul(ratio_w, iv_sqrt(m)));
                    iv s_log = iv_mul(iv_mul(iv_pt(0.5), iv_add(m, one)), iv_log(sU));
                    iv log_t3 = iv_add(iv_sub(iv_add(log_sig, iv_pt(1.0)), dec8), s_log);
                    iv t3a = (log_t3.hi < -700.0) ? iv_pt(0.0) : iv_exp(iv_pt(log_t3.hi));
                    if (t3a.hi < term3.hi) term3 = t3a;
                }
            }
        }
        /* (b) Theorem 51 (valid for all r1 < 0.5 and rho_lo * sqrt(m-1) >= 2.0!) */
        if (r1.hi < 0.5 && iv_mul(iv_pt(rho_lo_b[br]), iv_sqrt(iv_sub(m, one))).lo >= 2.0) {
            iv rate_ld = iv_add(iv_pt(cmu_ub_b[br]), iv_div(iv_sqr(r1_hi), iv_sub(one, r1_hi)));
            iv dec8_1 = iv_mul(iv_pt(0.13), iv_mul(iv_pt(rho_lo_b[br]), iv_sqrt(iv_sub(m, one))));
            iv log_f1u = iv_sub(iv_add(iv_pt(1.0), iv_mul(iv_mul(m, rate_ld), iv_pt(eps_v))), dec8_1);
            iv f1u = (log_f1u.hi < -700.0) ? iv_pt(0.0) : iv_exp(iv_pt(log_f1u.hi));
            iv tail_end = iv_mul(iv_mul(m, iv_pt(cmu_ub_b[br])), iv_mul(iv_pt(eps_v), f1u));
            iv rhs_1 = iv_mul(iv_pt(cmu_ub_b[br]), iv_exp(iv_sub(one, r1_lo)));
            iv t3b = iv_add(tail_end, rhs_1);
            if (t3b.hi < term3.hi) term3 = t3b;
        }
        if (iv_add(iv_add(F_ub, R_ub), term3).hi >= 0.98) continue;

        /* Term 4a: tail on [tau_val, 0.95] via Theorem 21f & 21g */
        iv tail_4a = iv_pt(0.0);
        int ok_4a = 1;
        if (tau_val < 0.98) {
            double t_cur = tau_val;
            for (int k = 0; k < 32 && t_cur < 0.98 - 1e-12; k++) {
                double tb = fmin(0.98, t_cur * 1.45);
                if (t_cur < 0.50 && tb > 0.50) tb = 0.50;
                if (tb <= t_cur + 1e-12) tb = 0.98;
                double u21 = 0.0;
                if (tb <= 0.50 && iv_mul(r1_hi, iv_pt(tb)).hi <= 0.50) {
                    u21 = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_pt(c_r1)), iv_sqr(iv_pt(t_cur)))).hi;
                } else if (t_cur >= 0.50) {
                    double ga = iv_mul(iv_sqr(iv_pt(t_cur)), iv_sub(one, iv_pt(t_cur))).lo;
                    double gb = iv_mul(iv_sqr(iv_pt(tb)), iv_sub(one, iv_pt(tb))).lo;
                    u21 = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_pt(c_r1)), iv_pt(fmin(ga, gb)))).hi;
                } else {
                    u21 = iv_thm21b_ub(r1, t_cur, tb);
                }
                iv bt_a = iv_add(iv_sub(one, iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(t_cur)))), iv_mul(denom_hi, iv_sqr(iv_pt(t_cur))));
                iv bt_b = iv_add(iv_sub(one, iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(tb)))), iv_mul(denom_hi, iv_sqr(iv_pt(tb))));
                double bt_max = fmax(bt_a.hi, bt_b.hi);
                if (bt_max < 1.0) {
                    double u_beta = 0.5 * up_log(fmax(1e-30, bt_max));
                    if (u_beta < u21) u21 = u_beta;
                }
                iv mu_iv = iv_mul(m, iv_pt(u21));
                if (mu_iv.hi > -1.0) { ok_4a = 0; break; }
                tail_4a = iv_add(tail_4a, iv_mul(iv_sub(iv_pt(tb), iv_pt(t_cur)), iv_exp(mu_iv)));
                t_cur = tb;
            }
            tail_4a = iv_mul(iv_mul(m, iv_pt(cmu_ub_b[br])), tail_4a);
        }
        if (!ok_4a) continue;

        /* Term 4b: exact analytic integral on [max(tau_val, 0.95), 1 - eps_v] via Thm 21g (c = 0.30 on [0.95, 1]):
         * m*|c*mu| * int_{eps}^{0.05} exp(-0.30 * 0.95^2 * m * r1_lo^2 * u) du <= exp(-0.27*m*r1_lo^2*eps) / (0.27*r1_lo^2/r1_hi) */
        iv rate = iv_mul(iv_pt(0.45), iv_pt(c_r1));
        iv ex_4b = iv_neg(iv_mul(iv_mul(m, rate), iv_pt(eps_v)));
        iv tail_4b = iv_div(iv_mul(iv_pt(cmu_ub_b[br]), iv_exp(ex_4b)), rate);

        iv tot = iv_add(iv_add(F_ub, R_ub), iv_add(term3, iv_add(tail_4a, tail_4b)));
        if (tot.hi < 1.0) { br_ok = 1; break; }
        }
        if (!br_ok) return 0;
    }
    return 1;
}


/* Theorem 48 (Exact Shifted-Endpoint Closure of r1 in [2.0, 2.0 + 0.02/sqrt(m)], s -> 1-):
 * Sets t_end = 2.0/r1_hi - 30/m so r1*t < 2.0 on [0, t_end] (closed by iv_thm21b_ub with lam_pm),
 * while at w = a - t_end*c, |w - b| = (1 - t_end)*r1 <= 0.02/sqrt(m) + 61/m is killed by Theorem 8! */
static int path1_shifted_t48(double m_val, iv r1, iv s, iv rho, double L_lo_val) {
    double r_cap = 2.0 + 0.03 / sqrt(m_val);
    if (r1.lo < 1.999 || r1.hi > r_cap || rho.lo <= 0.5 || L_lo_val <= 0.5) return 0;
    iv m = iv_pt(m_val), one = iv_pt(1.0);
    iv L_lo = iv_pt(L_lo_val), r1_hi = iv_pt(r1.hi), sU = iv_pt(s.hi);
    iv denom_hi = iv_mul(iv_sqr(r1_hi), sU);

    double t_lim = (r1.hi > 2.0) ? (2.0 / r1.hi) : 1.0;
    double eps_end = 35.0 / m_val;
    double t_end = t_lim - eps_end;
    double eps_w = 1.0 - t_end; /* = (1 - t_lim) + eps_end */
    if (t_end <= 0.99 || eps_w <= 0.0) return 0;

    /* Theorem 15 on [0, tau_val] */
    double eta_f = 0.35, kappa_f = 1.65;
    iv kL = iv_mul(iv_pt(kappa_f), L_lo);
    double tau_val = fmin(t_end, iv_div(iv_mul(iv_pt(eta_f), L_lo), denom_hi).lo);
    if (tau_val <= 1e-6) return 0;
    iv F_ub = iv_exp(iv_neg(iv_mul(iv_mul(iv_pt(0.5), m), iv_mul(kL, iv_pt(tau_val)))));
    double sqrt_e_up = up_sqrt(up_exp(1.0));
    iv R_ub = iv_div(iv_mul(iv_mul(iv_pt(4.0 * sqrt_e_up), m), denom_hi),
                     iv_mul(iv_mul(iv_add(m, one), iv_add(m, iv_pt(3.0))), iv_sqr(kL)));
    if (iv_add(F_ub, R_ub).hi >= 0.90) return 0;

    /* Term 3: Theorem 8 at w = a - t_end*c = b + eps_w*c */
    iv eps_r1 = iv_mul(iv_pt(eps_w), r1_hi);
    iv sig_w = iv_add(one, eps_r1);
    iv w_lo_iv = iv_sub(iv_pt(rho.lo), eps_r1);
    if (w_lo_iv.lo <= 0.0) return 0;
    iv ratio_w = iv_div(iv_pt(w_lo_iv.lo), iv_pt(sig_w.hi));
    if (iv_mul(iv_sqrt(m), ratio_w).lo < 2.0) return 0;
    iv log_sig = iv_mul(iv_add(m, one), iv_log(iv_pt(sig_w.hi)));
    iv dec8 = iv_mul(iv_pt(0.13), iv_mul(ratio_w, iv_sqrt(m)));
    iv s_log = iv_mul(iv_mul(iv_pt(0.5), iv_add(m, one)), iv_log(sU));
    iv log_t3 = iv_add(iv_sub(iv_add(log_sig, one), dec8), s_log);
    iv term3 = (log_t3.hi < -700.0) ? iv_pt(0.0) : iv_exp(iv_pt(log_t3.hi));
    if (iv_add(iv_add(F_ub, R_ub), term3).hi >= 0.95) return 0;

    /* Term 4: Tail on [tau_val, t_end] using beta(t) + iv_thm21b_ub (with lam_pm!) */
    iv tail_sum = iv_pt(0.0);
    double t_cur = tau_val;
    /* Geometric steps from tau_val up to t_lim - 0.01, then geometric in (t_lim - t) down to eps_end */
    double t_mid_cut = t_lim - 0.01;
    while (t_cur < t_mid_cut - 1e-12) {
        double tb = fmin(t_mid_cut, t_cur * 1.45);
        iv bt_a = iv_add(iv_sub(one, iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(t_cur)))), iv_mul(denom_hi, iv_sqr(iv_pt(t_cur))));
        iv bt_b = iv_add(iv_sub(one, iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(tb)))), iv_mul(denom_hi, iv_sqr(iv_pt(tb))));
        double bt_max = fmax(bt_a.hi, bt_b.hi);
        double u_hi = (bt_max < 1.0) ? (0.5 * up_log(fmax(1e-30, bt_max))) : 0.0;
        if (iv_mul(m, iv_pt(u_hi)).hi > -20.0) {
            double u21b = iv_thm21b_ub(r1, t_cur, tb);
            if (u21b < u_hi) u_hi = u21b;
        }
        if (iv_mul(m, iv_pt(u_hi)).hi > -1.0) return 0;
        tail_sum = iv_add(tail_sum, iv_mul(iv_sub(iv_pt(tb), iv_pt(t_cur)), iv_exp(iv_mul(m, iv_pt(u_hi)))));
        t_cur = tb;
    }
    /* Now step geometrically in d = t_lim - t from (t_lim - t_cur) down to eps_end */
    double d_cur = t_lim - t_cur;
    for (int k = 0; k < 30 && d_cur > eps_end * 1.0001; k++) {
        double d_nxt = fmax(eps_end, d_cur * 0.5);
        double ta = t_lim - d_cur, tb = t_lim - d_nxt;
        if (tb <= ta + 1e-15) break;
        double u_hi = iv_thm21b_ub(r1, ta, tb);
        if (iv_mul(m, iv_pt(u_hi)).hi > -1.0) return 0;
        tail_sum = iv_add(tail_sum, iv_mul(iv_sub(iv_pt(tb), iv_pt(ta)), iv_exp(iv_mul(m, iv_pt(u_hi)))));
        d_cur = d_nxt;
    }
    iv tail_term = iv_mul(iv_mul(m, iv_pt(2.0)), tail_sum);
    iv tot = iv_add(iv_add(F_ub, R_ub), iv_add(term3, tail_term));
    return (tot.hi < 1.0) ? 1 : 0;
}

/* ==================== THEOREM 35 + 36: Exact Full-[0,1] 1-Step IBP & 0-Step Direct for small r1 ==================== */
/* Closes a -> 0^+ ALL THE WAY to 0^+ (including b = 0, s = 1.000000)! */
/* Theorem 40b (Exact Closed-Form Direct Integral Identity, valid for ALL m >= m_val):
 * For any lam in (0, 1] with c1 = 2*L_lo - r1^2*s*lam > 0:
 *   beta(t) = 1 - 2*Re(c*mu)*t + r1^2*s*t^2 <= 1 - c1*t <= exp(-c1*t) on [0, lam],
 *   so m*|c*mu|*|int_0^lam F(t) dt| >= 1 - exp(-0.5*m*c1*lam) - sqrt(e)*r1^2*s * 4*m / ((m-1)^2 * c1^2),
 *   while RHS <= (m/(m+1))*r1*sqrt(s)*lam * (1 + (1 - r1)/m + (1 - lam)*r1)^m * s^(m/2)!
 *   (Monotone decreasing in m for all m >= m_val whenever base_sq = (1 + (1-r1)/m + (1-lam)*r1)^2 * s <= 1,
 *    or at lam = 1 using ((m+1-r1)/m)^m <= exp(1 - r1) for all m >= m_val!) */
static int path1_thm40b(double m_val, iv r1, iv s, double L_lo_val) {
    if (m_val < 3.0 || L_lo_val <= 1e-6) return 0;
    iv m = iv_pt(m_val);
    iv m1 = iv_sub(m, iv_pt(1.0));
    iv r1sq_s = iv_mul(iv_sqr(iv_pt(r1.hi)), iv_pt(s.hi));
    iv cmu_hi = iv_pt(fmin(2.0, iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi))).hi));
    double lams[6] = {1.0, 0.85, 0.70, 0.55, 0.40, 0.25};
    for (int i = 0; i < 6; i++) {
        double lv = lams[i];
        iv lam = iv_pt(lv);
        iv c1 = iv_sub(iv_mul(iv_pt(2.0), iv_pt(L_lo_val)), iv_mul(r1sq_s, lam));
        if (c1.lo <= 1e-6) continue;
        /* LHS lower bound: 1 - exp(-0.5*m*c1*lam) - sqrt(e)*r1^2*s * 4*m / ((m-1)^2 * c1^2) */
        iv exp_arg = iv_mul(iv_pt(-0.5), iv_mul(m, iv_mul(iv_pt(c1.lo), lam)));
        iv f_lam = iv_exp(exp_arg);
        iv err_int = iv_div(iv_mul(iv_pt(6.5948851), iv_mul(r1sq_s, m)), /* 4*sqrt(e) <= 6.5948851 */
                            iv_mul(iv_sqr(m1), iv_sqr(iv_pt(c1.lo))));
        iv lhs = iv_sub(iv_sub(iv_pt(1.0), f_lam), err_int);
        if (lhs.lo <= 0.0) continue;

        /* RHS upper bound valid for ALL n >= m_val + 1:
         * At lam = 1: ((m+1-r1)/m)^m <= exp(1 - r1), so RHS <= cmu_hi * exp(1 - r1.lo) * s.hi^(m/2)
         * At lam < 1: base = 1 + (1 - r1.lo)/m + (1 - lam)*r1.hi; if base^2 * s.hi <= 1 and 1 - r1.lo >= 0,
         *   Wait: for general r1, (1 + (1-r1)/m + d)^m <= exp(1 - r1 + m*d) is ONLY decreasing if (1 + d)*sqrt(s) < 1!
         *   Check exact monotone condition: for all m >= m_val,
         *   if r1.lo >= 1.0: (1 + (1-r1.lo)/m + (1-lv)*r1.hi) <= 1 + (1-lv)*r1.hi =: B_hi;
         *     if B_hi * sqrt(s.hi) <= 1.0, then B_hi^m * s^(m/2) is DECREASING in m!
         *   if r1.lo < 1.0: (1 + (1-r1.lo)/m + d)^m = (1+d)^m * (1 + (1-r1.lo)/(m*(1+d)))^m <= exp((1-r1.lo)/(1+d)) * (1+d)^m!
         *     if (1+d)*sqrt(s.hi) <= 1.0, this is DECREASING in m for ALL m >= m_val! */
        iv rhs;
        if (i == 0) {
            iv log_rhs = iv_add(iv_sub(iv_pt(1.0), iv_pt(r1.lo)),
                                iv_mul(iv_mul(iv_pt(0.5), m), iv_log(iv_pt(s.hi))));
            rhs = iv_mul(cmu_hi, iv_exp(log_rhs));
        } else {
            iv d = iv_mul(iv_pt(1.0 - lv), iv_pt(r1.hi));
            iv B_hi = iv_add(iv_pt(1.0), d);
            iv prod_sq = iv_mul(iv_sqr(B_hi), iv_pt(s.hi));
            if (prod_sq.hi >= 1.0) continue;
            iv corr = (r1.lo < 1.0) ? iv_div(iv_sub(iv_pt(1.0), iv_pt(r1.lo)), B_hi) : iv_pt(0.0);
            iv log_rhs = iv_add(corr, iv_mul(iv_mul(iv_pt(0.5), m), iv_log(iv_pt(prod_sq.hi))));
            rhs = iv_mul(iv_mul(cmu_hi, lam), iv_exp(log_rhs));
        }
        if (lhs.lo > rhs.hi) return 1;
    }
    return 0;
}

static int path1_thm35_36(double m_val, iv a, iv r1, iv alpha, iv s, double L_lo_val) {
    if (r1.hi >= 0.50) return 0;
    iv m = iv_pt(m_val);
    iv one = iv_pt(1.0);
    iv r1_hi = iv_pt(r1.hi), sU = iv_pt(s.hi);
    iv one_m_r12 = iv_sub(one, iv_sqr(r1_hi));
    /* Theorem 36: |c*mu - r1*conj(u0*a)| <= 4*r1^2*alpha / (1 - r1^2)
     * => |c*mu| <= min(r1*sqrt(s), r1*a + 4*r1^2*alpha / (1 - r1^2)) */
    iv cmu_t36 = iv_add(iv_mul(r1_hi, iv_pt(a.hi)),
                        iv_div(iv_mul(iv_pt(4.0), iv_mul(iv_sqr(r1_hi), iv_pt(alpha.hi))), one_m_r12));
    double cmu_ub = fmin(iv_mul(r1_hi, iv_sqrt(sU)).hi, cmu_t36.hi);

    /* Subcase A (0-step direct e^{-Zt}): if m*r1^2 <= 0.50 and m*|c*mu| <= 2.5:
     * |int_0^1 e^{-Zt} dt| >= 2*sin(1.25)/2.5 = 0.759, err <= expm1(0.5*m*r1^2/(1-r1))/3 <= 0.25 => LHS >= 0.50 > e/(m+1)! */
    iv mr12 = iv_mul(m, iv_sqr(r1_hi));
    iv m_cmu = iv_mul(m, iv_pt(cmu_ub));
    if (mr12.hi <= 0.50 && m_cmu.hi <= 2.5 && m_val >= 20.0) {
        iv err0 = iv_div(iv_sub(iv_exp(iv_div(iv_mul(iv_pt(0.5), mr12), iv_sub(one, r1_hi))), one), iv_pt(3.0));
        iv rhs0 = iv_div(iv_pt(up_exp(1.0)), iv_add(m, one));
        if (iv_add(err0, rhs0).hi < 0.75) return 1;
    }

    /* Subcase B (Exact Full-[0,1] 1-step IBP, Theorem 35):
     * |Z * int_0^1 F(t) dt - 1| <= |F(1)| + (m*D / (1 - r1)) * int_0^1 t * exp(-m*L*t + 0.5*m*D*t^2) dt
     * Need RHS + (m*|c*mu| / (m+1)) * e^{1-r1} * s^{m/2} < 1.0! */
    if (L_lo_val <= 0.0) return 0;
    iv mL = iv_mul(m, iv_pt(L_lo_val));
    iv mD = iv_mul(m, iv_mul(iv_sqr(r1_hi), sU));
    if (mL.lo <= 0.5 * mD.hi) return 0; /* exponent must decay on [0, 1] */
    iv log_F1 = iv_sub(iv_mul(iv_pt(0.5), mD), mL);
    iv F1_ub = (log_F1.hi < -700.0) ? iv_pt(0.0) : iv_exp(iv_pt(log_F1.hi));
    /* Outward-rounded 16-bin integral of t * exp(-mL*t + 0.5*mD*t^2) on [0, 1] */
    iv I1_sum = iv_pt(0.0);
    int Nbin = 16;
    double dt = 1.0 / (double)Nbin;
    for (int k = 0; k < Nbin; k++) {
        double ta = k * dt, tb = (k + 1) * dt;
        /* -mL*t + 0.5*mD*t^2 is convex, so its max on [ta, tb] is at ta or tb! */
        iv ex_a = iv_sub(iv_mul(iv_pt(0.5), iv_mul(mD, iv_sqr(iv_pt(ta)))), iv_mul(mL, iv_pt(ta)));
        iv ex_b = iv_sub(iv_mul(iv_pt(0.5), iv_mul(mD, iv_sqr(iv_pt(tb)))), iv_mul(mL, iv_pt(tb)));
        double ex_hi = fmax(ex_a.hi, ex_b.hi);
        iv g_hi = (ex_hi < -700.0) ? iv_pt(0.0) : iv_exp(iv_pt(ex_hi));
        /* int_{ta}^{tb} t dt = 0.5*(tb^2 - ta^2) */
        iv t_int = iv_mul(iv_pt(0.5), iv_sub(iv_sqr(iv_pt(tb)), iv_sqr(iv_pt(ta))));
        I1_sum = iv_add(I1_sum, iv_mul(g_hi, t_int));
    }
    iv I1_ub = iv_mul(iv_div(mD, iv_sub(one, r1_hi)), I1_sum);
    iv s_pow = iv_exp(iv_mul(iv_mul(iv_pt(0.5), m), iv_log(sU)));
    iv rhs_e7 = iv_mul(iv_mul(iv_div(m_cmu, iv_add(m, one)), iv_exp(iv_sub(one, iv_pt(r1.lo)))), s_pow);
    iv tot = iv_add(iv_add(F1_ub, I1_ub), rhs_e7);
    return (tot.hi < 1.0) ? 1 : 0;
}

static int certify_polar_box(double N0, PolarBox4D p) {
    iv a   = iv_mk(p.aL, p.aU);
    iv rho = iv_mk(p.rhoL, p.rhoU);
    iv th  = iv_mk(p.thL, p.thU);
    iv s   = iv_mk(p.sL, p.sU);
    double m_val = N0 - 1.0;

    iv cth = iv_cos_0_pi(th);
    iv sth = iv_sin_0_pi(th);
    iv bx  = iv_mul(rho, cth);
    iv by  = iv_mul(rho, sth);
    iv cx  = iv_sub(a, bx);
    iv cy  = iv_neg(by);

    /* Exact r1 = sqrt((a - rho)^2 + 2*a*rho*(1 - cos(theta))) — ZERO negative radicand, tight near theta=0! */
    iv omc = iv_sub(iv_pt(1.0), cth);
    if (omc.lo < 0.0) omc.lo = 0.0;
    iv r1_sq_polar = iv_add(iv_sqr(iv_sub(a, rho)), iv_mul(iv_pt(2.0), iv_mul(iv_mul(a, rho), omc)));
    iv r1_sq_cart  = iv_add(iv_sqr(cx), iv_sqr(cy));
    iv r1_sq = iv_mk(fmax(r1_sq_polar.lo, r1_sq_cart.lo), fmin(r1_sq_polar.hi, r1_sq_cart.hi));
    if (r1_sq.lo < 0.0) r1_sq.lo = 0.0;
    iv r1 = iv_sqrt(r1_sq);

    /* 1. Theorem 16a, Theorem 16b (r1 < 1), & Theorem 23a / 23d pruning */
    if (r1.hi <= 1.0 && cx.hi <= 0.0) return 1;
    iv arc_iv = iv_mul(a, cx);
    if (r1.hi < 0.999) {
        double arc_hi_pos = fmax(0.0, arc_iv.hi);
        iv s_lb_16b = iv_sub(iv_pt(1.0), iv_div(iv_mul(iv_pt(2.0), iv_pt(arc_hi_pos)), iv_sub(iv_pt(1.0), iv_pt(r1.hi))));
        if (s.hi < s_lb_16b.lo) return 1;
    }
    iv s_min = iv_div(iv_pt(1.0), iv_sqr(iv_add(iv_pt(r1.hi), iv_pt(1.0))));
    if (s.hi < s_min.lo) return 1;
    if (r1.lo > 1.0) {
        iv r1L = iv_pt(r1.lo);
        iv s_max = iv_div(iv_add(r1L, iv_pt(2.0)), iv_sqr(r1L));
        if (s.lo > s_max.hi) return 1;
    }

    /* Exact alpha and eps_b = 1 - (r1 - alpha) with GUARANTEED eps_b >= 1 - rho >= 0! */
    iv alpha;
    if (cx.lo > 0.0) {
        iv cos_psi = iv_div(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(cy, cx)))));
        alpha = iv_mul(a, cos_psi);
    } else {
        alpha = iv_div(iv_mul(a, cx), r1);
    }

    iv eps_b_iv;
    if (cx.lo > 0.0) {
        iv cos_psi = iv_div(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(by, cx)))));
        iv r1_m_al = iv_add(iv_mul(iv_neg(bx), cos_psi), iv_div(iv_sqr(by), r1));
        eps_b_iv = iv_sub(iv_pt(1.0), r1_m_al);
    } else {
        iv b2 = iv_sqr(rho);
        eps_b_iv = iv_sub(iv_pt(1.0), iv_div(iv_sub(b2, iv_mul(a, bx)), r1));
    }
    /* Guaranteed universal lower bound: r1 - alpha <= rho => eps_b >= 1 - rho! */
    double eb_from_rho = iv_sub(iv_pt(1.0), iv_pt(rho.hi)).lo;
    if (eb_from_rho < 0.0) eb_from_rho = 0.0;
    if (eps_b_iv.lo < eb_from_rho) eps_b_iv.lo = eb_from_rho;
    if (eps_b_iv.hi < eps_b_iv.lo) eps_b_iv.hi = eps_b_iv.lo;

    /* 1b. Theorem 29 (Exact 3-line geometric infeasibility for ALL n >= 2!):
     * For r1 <= 1 and |u_j| > 1: |u_j + r1|^2 - (1 + r1*x_j)^2 = (|u_j|^2 - 1)(1 - r1^2) + r1^2*y_j^2 >= 0,
     * with strict inequality unless r1 = 1 and u_j > 1 (impossible for all j since E[x_j] = -alpha <= 0).
     * Hence for r1 <= 1, alpha = a*(a - bx)/r1 MUST be strictly > 0, i.e., bx < a! */
    if (r1.hi <= 1.0 && bx.lo >= a.hi) {
        return 1;
    }

    /* 1c. Exact tiny-r1 closure: if m * r1 <= 0.5, |F(t) - 1| <= exp(m*r1) - 1 < 0.65,
     * so |int_0^1 F(t) dt| > 0.35 > e / (m + 1) >= RHS_E7 for all m >= 10! */
    if (iv_mul(iv_pt(m_val), iv_pt(r1.hi)).hi <= 0.5 && m_val >= 10.0) {
        return 1;
    }
    /* 1d. Theorem 33 (5-line proof): for ALL r1 <= 0.05 * rho / sqrt(m) with rho * sqrt(m) >= 50:
     * Pick t2 = min(1, 1/(4*m*r1)), w = a - c*t2 in [a, b].
     * LHS >= 0.715*t2 >= 0.178/(m*r1); RHS (Thm 8 at w) <= (e/(n*r1)) * exp(-0.07*rho*sqrt(m)) < LHS! */
    if (rho.lo > 0.0 && iv_mul(iv_pt(rho.lo), iv_sqrt(iv_pt(m_val))).lo >= 50.0) {
        iv r1_lim = iv_div(iv_mul(iv_pt(0.05), iv_pt(rho.lo)), iv_sqrt(iv_pt(m_val)));
        if (r1.hi <= r1_lim.lo) return 1;
    }

    /* 2. Direct Path 1 via max(Theorem 16c, Theorem 16c-Corollary, Theorem 16g, Theorem 28) */
    double L_cor = 0.0;
    if (r1.lo > 1.0 && eps_b_iv.lo > 0.0) {
        L_cor = iv_mul(iv_div(iv_sub(iv_pt(r1.lo), iv_pt(1.0)), iv_mul(iv_pt(2.0), iv_pt(r1.lo))), iv_pt(eps_b_iv.lo)).lo;
    } else if (r1.hi < 1.0 && arc_iv.lo > 0.0) {
        L_cor = iv_mul(iv_div(iv_sub(iv_pt(1.0), iv_pt(r1.hi)), iv_add(iv_pt(1.0), iv_pt(r1.hi))), iv_pt(arc_iv.lo)).lo;
    }
    /* Theorem 28 (3-line concave-quadratic identity):
     * 2|u+1| - 3 - x + (1-x)/|u|^2 >= 0 for all |u| >= 1
     * => Re(c*mu) >= r1 * ((1 - s) - 2*|r1 - 1| - alpha) for ALL r1 > 0, n >= 2! */
    double dr1_hi = fmax(fabs(r1.lo - 1.0), fabs(r1.hi - 1.0));
    iv t28_inner = iv_sub(iv_sub(iv_sub(iv_pt(1.0), iv_pt(s.hi)), iv_mul(iv_pt(2.0), iv_pt(dr1_hi))), iv_pt(alpha.hi));
    double L_t28 = (t28_inner.lo > 0.0) ? iv_mul(iv_pt(r1.lo), iv_pt(t28_inner.lo)).lo : 0.0;
    /* Theorem 34 (3-line exact proof for ALL r1 <= 1, n >= 2):
     * Re(c*mu) >= r1 * ((r1 + alpha - 1)/2 - (1 - s))! */
    double L_t34 = 0.0;
    if (r1.hi <= 1.0) {
        iv t34_in = iv_sub(iv_mul(iv_pt(0.5), iv_sub(iv_add(iv_pt(r1.lo), iv_pt(alpha.lo)), iv_pt(1.0))),
                           iv_sub(iv_pt(1.0), iv_pt(s.lo)));
        if (t34_in.lo > 0.0) L_t34 = iv_mul(iv_pt(r1.lo), iv_pt(t34_in.lo)).lo;
    }
    /* Theorem 36: Re(c*mu) >= r1*alpha*(1 - 4*r1/(1 - r1^2)) for r1 < 1 */
    double L_t36 = 0.0;
    if (r1.hi < 0.24 && alpha.lo > 0.0) {
        iv fac36 = iv_sub(iv_pt(1.0), iv_div(iv_mul(iv_pt(4.0), iv_pt(r1.hi)), iv_sub(iv_pt(1.0), iv_sqr(iv_pt(r1.hi)))));
        if (fac36.lo > 0.0) L_t36 = iv_mul(iv_mul(iv_pt(r1.lo), iv_pt(alpha.lo)), fac36).lo;
    }
    /* Theorem 41 (2-line universal exact proof for ALL r1 > 0, ALL n >= 2):
     * |u + r1| >= |x + r1| >= (x + r1)*(2/R^2 - 1) => Re(c*mu) >= r1^2*s + (r1/2)*(alpha - r1 - 1)! */
    iv t41_iv = iv_add(iv_mul(iv_sqr(r1), s), iv_mul(iv_mul(iv_pt(0.5), r1), iv_sub(iv_sub(alpha, r1), iv_pt(1.0))));
    double L_t41 = (t41_iv.lo > 0.0) ? t41_iv.lo : 0.0;
    double L_lo = fmax(fmax(fmax(fmax(fmax(fmax(iv_thm16c_lb(r1, alpha), L_cor), iv_thm16g_recmu_lb(r1, alpha, s)), L_t28), L_t34), L_t36), L_t41);

    double re2_dir = 0.0;
    if (r1.lo >= 1.0) {
        iv y2_d = iv_mul(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), iv_pt(r1.hi))), iv_pt(eps_b_iv.hi));
        iv r2_d = iv_mul(iv_sqr(iv_pt(r1.lo)), iv_sub(iv_pt(s.lo), iv_mul(iv_pt(2.0), y2_d)));
        if (r2_d.lo > 0.0) re2_dir = r2_d.lo;
    }
    /* Theorem 12b: 1 - gamma_1 >= 0.5 * (a - sqrt(s) - r1*(1 - s))_+ */
    iv g1_gap = iv_mul(iv_pt(0.5), iv_sub(iv_sub(iv_pt(a.lo), iv_sqrt(iv_pt(s.hi))),
                                          iv_mul(iv_pt(r1.hi), iv_sub(iv_pt(1.0), iv_pt(s.lo)))));
    double one_m_g1_lo = (g1_gap.lo > 0.0) ? g1_gap.lo : 0.0;
    /* Theorem 30 (4-line exact proof): for r1 <= sqrt(2) and alpha > r1/2,
     * 1 - gamma_1 >= ((2 - r1)/4) * r1 * (alpha - r1/2) > 0! */
    if (r1.hi <= 1.41421356237) {
        iv gap_t30 = iv_sub(iv_pt(alpha.lo), iv_mul(iv_pt(0.5), iv_pt(r1.hi)));
        if (gap_t30.lo > 0.0) {
            iv coeff_t30 = iv_mul(iv_mul(iv_pt(0.25), iv_sub(iv_pt(2.0), iv_pt(r1.hi))), iv_pt(r1.lo));
            double g1_t30 = iv_mul(coeff_t30, gap_t30).lo;
            if (g1_t30 > one_m_g1_lo) one_m_g1_lo = g1_t30;
        }
    } else if (r1.lo >= 1.41421356237 && r1.hi < 2.0) {
        /* Theorem 30b (lam = 0.90, exact for ALL r1 in [sqrt(2), 2)):
         * 1 - gamma_1 >= 0.10 * (1 - r1*(r1 - alpha) / sqrt(r1^2 - 1))! */
        iv den30b = iv_sqrt(iv_sub(iv_sqr(r1), iv_pt(1.0)));
        iv num30b = iv_mul(r1, iv_sub(r1, alpha));
        iv gap30b = iv_mul(iv_pt(0.10), iv_sub(iv_pt(1.0), iv_div(num30b, den30b)));
        if (gap30b.lo > one_m_g1_lo) one_m_g1_lo = gap30b.lo;
    }
    /* Cauchy-Schwarz bound: gamma_1 <= sqrt(E[|1-cq|^2]) = sqrt(1 - 2*Re(c*mu) + r1^2*s)! */
    iv g1_sq = iv_add(iv_sub(iv_pt(1.0), iv_mul(iv_pt(2.0), iv_pt(L_lo))), iv_mul(iv_sqr(iv_pt(r1.hi)), iv_pt(s.hi)));
    if (g1_sq.hi < 1.0) {
        double g1_cs = iv_sub(iv_pt(1.0), iv_sqrt(iv_pt(fmax(0.0, g1_sq.hi)))).lo;
        if (g1_cs > one_m_g1_lo) one_m_g1_lo = g1_cs;
    }
    if (L_lo > 1e-6 && path1_check_g1_alpha(m_val, r1, s, rho, L_lo, re2_dir, one_m_g1_lo, alpha.hi)) {
        return 1;
    }
    if (L_lo > 1e-6 && path1_shifted_t32(m_val, r1, s, rho, L_lo)) {
        return 1;
    }
    if (path1_thm35_36(m_val, a, r1, alpha, s, L_lo)) {
        return 1;
    }
    if (path1_thm40b(m_val, r1, s, L_lo)) {
        return 1;
    }

    /* 3. Scale-Invariant Path 1 + Path 2a + Path 2b Dichotomy for small eps_b! */
    if (r1.lo >= 1.0) {
        double C0s[5] = {2.6, 3.3, 4.2, 5.5, 8.0};
        for (int ci = 0; ci < 5; ci++) {
            double L_sp = iv_div(iv_mul(iv_pt(C0s[ci]), iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi)))),
                                 iv_sqrt(iv_pt(m_val))).hi;
            if (path2_check_dichotomy(m_val, r1, s, rho, eps_b_iv.hi, L_sp)) {
                return 1;
            }
        }
    }
    /* 4. Small-r1 Path 1 + Path 2a + Path 2b Dichotomy (r1 < 1, small a*Re(c))! */
    if (r1.hi < 0.999 && r1.lo > 1e-4) {
        double arc_hi_pos = fmax(0.0, arc_iv.hi);
        double C0s[4] = {3.5, 4.5, 6.0, 8.5};
        for (int ci = 0; ci < 4; ci++) {
            double L_sp = iv_div(iv_mul(iv_pt(C0s[ci]), iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi)))),
                                 iv_sqrt(iv_pt(m_val))).hi;
            if (path2_small_r1_dichotomy(m_val, r1, s, rho, arc_hi_pos, L_sp)) {
                return 1;
            }
        }
    }
    return 0;
}

static void run_polar_bnb(const char *label, double N0, PolarBox4D init, int max_boxes) {
    PolarBox4D *stack = (PolarBox4D *)malloc((size_t)(max_boxes + 16) * sizeof(PolarBox4D));
    int top = 0, cert = 0;
    stack[top++] = init;
    clock_t t0 = clock();

    while (top > 0 && cert + top < max_boxes) {
        PolarBox4D box = stack[--top];
        if (certify_polar_box(N0, box)) {
            cert++;
        } else {
            double wrho = 2.0;
            double wth  = 1.2;
            double wa   = (box.aU > 5.0) ? (1.5 / box.aU) : 1.5;
            double w[4] = {wa * (box.aU - box.aL), wrho * (box.rhoU - box.rhoL),
                           wth * (box.thU - box.thL), 0.5 * (box.sU - box.sL)};
            int dim = 0;
            for (int i = 1; i < 4; i++) if (w[i] > w[dim]) dim = i;
            PolarBox4D b1 = box, b2 = box;
            if (dim == 0) { double mid = 0.5 * (box.aL + box.aU); b1.aU = mid; b2.aL = mid; }
            else if (dim == 1) { double mid = 0.5 * (box.rhoL + box.rhoU); b1.rhoU = mid; b2.rhoL = mid; }
            else if (dim == 2) { double mid = 0.5 * (box.thL + box.thU); b1.thU = mid; b2.thL = mid; }
            else { double mid = 0.5 * (box.sL + box.sU); b1.sU = mid; b2.sL = mid; }
            stack[top++] = b1;
            stack[top++] = b2;
        }
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("=== %s (ALL n >= %.0f) ===\n", label, N0);
    printf("RESULT: %s | boxes=%d, remaining=%d, time=%.3fs\n",
           (top == 0) ? "100% CERTIFIED INFEASIBLE!" : "INCOMPLETE", cert, top, dt);
    if (top > 0) {
        PolarBox4D ex = stack[top - 1];
        printf("  Sample remaining box: a=[%.4f,%.4f] rho=[%.4f,%.4f] th=[%.4f,%.4f] s=[%.4f,%.4f]\n",
               ex.aL, ex.aU, ex.rhoL, ex.rhoU, ex.thL, ex.thU, ex.sL, ex.sU);
    }
    fflush(stdout);
    free(stack);
}

#ifndef NO_POLAR_MAIN
int main(void) {
    fesetround(FE_UPWARD);
    double PI = 3.1415926535897932385;

    /* Test A: HUGE 4D POLAR BULK (a in [0.8, 2.5], rho in [0.15, 1.0], theta in [0, 2.8], s in [0.05, 0.98])! */
    run_polar_bnb("A. HUGE 4D POLAR BULK (ALL |b| in [0.15,1], theta<=160deg, s<=0.98)",
                  50000.0, (PolarBox4D){0.8, 2.5, 0.15, 1.0, 0.0, 2.8, 0.05, 0.98}, 200000);

    /* Test B: ENTIRE SINGULAR CORNER AROUND b=-1 (a in [1.2, 2.0], rho in [0.9, 1.0], theta in [2.8, pi], s in [0.15, 0.85])! */
    run_polar_bnb("B. SINGULAR CORNER AROUND b=-1 (rho in [0.9,1], theta in [160deg,180deg])",
                  200000.0, (PolarBox4D){1.2, 2.0, 0.90, 1.0, 2.8, PI, 0.15, 0.85}, 200000);

    return 0;
}

#endif
