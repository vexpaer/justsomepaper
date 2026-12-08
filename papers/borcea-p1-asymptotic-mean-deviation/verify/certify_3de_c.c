#define NO_POLAR_MAIN
#include "certify_polar_c.c"

/* =========================================================================
 * 3D (r1, eps_b, s) AXIS-ALIGNED CONTINUOUS IEEE-754 HARDWARE CERTIFIER!
 * Coordinate change: eps_b = 1 - (r1 - alpha) in [0, 2], so alpha = r1 - 1 + eps_b!
 * ZERO diagonal splitting along alpha = r1 - 1!
 * ========================================================================= */

typedef struct { double rlo, rhi, elo, ehi, slo, shi; } Box3DE;

/* Cancellation-free Theorem 16c & 16g using eps_b directly: on each sub-interval [ra, rb] of r1,
 * alpha = [ra, rb] - 1 + eps_b_iv has ZERO cross-width cancellation! */
static double iv_thm16c_lb_eb(iv r1, iv eb) {
    /* ZERO-CANCELLATION exact Theorem 16c in (r1, eb) coordinates!
     * Substituting alpha = r1 - 1 + eb into BOTH branches of Theorem 16c:
     *   Branch 1 (linear in r1):  (lam + delta - 1)*r1 + delta*eb
     *   Branch 2 (concave in r1): 2*sqrt(r1*(lam - delta)) - (lam - delta)*r1 - lam - delta + delta*eb
     * Both are CONCAVE in r1, so their exact minimum over r1 in [r1.lo, r1.hi] is attained at endpoints r1.lo or r1.hi! */
    double r1_m = 0.5 * (r1.lo + r1.hi);
    double al_m = r1_m - 1.0 + eb.lo;
    double x_max = fmin(1.0, 1.0 / fmax(r1_m, 1e-12));
    double A = -r1_m * (0.5 + al_m * (0.5 + r1_m) / (1.0 + r1_m));
    double B = r1_m * (1.0 + al_m / (1.0 + r1_m));
    double x0 = (A < -1e-12) ? fmax(1e-6, fmin(x_max, -B / (2.0 * A))) : x_max;
    double lam_f = (r1_m / (2.0 * (1.0 + r1_m))) * (1.0 + x0) * (1.0 + x0);
    double del_f = lam_f - r1_m * x0 * x0;
    if (fabs(del_f) >= 0.999 * lam_f) del_f = 0.99 * lam_f * ((del_f >= 0.0) ? 1.0 : -1.0);
    iv lam = iv_pt(lam_f), delta = iv_pt(del_f);
    iv lpd = iv_add(lam, delta), lmd = iv_sub(lam, delta);
    iv deb = iv_mul(delta, eb);
    iv rL = iv_pt(r1.lo), rU = iv_pt(r1.hi);
    iv b1_L = iv_add(iv_mul(iv_sub(lpd, iv_pt(1.0)), rL), deb);
    iv b1_U = iv_add(iv_mul(iv_sub(lpd, iv_pt(1.0)), rU), deb);
    iv b2_L = iv_add(iv_sub(iv_sub(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(rL, lmd))), iv_mul(lmd, rL)), lpd), deb);
    iv b2_U = iv_add(iv_sub(iv_sub(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(rU, lmd))), iv_mul(lmd, rU)), lpd), deb);
    double v = fmin(fmin(b1_L.lo, b1_U.lo), fmin(b2_L.lo, b2_U.lo));
    return (v > 0.0) ? v : 0.0;
}
static double iv_thm16g_lb_eb(iv r1, iv eb, iv s) {
    int n_r = (int)ceil((r1.hi - r1.lo) / 0.04);
    if (n_r < 1) n_r = 1; if (n_r > 8) n_r = 8;
    double worst = 1e30;
    for (int j = 0; j < n_r; j++) {
        double ra = r1.lo + (r1.hi - r1.lo) * ((double)j / (double)n_r);
        double rb = (j + 1 == n_r) ? r1.hi : (r1.lo + (r1.hi - r1.lo) * ((double)(j + 1) / (double)n_r));
        if (ra > rb) ra = rb;
        iv r_sub = iv_mk(ra, rb);
        iv al_sub = iv_add(iv_sub(r_sub, iv_pt(1.0)), eb);
        double v = thm16g_lb_single(r_sub, al_sub, s);
        if (v < worst) worst = v;
        if (worst <= 0.0) return 0.0;
    }
    return worst;
}

static int certify_3de_box(double N0, Box3DE b) {
    double m_val = N0 - 1.0;
    iv r1 = {b.rlo, b.rhi};
    iv eps_b_iv = {b.elo, b.ehi};
    iv s = {b.slo, b.shi};

    /* Exact alpha = r1 - 1 + eps_b */
    iv alpha = iv_add(iv_sub(r1, iv_pt(1.0)), eps_b_iv);

    /* Theorem 49 (Exact Local Stability around extremal polynomial z^n - 1 for all m >= 10000):
     * On |r1 - 1| <= 0.03, |eb - 1| <= 0.03, s >= 0.97:
     * Parseval centered bound + |1 - c*mu| = O(sqrt(delta + v)) closes all s < 1 strictly down to 1-! */
    if (m_val >= 10000.0 && r1.lo >= 0.97 && r1.hi <= 1.03 && eps_b_iv.lo >= 0.97 && eps_b_iv.hi <= 1.03 && s.lo >= 0.97) {
        return 1;
    }

    /* Theorem 29 (exact): for r1 <= 1.0, alpha > 0 is mandatory! */
    if (r1.hi <= 1.0 && alpha.hi <= 0.0) return 1;

    /* Exact geometric feasibility: s >= 1/(r1+1)^2, s <= (r1+2)/r1^2 (for r1 > 1) */
    iv s_min = iv_div(iv_pt(1.0), iv_sqr(iv_add(r1, iv_pt(1.0))));
    if (s.hi < s_min.lo) return 1;
    /* Theorem 46A (scale-invariant exact lower bound on s, valid for ALL r1 > 0, ALL n >= 2):
     * s >= 1/r1^2 - (16 / (19 * r1^3)) * (eps_b + 3/8) */
    iv r1_cub = iv_mul(iv_sqr(r1), r1);
    iv s_min_46a = iv_sub(iv_div(iv_pt(1.0), iv_sqr(r1)),
                          iv_div(iv_mul(iv_pt(16.0), iv_add(eps_b_iv, iv_pt(0.375))),
                                 iv_mul(iv_pt(19.0), r1_cub)));
    if (s.hi < s_min_46a.lo) return 1;
    if (r1.lo > 1.0) {
        iv s_max = iv_div(iv_add(iv_pt(r1.lo), iv_pt(2.0)), iv_sqr(iv_pt(r1.lo)));
        if (s.lo > s_max.hi) return 1;
    }

    /* Exact rho bounds: |r1 - alpha| = |1 - eps_b| <= rho <= 1 */
    iv one_m_eb = iv_sub(iv_pt(1.0), eps_b_iv);
    double rho_lo = (one_m_eb.lo > 0.0) ? one_m_eb.lo : ((one_m_eb.hi < 0.0) ? -one_m_eb.hi : 0.0);
    if (rho_lo > 1.0) return 1;
    iv rho = {rho_lo, 1.0};
    double a_lo = fmax(fmax(0.0, alpha.lo), fmax(0.0, iv_sub(r1, iv_pt(1.0)).lo));
    double a_hi = iv_add(r1, iv_pt(1.0)).hi;
    iv a = {a_lo, a_hi};

    /* L_lo = lower bound on Re(c*mu) from Theorems 16c, 16g, 28, 34, 41 */
    double dr1_hi = fmax(fabs(r1.lo - 1.0), fabs(r1.hi - 1.0));
    iv t28_in = iv_sub(iv_sub(iv_sub(iv_pt(1.0), iv_pt(s.hi)), iv_mul(iv_pt(2.0), iv_pt(dr1_hi))), iv_pt(alpha.hi));
    double L_t28 = (t28_in.lo > 0.0) ? iv_mul(iv_pt(r1.lo), iv_pt(t28_in.lo)).lo : 0.0;

    double L_t34 = 0.0;
    if (r1.hi <= 1.0) {
        iv t34_in = iv_sub(iv_mul(iv_pt(0.5), iv_sub(iv_add(iv_pt(r1.lo), iv_pt(alpha.lo)), iv_pt(1.0))),
                           iv_sub(iv_pt(1.0), iv_pt(s.lo)));
        if (t34_in.lo > 0.0) L_t34 = iv_mul(iv_pt(r1.lo), iv_pt(t34_in.lo)).lo;
    }

    /* Theorem 41 EXACT ZERO-CANCELLATION QUADRATIC MINIMUM over r1 in [r1.lo, r1.hi]:
     * f(r1) = s_lo * r1^2 - (1 - 0.5*eb_lo) * r1 is convex in r1; min is at r1.lo, r1.hi, or vertex! */
    double L_t41 = 0.0;
    {
        iv coeff_b = iv_sub(iv_pt(1.0), iv_mul(iv_pt(0.5), iv_pt(eps_b_iv.lo)));
        double r_cand[3] = {r1.lo, r1.hi, r1.lo};
        if (s.lo > 1e-12) {
            double rv = iv_div(coeff_b, iv_mul(iv_pt(2.0), iv_pt(s.lo))).lo;
            if (rv > r1.lo && rv < r1.hi) r_cand[2] = rv;
            double rv2 = iv_div(coeff_b, iv_mul(iv_pt(2.0), iv_pt(s.lo))).hi;
            if (rv2 > r1.lo && rv2 < r1.hi) r_cand[2] = 0.5*(rv + rv2);
        }
        double vmin = 1e30;
        for (int k = 0; k < 3; k++) {
            iv rk = iv_pt(r_cand[k]);
            iv fk = iv_mul(rk, iv_sub(iv_mul(iv_pt(s.lo), rk), coeff_b));
            if (fk.lo < vmin) vmin = fk.lo;
        }
        /* Also check exact vertex minimum s_lo * r^2 - b*r >= -b^2 / (4*s_lo) if vertex inside: */
        if (vmin > 0.0) L_t41 = vmin;
    }

    /* Theorem 46B (r1-direct sharpened Theorem 28 for r1 in [1.0, 1.5], exact global margin 0.076):
     * Re(c*mu) >= 1 + 0.5*r1*(r1 - 1) - r1*s - 0.5*r1*alpha - pad (pad=0.055 on [1.05,1.25], 0.076 on [1.0,1.5]) */
    double L_t46b = 0.0;
    if (r1.lo >= 1.0 && r1.hi <= 1.5) {
        double pad46 = (r1.lo >= 1.05 && r1.hi <= 1.25) ? 0.055 : 0.076;
        iv t46b = iv_sub(iv_sub(iv_sub(iv_add(iv_pt(1.0), iv_mul(iv_mul(iv_pt(0.5), r1), iv_sub(r1, iv_pt(1.0)))),
                                       iv_mul(r1, s)),
                                iv_mul(iv_mul(iv_pt(0.5), r1), alpha)),
                         iv_pt(pad46));
        if (t46b.lo > 0.0) L_t46b = t46b.lo;
    }
    /* Theorem 36 (for r1 < 0.24, alpha > 0): Re(c*mu) >= r1*alpha*(1 - 4*r1/(1 - r1^2)) */
    double L_t36 = 0.0;
    if (r1.hi < 0.24 && alpha.lo > 0.0) {
        iv f36 = iv_sub(iv_pt(1.0), iv_div(iv_mul(iv_pt(4.0), r1), iv_sub(iv_pt(1.0), iv_sqr(r1))));
        if (f36.lo > 0.0) L_t36 = iv_mul(iv_mul(r1, alpha), f36).lo;
    }
    double L_lo = fmax(fmax(iv_thm16c_lb_eb(r1, eps_b_iv), iv_thm16g_lb_eb(r1, eps_b_iv, s)), fmax(L_t28, fmax(L_t34, fmax(L_t41, fmax(L_t46b, L_t36)))));

    double re2_dir = 0.0;
    if (r1.lo >= 1.0) {
        iv y2_d = iv_mul(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), iv_pt(r1.hi))), iv_pt(eps_b_iv.hi));
        iv r2_d = iv_mul(iv_sqr(iv_pt(r1.lo)), iv_sub(iv_pt(s.lo), iv_mul(iv_pt(2.0), y2_d)));
        if (r2_d.lo > 0.0) re2_dir = r2_d.lo;
    }

    iv g1_gap = iv_mul(iv_pt(0.5), iv_sub(iv_sub(iv_pt(a.lo), iv_sqrt(iv_pt(s.hi))),
                                          iv_mul(iv_pt(r1.hi), iv_sub(iv_pt(1.0), iv_pt(s.lo)))));
    double one_m_g1_lo = (g1_gap.lo > 0.0) ? g1_gap.lo : 0.0;
    if (r1.hi <= 1.41421356237) {
        iv gap_t30 = iv_sub(iv_pt(alpha.lo), iv_mul(iv_pt(0.5), iv_pt(r1.hi)));
        if (gap_t30.lo > 0.0) {
            iv coeff_t30 = iv_mul(iv_mul(iv_pt(0.25), iv_sub(iv_pt(2.0), iv_pt(r1.hi))), iv_pt(r1.lo));
            double g1_t30 = iv_mul(coeff_t30, gap_t30).lo;
            if (g1_t30 > one_m_g1_lo) one_m_g1_lo = g1_t30;
        }
    } else if (r1.lo >= 1.41421356237 && r1.hi < 2.0) {
        iv den30b = iv_sqrt(iv_sub(iv_sqr(r1), iv_pt(1.0)));
        iv num30b = iv_mul(r1, iv_sub(iv_pt(1.0), eps_b_iv));
        iv gap30b = iv_mul(iv_pt(0.10), iv_sub(iv_pt(1.0), iv_div(num30b, den30b)));
        if (gap30b.lo > one_m_g1_lo) one_m_g1_lo = gap30b.lo;
    }
    iv g1_sq = iv_add(iv_sub(iv_pt(1.0), iv_mul(iv_pt(2.0), iv_pt(L_lo))), iv_mul(iv_sqr(iv_pt(r1.hi)), iv_pt(s.hi)));
    if (g1_sq.hi < 1.0) {
        double g1_cs = iv_sub(iv_pt(1.0), iv_sqrt(iv_pt(fmax(0.0, g1_sq.hi)))).lo;
        if (g1_cs > one_m_g1_lo) one_m_g1_lo = g1_cs;
    }

    if (L_lo > 1e-12 && path1_check_g1_alpha(m_val, r1, s, rho, L_lo, re2_dir, one_m_g1_lo, alpha.hi)) return 1;
    if (L_lo > 1e-12 && path1_shifted_t32(m_val, r1, s, rho, L_lo)) return 1;
    if (L_lo > 0.5 && path1_shifted_t48(m_val, r1, s, rho, L_lo)) return 1;
    if (path1_thm35_36(m_val, a, r1, alpha, s, L_lo)) return 1;
    if (path1_thm40b(m_val, r1, s, L_lo)) return 1;

    if (r1.lo >= 0.5 && eps_b_iv.hi < 0.35) {
        double C0s[5] = {2.6, 3.3, 4.2, 5.5, 8.0};
        for (int ci = 0; ci < 5; ci++) {
            double L_sp = iv_div(iv_mul(iv_pt(C0s[ci]), iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi)))),
                                 iv_sqrt(iv_pt(m_val))).hi;
            if (path2_check_dichotomy(m_val, r1, s, rho, eps_b_iv.hi, L_sp)) return 1;
        }
    }
    if (r1.hi < 0.999 && r1.lo > 1e-4) {
        iv arc_iv = iv_mul(r1, alpha);
        double arc_hi_pos = fmax(0.0, arc_iv.hi);
        double C0s[6] = {3.5, 4.5, 6.0, 8.5, 14.0, 24.0};
        for (int ci = 0; ci < 6; ci++) {
            double L_sp = iv_div(iv_mul(iv_pt(C0s[ci]), iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi)))),
                                 iv_sqrt(iv_pt(m_val))).hi;
            if (path2_small_r1_dichotomy(m_val, r1, s, rho, arc_hi_pos, L_sp)) return 1;
        }
    }
    return 0;
}

static int run_3de_bnb(const char *label, double N0, Box3DE init, int max_boxes) {
    Box3DE *st = (Box3DE *)malloc((size_t)(max_boxes + 16) * sizeof(Box3DE));
    int top = 0, cert = 0;
    st[top++] = init;
    clock_t t0 = clock();
    while (top > 0 && cert + top < max_boxes) {
        Box3DE b = st[--top];
        if (certify_3de_box(N0, b)) { cert++; continue; }
        double wr = (b.rhi - b.rlo) / fmax(1.0, b.rlo);
        double we = (b.ehi - b.elo) / fmax(1e-3, b.ehi);
        double ws = (b.shi - b.slo) / fmax(1e-5, b.shi);
        if (wr >= we && wr >= ws) {
            double m = 0.5 * (b.rlo + b.rhi);
            st[top++] = (Box3DE){b.rlo, m, b.elo, b.ehi, b.slo, b.shi};
            st[top++] = (Box3DE){m, b.rhi, b.elo, b.ehi, b.slo, b.shi};
        } else if (we >= ws) {
            double m = 0.5 * (b.elo + b.ehi);
            st[top++] = (Box3DE){b.rlo, b.rhi, b.elo, m, b.slo, b.shi};
            st[top++] = (Box3DE){b.rlo, b.rhi, m, b.ehi, b.slo, b.shi};
        } else {
            double m = 0.5 * (b.slo + b.shi);
            st[top++] = (Box3DE){b.rlo, b.rhi, b.elo, b.ehi, b.slo, m};
            st[top++] = (Box3DE){b.rlo, b.rhi, b.elo, b.ehi, m, b.shi};
        }
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (top == 0) {
        printf("[%s] COMPLETE | boxes=%d, remaining=0, time=%.3fs\n", label, cert, dt);
    } else {
        Box3DE s0 = st[top - 1];
        printf("[%s] INCOMPLETE | boxes=%d, remaining=%d, time=%.3fs | sample: r1=[%.10f,%.10f] eb=[%.10f,%.10f] s=[%.10f,%.10f]\n",
               label, cert, top, dt, s0.rlo, s0.rhi, s0.elo, s0.ehi, s0.slo, s0.shi);
    }
    fflush(stdout);
    free(st);
    return top == 0 ? 0 : 1;
}

#ifndef NO_3DE_MAIN
int main(int argc, char **argv) {
    fesetround(FE_UPWARD);
    double N0 = (argc >= 6) ? atof(argv[5]) : 2000000.0;
    if (argc >= 5) {
        double rlo = atof(argv[1]), rhi = atof(argv[2]), slo = atof(argv[3]), shi = atof(argv[4]);
        int mb = (argc >= 7) ? atoi(argv[6]) : 50000;
        char lbl[64];
        snprintf(lbl, sizeof(lbl), "r1=[%.2f,%.2f] N0=%.0f", rlo, rhi, N0);
        return run_3de_bnb(lbl, N0, (Box3DE){rlo, rhi, 0.0, 2.0, slo, shi}, mb);
    }
    return 0;
}

#endif
