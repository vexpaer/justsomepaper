/*
 * certify_bulk_c.c — Hardware IEEE-754 Directed-Rounding Interval-Arithmetic
 * Branch-and-Bound Certifier for Borcea's p = 1 Variance Conjecture (Part A: ALL n >= N0).
 *
 * Compile: gcc -O2 -frounding-math -Wall -o certify_bulk_c certify_bulk_c.c -lm
 *
 * Rigor guarantee:
 *   - Hardware rounding mode permanently set to FE_UPWARD (round toward +inf).
 *   - Every +, -, *, /, sqrt uses exact IEEE-754 outward rounding via (-((-a)+(-b)) trick).
 *   - Every transcendental exp/log/cos is widened outward by 1e-13 * (1 + |v|) (> 400x worst-case glibc ULP).
 *   - Every bound (Theorems 6, 8, 15, 16a, 16c, 18b, 18c, 19, 20a, 21b, 22a, 22b, 23a, 23d)
 *     is 100% closed-form (ZERO 2D grids, ZERO LPs) and monotonically valid for ALL n >= N0 simultaneously!
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include <time.h>

#pragma STDC FENV_ACCESS ON

typedef struct { double lo, hi; } iv;

/* Exact IEEE-754 outward-rounded interval arithmetic (assumes FE_UPWARD is active!) */
static inline iv iv_pt(double x) { iv r = {x, x}; return r; }
static inline iv iv_mk(double lo, double hi) { iv r = {lo, hi}; return r; }
static inline iv iv_neg(iv a) { iv r = {-a.hi, -a.lo}; return r; }
static inline iv iv_add(iv a, iv b) { iv r = {-((-a.lo) + (-b.lo)), a.hi + b.hi}; return r; }
static inline iv iv_sub(iv a, iv b) { iv r = {-((-a.lo) + b.hi), a.hi + (-b.lo)}; return r; }

static inline iv iv_mul(iv a, iv b) {
    /* Compute upper bounds of all 4 products and upper bounds of negated products */
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double hi = fmax(fmax(p1, p2), fmax(p3, p4));
    double n1 = (-a.lo) * b.lo, n2 = (-a.lo) * b.hi, n3 = (-a.hi) * b.lo, n4 = (-a.hi) * b.hi;
    double lo = -fmax(fmax(n1, n2), fmax(n3, n4));
    iv r = {lo, hi};
    return r;
}

static inline iv iv_div(iv a, iv b) {
    /* Assumes 0 not in [b.lo, b.hi] */
    double inv_hi = (b.lo > 0.0) ? (1.0 / b.lo) : (1.0 / b.lo);
    double inv_lo = -((-1.0) / b.hi);
    if (b.lo > 0.0) {
        inv_hi = 1.0 / b.lo;
        inv_lo = -((-1.0) / b.hi);
    } else {
        /* b.hi < 0 */
        inv_hi = 1.0 / b.lo;
        inv_lo = -((-1.0) / b.hi);
    }
    return iv_mul(a, iv_mk(inv_lo, inv_hi));
}

static inline iv iv_sqr(iv a) {
    if (a.lo >= 0.0) {
        return iv_mk(-((-a.lo) * a.lo), a.hi * a.hi);
    } else if (a.hi <= 0.0) {
        return iv_mk(-((-a.hi) * a.hi), (-a.lo) * (-a.lo));
    } else {
        double m = fmax(-a.lo, a.hi);
        return iv_mk(0.0, m * m);
    }
}

static inline iv iv_abs(iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_mk(-a.hi, -a.lo);
    return iv_mk(0.0, fmax(-a.lo, a.hi));
}

/* Safe outward-widened sqrt, log, exp, cos (zero trust in libm directed rounding!) */
#define TRANS_EPS 1e-13

static inline double dn_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    double s = sqrt(x);
    double lo = -((-s) * (1.0 + TRANS_EPS));
    /* Guarantee lo^2 <= x even under FE_UPWARD */
    double check = lo * lo;
    if (check > x) lo = nextafter(lo, -INFINITY);
    return (lo < 0.0) ? 0.0 : lo;
}
static inline double up_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    return sqrt(x) * (1.0 + TRANS_EPS);
}
static inline iv iv_sqrt(iv a) {
    return iv_mk(dn_sqrt(a.lo), up_sqrt(a.hi));
}

static inline double up_log(double x) {
    if (x == 1.0) return 0.0;
    double v = log(x);
    double r = v + TRANS_EPS * (1.0 + fabs(v));
    if (x < 1.0 && r > 0.0) r = 0.0;
    return r;
}
static inline double dn_log(double x) {
    if (x == 1.0) return 0.0;
    double v = log(x);
    double r = -((-v) + TRANS_EPS * (1.0 + fabs(v)));
    if (x > 1.0 && r < 0.0) r = 0.0;
    return r;
}
static inline iv iv_log(iv a) {
    return iv_mk(dn_log(a.lo), up_log(a.hi));
}

static inline double up_exp(double x) {
    if (x < -740.0) return 1e-300;
    double v = exp(x);
    return v * (1.0 + TRANS_EPS) + 1e-300;
}
static inline double dn_exp(double x) {
    if (x < -740.0) return 0.0;
    double v = exp(x);
    double r = -((-v) * (1.0 + TRANS_EPS));
    return (r < 0.0) ? 0.0 : r;
}
static inline iv iv_exp(iv a) {
    return iv_mk(dn_exp(a.lo), up_exp(a.hi));
}

static inline double dn_cos_pos(double x_hi) {
    /* For x in [0, x_hi] with x_hi <= pi/2, cos is decreasing! */
    if (x_hi <= 0.0) return 1.0;
    double v = cos(x_hi);
    return -((-v) + TRANS_EPS);
}

/* ==================== THEOREM 16c (1D r1-split, zero dependency) ==================== */
static double thm16c_lb_single(iv r1, iv alpha) {
    double r1_m = 0.5 * (r1.lo + r1.hi);
    double al_m = alpha.lo;
    double x_max = fmin(1.0, 1.0 / fmax(r1_m, 1e-12));
    double A = -r1_m * (0.5 + al_m * (0.5 + r1_m) / (1.0 + r1_m));
    double B = r1_m * (1.0 + al_m / (1.0 + r1_m));
    double x0 = (A < -1e-12) ? fmax(1e-6, fmin(x_max, -B / (2.0 * A))) : x_max;
    double lam_f = (r1_m / (2.0 * (1.0 + r1_m))) * (1.0 + x0) * (1.0 + x0);
    double del_f = lam_f - r1_m * x0 * x0;
    if (fabs(del_f) >= 0.999 * lam_f) {
        del_f = 0.99 * lam_f * ((del_f >= 0.0) ? 1.0 : -1.0);
    }
    iv lam = iv_pt(lam_f), delta = iv_pt(del_f);
    iv m_left = iv_add(iv_add(lam, delta), iv_mul(iv_sub(lam, iv_pt(1.0)), r1));
    iv lmd = iv_sub(lam, delta);
    iv rL = iv_pt(r1.lo), rU = iv_pt(r1.hi);
    iv mr_L = iv_sub(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(rL, lmd))), iv_mul(lam, rL));
    iv mr_U = iv_sub(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(rU, lmd))), iv_mul(lam, rU));
    double M_lo = fmin(m_left.lo, fmin(mr_L.lo, mr_U.lo));
    iv lb = iv_add(iv_sub(iv_pt(M_lo), lam), iv_mul(delta, alpha));
    return (lb.lo > 0.0) ? lb.lo : 0.0;
}

static double iv_thm16c_lb(iv r1, iv alpha) {
    int n_r = (int)ceil((r1.hi - r1.lo) / 0.04);
    if (n_r < 1) n_r = 1; if (n_r > 8) n_r = 8;
    double worst = 1e30;
    for (int j = 0; j < n_r; j++) {
        double ra = r1.lo + (r1.hi - r1.lo) * ((double)j / (double)n_r);
        double rb = (j + 1 == n_r) ? r1.hi : (r1.lo + (r1.hi - r1.lo) * ((double)(j + 1) / (double)n_r));
        if (ra > rb) ra = rb;
        double v = thm16c_lb_single(iv_mk(ra, rb), alpha);
        if (v < worst) worst = v;
        if (worst <= 0.0) return 0.0;
    }
    return worst;
}


/* ==================== THEOREM 16g (Exact closed-form Re(c*mu) + 0.5*r1*(1-s) >= lb_16g) ==================== */
static double thm16g_lb_single(iv r1, iv alpha, iv s) {
    if (r1.lo < 1.0) return 0.0;
    double r1_m = 0.5 * (r1.lo + r1.hi);
    double c_eff_m = r1_m - 0.5;
    double kappa_m = 0.5 * r1_m;
    double fracs[4] = {1.0, 0.85, 0.65, 0.45};
    double best = 0.0;
    for (int fi = 0; fi < 4; fi++) {
        double x = fracs[fi] / r1_m;
        double lam_f = (r1_m + kappa_m + 2.0 * c_eff_m * x + c_eff_m * x * x) / (2.0 * (1.0 + r1_m));
        double del_f = lam_f - c_eff_m * x * x;
        if (lam_f <= fabs(del_f) + 1e-12) continue;
        iv lam = iv_pt(lam_f), delta = iv_pt(del_f);
        iv lmd = iv_sub(lam, delta);
        /* m_left = lam + delta + (lam - 1)*r1 (linear in r1 -> zero dependency!) */
        iv m_left = iv_add(iv_add(lam, delta), iv_mul(iv_sub(lam, iv_pt(1.0)), r1));
        /* m_right(r) = 2*sqrt((r - 0.5)*(lam - delta)) + (0.5 - lam)*r (CONCAVE in r >= 1 -> min at endpoints!) */
        iv rL = iv_pt(r1.lo), rU = iv_pt(r1.hi);
        iv mr_L = iv_add(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(iv_sub(rL, iv_pt(0.5)), lmd))),
                         iv_mul(iv_sub(iv_pt(0.5), lam), rL));
        iv mr_U = iv_add(iv_mul(iv_pt(2.0), iv_sqrt(iv_mul(iv_sub(rU, iv_pt(0.5)), lmd))),
                         iv_mul(iv_sub(iv_pt(0.5), lam), rU));
        double M_lo = fmin(m_left.lo, fmin(mr_L.lo, mr_U.lo));
        iv comb = iv_add(iv_sub(iv_pt(M_lo), lam), iv_mul(delta, alpha));
        /* Subtract 0.5 * r1 * (1 - s) */
        iv pen = iv_mul(iv_mul(iv_pt(0.5), r1), iv_sub(iv_pt(1.0), s));
        double lb = iv_sub(comb, pen).lo;
        if (lb > best) best = lb;
    }
    return best;
}

static double iv_thm16g_recmu_lb(iv r1, iv alpha, iv s) {
    if (r1.lo < 1.0) return 0.0;
    int n_r = (int)ceil((r1.hi - r1.lo) / 0.04);
    if (n_r < 1) n_r = 1;
    double worst = 1e30;
    for (int j = 0; j < n_r; j++) {
        double ra = r1.lo + (r1.hi - r1.lo) * ((double)j / (double)n_r);
        double rb = (j + 1 == n_r) ? r1.hi : (r1.lo + (r1.hi - r1.lo) * ((double)(j + 1) / (double)n_r));
        if (ra > rb) ra = rb;
        double v = thm16g_lb_single(iv_mk(ra, rb), alpha, s);
        if (v < worst) worst = v;
        if (worst <= 0.0) return 0.0;
    }
    return worst;
}

/* ==================== THEOREM 21b (Closed-form, ZERO d-grid) ==================== */
static double thm21b_point_t(iv r1, iv t_iv, iv lam) {
    iv one = iv_pt(1.0);
    iv r12 = iv_sqr(r1);
    double best = -1e30;

    iv omt = iv_sub(one, t_iv);
    iv d_cut = iv_mul(iv_sqrt(omt), r1);
    iv omr1 = iv_sub(one, r1);
    iv d_low1 = iv_mk(fmax(0.0, omr1.lo), fmax(0.0, omr1.hi));

    /* Boundary 1: d_low1 */
    if (r1.hi <= 1.0) {
        iv arg = iv_sub(one, iv_mul(r1, t_iv));
        if (arg.lo > 0.0) {
            iv v = iv_add(iv_log(arg), iv_mul(lam, r1));
            if (v.hi > best) best = v.hi;
        }
    } else if (r1.lo >= 1.0) {
        if (omt.lo > 0.0) {
            iv v = iv_add(iv_log(omt), lam);
            if (v.hi > best) best = v.hi;
        }
    } else {
        iv arg = iv_sub(one, iv_div(iv_mul(r1, t_iv), iv_add(r1, d_low1)));
        if (arg.lo > 0.0) {
            iv v = iv_sub(iv_log(arg), iv_mul(lam, iv_sub(d_low1, one)));
            if (v.hi > best) best = v.hi;
        }
    }

    /* Boundary 2: d_cut -> exact 0.5*log(1 - t) - lam*(d_cut - 1) */
    if (d_cut.hi >= d_low1.lo && omt.lo > 0.0) {
        iv v = iv_sub(iv_mul(iv_pt(0.5), iv_log(omt)), iv_mul(lam, iv_sub(d_cut, one)));
        if (v.hi > best) best = v.hi;
    }

    /* Boundary 3: d = 1 + r1 -> exact log(1 + r1*t) - lam*r1 */
    {
        iv v = iv_sub(iv_log(iv_add(one, iv_mul(r1, t_iv))), iv_mul(lam, r1));
        if (v.hi > best) best = v.hi;
    }

    /* Boundary 4: d = r1 - 1 (when r1 > 1 and r1 - 1 >= d_cut) */
    if (r1.hi > 1.0) {
        iv r1m1 = iv_sub(r1, one);
        if (r1m1.hi >= d_cut.lo) {
            iv a1 = iv_abs(iv_sub(one, iv_mul(r1, t_iv)));
            if (a1.hi > 0.0) {
                iv v = iv_sub(iv_pt(up_log(a1.hi)), iv_mul(lam, iv_sub(r1, iv_pt(2.0))));
                if (v.hi > best) best = v.hi;
            }
        }
    }

    /* Interior stationary point of Piece 1 */
    {
        iv half_rt = iv_mul(iv_pt(0.5), iv_mul(r1, t_iv));
        iv rt_over_lam = iv_div(iv_mul(r1, t_iv), lam);
        iv d1s = iv_add(iv_neg(iv_mul(r1, iv_sub(one, iv_mul(iv_pt(0.5), t_iv)))),
                        iv_sqrt(iv_add(iv_sqr(half_rt), rt_over_lam)));
        if (d1s.hi >= d_low1.lo && d1s.lo <= d_cut.hi) {
            iv d1c = iv_mk(fmax(d_low1.lo, d1s.lo), fmin(d_cut.hi, d1s.hi));
            if (d1c.lo <= d1c.hi) {
                iv arg = iv_sub(one, iv_div(iv_mul(r1, t_iv), iv_add(r1, d1c)));
                if (arg.lo > 0.0) {
                    iv v = iv_sub(iv_log(arg), iv_mul(lam, iv_sub(d1c, one)));
                    if (v.hi > best) best = v.hi;
                }
            }
        }
    }

    /* Interior stationary point of Piece 2 (local MAX d2_minus only!) */
    if (r1.hi > 1.0) {
        iv r1m1 = iv_sub(r1, one);
        iv d_hi2 = iv_mk(fmax(0.0, r1m1.lo), r1m1.hi);
        if (d_hi2.hi >= d_cut.lo) {
            iv half_rt = iv_mul(iv_pt(0.5), iv_mul(r1, t_iv));
            iv disc2 = iv_sub(iv_sqr(half_rt), iv_div(iv_mul(r1, t_iv), lam));
            if (disc2.hi >= 0.0) {
                iv sd2 = iv_sqrt(iv_mk(fmax(0.0, disc2.lo), disc2.hi));
                iv d2 = iv_sub(iv_mul(r1, iv_sub(one, iv_mul(iv_pt(0.5), t_iv))), sd2);
                if (d2.hi >= d_cut.lo && d2.lo <= d_hi2.hi) {
                    iv d2c = iv_mk(fmax(d_cut.lo, d2.lo), fmin(d_hi2.hi, d2.hi));
                    if (d2c.lo <= d2c.hi) {
                        iv num2 = iv_sub(d2c, iv_mul(omt, r1));
                        iv den2 = iv_sub(r1, d2c);
                        if (num2.hi > 0.0 && den2.lo > 0.0) {
                            iv q2 = iv_div(iv_mk(fmax(1e-30, num2.lo), num2.hi), den2);
                            iv v = iv_sub(iv_log(q2), iv_mul(lam, iv_sub(d2c, one)));
                            if (v.hi > best) best = v.hi;
                        }
                    }
                }
            }
        }
    }

    /* Interior stationary point of Piece 3 (local MAX d3_plus only, exact monotonicity h(d3) <= h(d3_lo)) */
    {
        iv abs_r1m1 = iv_abs(iv_sub(r1, one));
        iv d_low3 = iv_mk(fmax(abs_r1m1.lo, d_cut.lo), fmax(abs_r1m1.hi, d_cut.hi));
        iv d_hi3 = iv_add(one, r1);
        iv c0 = iv_mul(omt, iv_sub(one, iv_mul(t_iv, r12)));
        iv disc3 = iv_sub(one, iv_div(iv_mul(iv_mul(iv_pt(4.0), iv_sqr(lam)), c0), t_iv));
        if (disc3.hi >= 0.0) {
            iv sd3 = iv_sqrt(iv_mk(fmax(0.0, disc3.lo), disc3.hi));
            iv d3 = iv_div(iv_add(one, sd3), iv_mul(iv_pt(2.0), lam));
            if (d3.hi >= d_low3.lo && d3.lo <= d_hi3.hi) {
                double d3_lo_v = fmax(d_low3.lo, d3.lo);
                iv d3_lo = iv_pt(d3_lo_v);
                iv arg = iv_div(iv_mul(t_iv, d3_lo), lam);
                if (arg.hi > 0.0) {
                    iv v = iv_sub(iv_mul(iv_pt(0.5), iv_pt(up_log(arg.hi))), iv_mul(lam, iv_sub(d3_lo, one)));
                    if (v.hi > best) best = v.hi;
                }
            }
        }
    }

    return best;
}

static double iv_thm21b_ub(iv r1, double ta_all, double tb_all) {
    double segL[2], segU[2];
    int n_seg = 1;
    if (r1.lo < 1.0 && r1.hi > 1.0) {
        segL[0] = r1.lo; segU[0] = 1.0;
        segL[1] = 1.0;   segU[1] = r1.hi;
        n_seg = 2;
    } else {
        segL[0] = r1.lo; segU[0] = r1.hi;
    }
    double t_mid = 0.5 * (ta_all + tb_all);
    double max_t_w = fmin(0.03, fmax(1e-5, 0.10 * t_mid * t_mid));
    double max_r1_w = fmin(0.03, fmax(1e-4, 0.30 * t_mid * t_mid));
    int n_t = (int)ceil((tb_all - ta_all) / max_t_w);
    if (n_t < 1) n_t = 1; if (n_t > 8) n_t = 8;

    double worst = -1e30;
    for (int sg = 0; sg < n_seg; sg++) {
        int n_r = (int)ceil((segU[sg] - segL[sg]) / max_r1_w);
        if (n_r < 1) n_r = 1; if (n_r > 24) n_r = 24;
        for (int j = 0; j < n_r; j++) {
            double ra = segL[sg] + (segU[sg] - segL[sg]) * ((double)j / (double)n_r);
            double rb = (j + 1 == n_r) ? segU[sg] : (segL[sg] + (segU[sg] - segL[sg]) * ((double)(j + 1) / (double)n_r));
            if (ra > rb) ra = rb;
            iv r_sub = iv_mk(ra, rb);
            double r_m = 0.5 * (ra + rb);
            for (int k = 0; k < n_t; k++) {
                double ta = ta_all + (tb_all - ta_all) * ((double)k / (double)n_t);
                double tb = (k + 1 == n_t) ? tb_all : (ta_all + (tb_all - ta_all) * ((double)(k + 1) / (double)n_t));
                if (ta > tb) ta = tb;
                iv t_sub = iv_mk(ta, tb);
                double t_m = 0.5 * (ta + tb);
                double c0_m = (1.0 - t_m) * (1.0 - t_m * r_m * r_m);
                double lam_tan = t_m / fmax(0.05, c0_m + t_m);
                double lam_sec;
                if (r_m < 1.0) {
                    lam_sec = (log(1.0 + r_m * t_m) - log(fmax(1e-6, 1.0 - r_m * t_m))) / fmax(1e-6, 2.0 * r_m);
                } else {
                    lam_sec = (log(1.0 + r_m * t_m) - log(fmax(1e-6, 1.0 - t_m))) / (1.0 + r_m);
                }
                double lam_pm = 0.5 * (log(1.0 + r_m * t_m) - log(fmax(1e-6, fabs(1.0 - r_m * t_m))));
                double lams[8] = {lam_sec, lam_pm, 0.5 * (lam_tan + lam_sec), lam_tan, 1.05 * lam_sec, 1.15 * lam_sec, 1.30 * lam_sec, 0.92 * lam_sec};
                double best_tile = 0.0;
                /* Theorem 21c: Psi_{r1, t}(d) is decreasing (Piece 1), increasing (Piece 2), and
                 * strictly convex (Piece 3) in t => max_{t in [ta,tb]} max_d [Psi(d,t) - lam*(d-1)]
                 * is EXACTLY max(eval at point ta, eval at point tb)! ZERO t-interval overestimation! */
                iv t_a_pt = iv_pt(ta), t_b_pt = iv_pt(tb);
                int n_li = (r_m > 3.5) ? 8 : 4;
                for (int li = 0; li < n_li; li++) {
                    if (lams[li] <= 1e-6) continue;
                    double va = thm21b_point_t(r_sub, t_a_pt, iv_pt(lams[li]));
                    double vb = thm21b_point_t(r_sub, t_b_pt, iv_pt(lams[li]));
                    double v = fmax(va, vb);
                    if (v < best_tile) best_tile = v;
                    if (best_tile < -1e-4) break;
                }
                if (best_tile > worst) worst = best_tile;
                if (worst >= 0.0) return 0.0;
            }
        }
    }
    return worst;
}

static double iv_thm20a_ub(iv r1, iv t_iv) {
    iv u = iv_sub(iv_pt(1.0), t_iv);
    iv r12 = iv_sqr(r1);
    iv ur2 = iv_mul(u, r12);
    if (u.hi <= 0.15 && ur2.hi <= 0.25) {
        iv arg = iv_sub(iv_pt(1.0), iv_mul(t_iv, ur2));
        if (arg.lo > 0.0) {
            iv v = iv_mul(iv_pt(0.5), iv_log(arg));
            if (v.hi < 0.0) return v.hi;
        }
    }
    return 0.0;
}

/* ==================== PATH 1 (Theorem 15 + 19 + 20a + 21b + 18c + 8) ==================== */
static int path1_check_g1_alpha_eta(double m_val, iv r1, iv s, iv abs_b, double L_lo_val, double re2_lo_val, double one_m_g1_lo, double alpha_hi_val, double eta_f, double kappa_f) {
    if (L_lo_val <= 1e-12) return 0;
    iv m = iv_pt(m_val);
    iv L_lo = iv_pt(L_lo_val);
    iv r1_hi = iv_pt(r1.hi);
    iv sU = iv_pt(s.hi);
    iv denom_hi = iv_mul(iv_sqr(r1_hi), sU);

    /* eta-Sharpened Theorem 15: pick eta in (0, 1] so on [0, tau1] with tau1 = min(1, eta*L/denom),
     * beta(t) <= 1 - (2 - eta)*L*t => R(tau1) shrinks by (2 - eta)^2 (up to 3.24x smaller!)! */
    (void)0;
    iv kL = iv_mul(iv_pt(kappa_f), L_lo);

    iv tau_ratio = iv_div(iv_mul(iv_pt(eta_f), L_lo), denom_hi);
    double tau_val = fmin(1.0, tau_ratio.lo);
    if (tau_val <= 1e-10) return 0;
    iv tau_iv = iv_pt(tau_val);

    /* Term 1: |F(tau1)| <= exp(-0.5 * m * (2 - eta) * L_lo * tau1) */
    iv F_ub = iv_exp(iv_neg(iv_mul(iv_mul(iv_pt(0.5), m), iv_mul(kL, tau_iv))));

    /* Term 2: R(tau1) <= 4*sqrt(e)*m*denom_hi / ((m+1)*(m+3)*((2-eta)*L_lo)^2) */
    double sqrt_e_up = up_sqrt(up_exp(1.0));
    iv R_num = iv_mul(iv_mul(iv_pt(4.0 * sqrt_e_up), m), denom_hi);
    iv R_den = iv_mul(iv_mul(iv_add(m, iv_pt(1.0)), iv_add(m, iv_pt(3.0))), iv_sqr(kL));
    iv R_ub = iv_div(R_num, R_den);
    if (iv_add(F_ub, R_ub).hi >= 0.9999) return 0;

    /* Term 3: min(exact AM-GM r1*e^{1-r1}*s^{(m+1)/2}, Theorem 8 variance-sharpened bound)!
     * Note: x*e^{1-x} is strictly DECREASING for x >= 1, and increasing for x <= 1 (max = 1 at x = 1)! */
    iv b_lo = iv_pt(abs_b.lo);
    iv s_pow = iv_exp(iv_mul(iv_mul(iv_pt(0.5), m), iv_log(sU)));
    /* Exact upper bound on r1 * exp(1 - r1) over r1 in [r1.lo, r1.hi]: */
    double re1mr_hi;
    if (r1.lo >= 1.0) {
        re1mr_hi = iv_mul(iv_pt(r1.lo), iv_exp(iv_sub(iv_pt(1.0), iv_pt(r1.lo)))).hi;
    } else if (r1.hi <= 1.0) {
        re1mr_hi = iv_mul(iv_pt(r1.hi), iv_exp(iv_sub(iv_pt(1.0), iv_pt(r1.hi)))).hi;
    } else {
        re1mr_hi = 1.0;
    }
    /* Theorem 26: m*|c*mu|/n * e^{1-r1} * s^{m/2} <= min(r1*e^{1-r1}*sqrt(s), 2*e^{1-r1}) * s^{m/2}! */
    double cmu_e1mr_hi = fmin(iv_mul(iv_pt(re1mr_hi), iv_sqrt(sU)).hi,
                              iv_mul(iv_pt(2.0), iv_exp(iv_sub(iv_pt(1.0), iv_pt(r1.lo)))).hi);
    iv int_amgm = iv_mul(iv_pt(cmu_e1mr_hi), s_pow);
    iv int_term = int_amgm;
    if (iv_mul(iv_sqrt(m), b_lo).lo >= 2.0) {
        iv decay = iv_exp(iv_neg(iv_mul(iv_pt(0.13), iv_mul(iv_sqrt(iv_sub(m, iv_pt(1.0))), b_lo))));
        iv int_thm8 = iv_mul(iv_mul(int_amgm, iv_pt(up_exp(1.0))), decay);
        if (int_thm8.hi < int_term.hi) int_term = int_thm8;
    }
    if (iv_add(iv_add(F_ub, R_ub), int_term).hi >= 0.99999) return 0;

    /* Term 4: Tail on [tau_val, 1.0] */
    iv tail_term = iv_pt(0.0);
    if (tau_val < 1.0 - 1e-12) {
        double t_pts[140];
        int nt = 0;
        double t_split = fmax(tau_val, 0.90);
        t_pts[nt++] = tau_val;
        double t_cur = tau_val;
        while (t_cur * 1.35 < t_split - 1e-9 && nt < 110) {
            t_cur *= 1.25;
            t_pts[nt++] = t_cur;
        }
        if (t_split > t_pts[nt - 1] + 1e-12) t_pts[nt++] = t_split;
        double u_edges[10] = {0.06, 0.03, 0.015, 0.006, 0.002, 0.0008, 0.0003, 0.00008, 0.00002, 0.0};
        for (int ui = 0; ui < 9; ui++) {
            double te = 1.0 - u_edges[ui];
            if (te > t_pts[nt - 1] + 1e-12 && nt < 125) t_pts[nt++] = te;
        }
        if (sU.hi < 1.0 - 1e-12 && nt < 130) {
            double du = (1.0 - sU.hi) / fmax(1.0, r1_hi.hi);
            double t_dyn1 = 1.0 - 0.40 * du;
            double t_dyn2 = 1.0 - 0.15 * du;
            if (t_dyn1 > t_pts[nt - 1] + 1e-12 && t_dyn1 < 1.0) t_pts[nt++] = t_dyn1;
            if (t_dyn2 > t_pts[nt - 1] + 1e-12 && t_dyn2 < 1.0) t_pts[nt++] = t_dyn2;
        }
        if (t_pts[nt - 1] < 1.0) t_pts[nt++] = 1.0;

        iv tail_sum = iv_pt(0.0);
        for (int k = 0; k < nt - 1; k++) {
            double ta = t_pts[k], tb = t_pts[k + 1];
            if (tb <= ta + 1e-15) continue;
            iv t_sub = iv_mk(ta, tb);
            iv u19 = iv_add(iv_log(iv_add(iv_pt(1.0), iv_mul(r1, iv_sub(iv_pt(1.0), t_sub)))),
                            iv_mul(iv_pt(0.5), iv_log(s)));
            double u20a = iv_thm20a_ub(r1, t_sub);
            iv bt_a = iv_add(iv_sub(iv_pt(1.0), iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(ta)))),
                             iv_mul(denom_hi, iv_sqr(iv_pt(ta))));
            iv bt_b = iv_add(iv_sub(iv_pt(1.0), iv_mul(iv_pt(2.0), iv_mul(L_lo, iv_pt(tb)))),
                             iv_mul(denom_hi, iv_sqr(iv_pt(tb))));
            double bt_max = fmax(bt_a.hi, bt_b.hi);
            double u_beta = (bt_max < 1.0) ? (0.5 * up_log(fmax(1e-30, bt_max))) : 0.0;
            double u18c = 0.0;
            if (re2_lo_val > 0.0 && iv_mul(r1_hi, iv_pt(tb)).hi < 0.85) {
                iv ta_iv = iv_pt(ta), tb_iv = iv_pt(tb);
                iv r13 = iv_mul(iv_sqr(r1_hi), r1_hi);
                iv tb3 = iv_mul(iv_sqr(tb_iv), tb_iv);
                iv cub = iv_div(iv_mul(iv_mul(r13, sU), tb3),
                                iv_mul(iv_pt(3.0), iv_sub(iv_pt(1.0), iv_mul(r1_hi, tb_iv))));
                iv lin = iv_add(iv_mul(ta_iv, L_lo), iv_mul(iv_mul(iv_pt(0.5), iv_pt(re2_lo_val)), iv_sqr(ta_iv)));
                u18c = iv_sub(cub, lin).hi;
            }
            /* Theorem 21d, 21e, 21f (exact closed-form, ALL r1 > 0!):
             *   r1 >= 1 and r1*t <= 1/6: E[log|1-ctq|] <= -0.20 * r1 * t^2
             *   r1 >= 1 and r1*t <= 1/2: E[log|1-ctq|] <= -(1/6) * t^2
             *   r1 <= 1 and t <= 1/2:    E[log|1-ctq|] <= -0.125 * r1^2 * t^2 (Theorem 21f!)
             *   crossing r1=1 & r1*t<=1/2: <= -0.125 * min(r1.lo^2, 1) * t^2 */
            double u21d = 0.0;
            if (r1.lo >= 1.0 && iv_mul(r1_hi, iv_pt(tb)).hi <= 0.50) {
                u21d = iv_neg(iv_mul(iv_pt(0.16666666666666), iv_sqr(iv_pt(ta)))).hi;
                if (iv_mul(r1_hi, iv_pt(tb)).hi <= 0.16666666666666) {
                    double u21e = iv_neg(iv_mul(iv_mul(iv_pt(0.20), iv_pt(r1.lo)), iv_sqr(iv_pt(ta)))).hi;
                    if (u21e < u21d) u21d = u21e;
                }
            } else if (r1.hi <= 1.0 && tb <= 0.50) {
                u21d = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_sqr(iv_pt(r1.lo))), iv_sqr(iv_pt(ta)))).hi;
            } else if (r1.hi <= 1.0 && tb <= 1.0) {
                /* Theorem 21g (exact 6-line proof): E[log|1-ctq|] <= -0.125 * r1^2 * t^2 * (1-t) for all r1<=1, t in [0,1]!
                 * Since t^2*(1-t) is unimodal on [0,1], its minimum on [ta, tb] is at ta or tb! */
                double g_ta = iv_mul(iv_sqr(iv_pt(ta)), iv_sub(iv_pt(1.0), iv_pt(ta))).lo;
                double g_tb = iv_mul(iv_sqr(iv_pt(tb)), iv_sub(iv_pt(1.0), iv_pt(tb))).lo;
                double g_min = fmin(g_ta, g_tb);
                if (g_min > 0.0) {
                    u21d = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_sqr(iv_pt(r1.lo))), iv_pt(g_min))).hi;
                }
            } else if (tb <= 0.50 && iv_mul(r1_hi, iv_pt(tb)).hi <= 0.50) {
                double c_min = fmin(1.0, iv_sqr(iv_pt(r1.lo)).lo);
                u21d = iv_neg(iv_mul(iv_mul(iv_pt(0.125), iv_pt(c_min)), iv_sqr(iv_pt(ta)))).hi;
            }
            /* Theorem 19b: E[log|1-ctq|] <= log(1 - t*(1 - gamma_1)) (valid ALL THE WAY to s = 1.0!) */
            double u19b = 0.0;
            if (one_m_g1_lo > 0.0) {
                iv arg19b = iv_sub(iv_pt(1.0), iv_mul(iv_pt(ta), iv_pt(one_m_g1_lo)));
                if (arg19b.hi > 0.0) u19b = up_log(arg19b.hi);
                else u19b = -100.0;
            }
            /* Theorem 31 (5-line exact proof, ALL r1 > 0, t in [0,1]):
             * E[log|1-ctq|] <= -r1*t*(r1*t - 2*alpha)/(2*(1+r1*t)^2) + (1 + 1/(1+r1*t)^2)*r1*(1-t)! */
            double u31 = 0.0;
            if (alpha_hi_val < 1e8) {
                iv rt = iv_mul(r1, t_sub);
                iv op2 = iv_sqr(iv_add(iv_pt(1.0), rt));
                iv num1 = iv_mul(rt, iv_sub(rt, iv_mul(iv_pt(2.0), iv_pt(alpha_hi_val))));
                iv term1 = iv_div(num1, iv_mul(iv_pt(2.0), op2));
                iv term2 = iv_mul(iv_add(iv_pt(1.0), iv_div(iv_pt(1.0), op2)), iv_mul(r1, iv_sub(iv_pt(1.0), t_sub)));
                u31 = iv_sub(term2, term1).hi;
            }
            double u_hi = fmin(0.0, fmin(u19.hi, fmin(u19b, fmin(u20a, fmin(u_beta, fmin(u18c, fmin(u21d, u31)))))));
            if (iv_mul(m, iv_pt(u_hi)).hi > -20.0) {
                double u21b = iv_thm21b_ub(r1, ta, tb);
                if (u21b < u_hi) u_hi = u21b;
            }
            if (iv_mul(m, iv_pt(u_hi)).hi > -1.0) return 0;
            iv dt = iv_sub(iv_pt(tb), iv_pt(ta));
            tail_sum = iv_add(tail_sum, iv_mul(dt, iv_exp(iv_mul(m, iv_pt(u_hi)))));
        }
        /* Theorem 26: |c*mu| <= E[|c*q|] <= min(2, r1*sqrt(s)) for ALL r1 > 0! */
        iv cmu_ub = iv_pt(fmin(2.0, iv_mul(r1_hi, iv_sqrt(sU)).hi));
        tail_term = iv_mul(iv_mul(m, cmu_ub), tail_sum);
    }

    iv tot = iv_add(iv_add(F_ub, R_ub), iv_add(int_term, tail_term));
    return (tot.hi < 1.0) ? 1 : 0;
}

static int path1_check_g1_alpha(double m_val, iv r1, iv s, iv abs_b, double L_lo_val, double re2_lo_val, double one_m_g1_lo, double alpha_hi_val) {
    if (L_lo_val <= 1e-12) return 0;
    double denom = r1.hi * r1.hi * s.hi;
    double mL2_over_d = m_val * L_lo_val * L_lo_val / fmax(1e-18, denom);
    if (mL2_over_d > 40.0 && path1_check_g1_alpha_eta(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, one_m_g1_lo, alpha_hi_val, 0.35, 1.65)) return 1;
    if (mL2_over_d > 7.5  && path1_check_g1_alpha_eta(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, one_m_g1_lo, alpha_hi_val, 0.55, 1.45)) return 1;
    if (mL2_over_d > 3.5  && path1_check_g1_alpha_eta(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, one_m_g1_lo, alpha_hi_val, 0.78, 1.22)) return 1;
    return path1_check_g1_alpha_eta(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, one_m_g1_lo, alpha_hi_val, 1.0, 1.0);
}

static int path1_check_g1(double m_val, iv r1, iv s, iv abs_b, double L_lo_val, double re2_lo_val, double one_m_g1_lo) {
    return path1_check_g1_alpha(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, one_m_g1_lo, 1e9);
}

static int path1_check(double m_val, iv r1, iv s, iv abs_b, double L_lo_val, double re2_lo_val) {
    return path1_check_g1(m_val, r1, s, abs_b, L_lo_val, re2_lo_val, 0.0);
}

/* ==================== PATH 2 (Scale-Invariant Dichotomy for small eps_b, ALL n >= N0) ==================== */
/*
 * For r1 > 1 on a 4D box (even fat boxes touching b = -1!):
 *   If Re(c*mu) >= L_sp(m) := C0 * r1_hi * sqrt(s_hi) / sqrt(m): Path 1 closes it!
 *   If Re(c*mu) <  L_sp(m):
 *     By Exact Theorem 16c-Corollary: eps_b < (2*r1/(r1-1)) * L_sp(m) = O(m^{-1/2})!
 *     (And if eps_b_box_hi == 0, eps_b == 0 identically!)
 *     Subcase B1: |alpha_c| <= A_cut * sqrt(m) -> Direct Complex Gaussian (Thm 18b + 22a)
 *     Subcase B2: A_cut * sqrt(m) <= |alpha_c| <= m * sqrt(L_sp^2 + im1_ub^2) -> 2-step IBP (Thm 22b + 18b + 22a)!
 */
static int path2_check_dichotomy(double m_val, iv r1, iv s, iv abs_b, double eps_b_box_hi, double L_sp_val) {
    if (r1.lo < 0.5) return 0;
    iv m = iv_pt(m_val);
    iv r1_lo = iv_pt(r1.lo), r1_hi = iv_pt(r1.hi);
    iv s_lo = iv_pt(s.lo), s_hi = iv_pt(s.hi);
    iv L_sp = iv_pt(L_sp_val);

    /* Effective upper bound on eps_b when Re(c*mu) < L_sp: min(eps_b_box_hi, 2*r1/(r1-1) * L_sp) */
    double eb_hi_v = eps_b_box_hi;
    if (r1.lo > 1.0001) {
        iv eb_from_16c = iv_mul(iv_div(iv_mul(iv_pt(2.0), r1_hi), iv_sub(r1_lo, iv_pt(1.0))), L_sp);
        if (eb_from_16c.hi < eb_hi_v) eb_hi_v = eb_from_16c.hi;
    }
    iv eb_hi = iv_pt(eb_hi_v);

    /* Theorem 22a */
    iv y2_ub = iv_mul(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), r1_hi)), eb_hi);
    iv re2_lo = iv_mul(iv_sqr(r1_lo), iv_sub(s_lo, iv_mul(iv_pt(2.0), y2_ub)));
    if (re2_lo.lo <= 0.05) return 0;
    iv im2_ub = iv_mul(iv_mul(iv_pt(2.0), iv_sqr(r1_hi)), iv_sqrt(iv_mul(s_hi, y2_ub)));
    iv im1_ub = iv_mul(r1_hi, iv_sqrt(y2_ub));
    iv re2_hi = iv_mul(iv_sqr(r1_hi), s_hi);

    /* First verify Path 1 closes Re(c*mu) >= L_sp (using re2_lo from the box if eps_b_box_hi is small, else 0) */
    iv y2_box = iv_mul(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), r1_hi)), iv_pt(eps_b_box_hi));
    iv re2_box = iv_mul(iv_sqr(r1_lo), iv_sub(s_lo, iv_mul(iv_pt(2.0), y2_box)));
    double re2_p1 = (re2_box.lo > 0.0) ? re2_box.lo : 0.0;
    double alpha_box_hi = iv_add(iv_sub(r1_hi, iv_pt(1.0)), iv_pt(eps_b_box_hi)).hi;
    if (!path1_check_g1_alpha(m_val, r1, s, abs_b, L_sp_val, re2_p1, 0.0, alpha_box_hi)) return 0;

    /* Now certify Path 2 for Re(c*mu) < L_sp! */
    iv c2_lo = iv_mul(iv_pt(0.35), re2_lo);
    iv r13 = iv_mul(iv_sqr(r1_hi), r1_hi);
    double t1_val = fmin(0.15, fmin(iv_div(iv_pt(0.25), r1_hi).lo,
                                    iv_div(iv_mul(iv_pt(0.30), re2_lo), iv_mul(r13, s_hi)).lo));
    if (t1_val <= 1e-4) return 0;

    /* Certify far tail [t1_val, 1.0] has m * u_hi <= -15 (strictly decreasing in m!) */
    double t_pts[64];
    int nt = 0;
    double t_split = fmax(t1_val, 0.90);
    t_pts[nt++] = t1_val;
    double t_cur = t1_val;
    while (t_cur * 1.45 < t_split - 1e-9 && nt < 54) {
        t_cur *= 1.45;
        t_pts[nt++] = t_cur;
    }
    if (t_split > t_pts[nt - 1] + 1e-12) t_pts[nt++] = t_split;
    double u_edges[7] = {0.06, 0.03, 0.015, 0.006, 0.002, 0.0005, 0.0};
    for (int ui = 0; ui < 7; ui++) {
        double te = 1.0 - u_edges[ui];
        if (te > t_pts[nt - 1] + 1e-12) t_pts[nt++] = te;
    }
    if (t_pts[nt - 1] < 1.0) t_pts[nt++] = 1.0;

    iv far_tail = iv_pt(0.0);
    for (int k = 0; k < nt - 1; k++) {
        double ta = t_pts[k], tb = t_pts[k + 1];
        if (tb <= ta + 1e-15) continue;
        iv t_sub = iv_mk(ta, tb);
        iv u19 = iv_add(iv_log(iv_add(iv_pt(1.0), iv_mul(r1, iv_sub(iv_pt(1.0), t_sub)))),
                        iv_mul(iv_pt(0.5), iv_log(s)));
        double u20a = iv_thm20a_ub(r1, t_sub);
        /* Theorem 31 inside Path 2 far_tail */
        iv rt31 = iv_mul(r1, t_sub);
        iv op2_31 = iv_sqr(iv_add(iv_pt(1.0), rt31));
        iv num1_31 = iv_mul(rt31, iv_sub(rt31, iv_mul(iv_pt(2.0), iv_pt(alpha_box_hi))));
        iv term1_31 = iv_div(num1_31, iv_mul(iv_pt(2.0), op2_31));
        iv term2_31 = iv_mul(iv_add(iv_pt(1.0), iv_div(iv_pt(1.0), op2_31)), iv_mul(r1, iv_sub(iv_pt(1.0), t_sub)));
        double u31 = iv_sub(term2_31, term1_31).hi;
        double u21d = 0.0;
        if (r1.lo >= 1.0 && iv_mul(r1_hi, iv_pt(tb)).hi <= 0.50) {
            u21d = iv_neg(iv_mul(iv_pt(0.16666666666666), iv_sqr(iv_pt(ta)))).hi;
            if (iv_mul(r1_hi, iv_pt(tb)).hi <= 0.16666666666666) {
                double u21e = iv_neg(iv_mul(iv_mul(iv_pt(0.20), r1_lo), iv_sqr(iv_pt(ta)))).hi;
                if (u21e < u21d) u21d = u21e;
            }
        }
        double u_hi = fmin(0.0, fmin(u19.hi, fmin(u20a, fmin(u31, u21d))));
        if (iv_mul(m, iv_pt(u_hi)).hi > -25.0) {
            double u21b = iv_thm21b_ub(r1, ta, tb);
            if (u21b < u_hi) u_hi = u21b;
        }
        if (iv_mul(m, iv_pt(u_hi)).hi > -15.0) return 0;
        far_tail = iv_add(far_tail, iv_mul(iv_sub(iv_pt(tb), iv_pt(ta)), iv_exp(iv_mul(m, iv_pt(u_hi)))));
    }

    /* Scale-invariant tau(m) = K / sqrt(m): choose K_exp = 14.0 when m >= 80000 (exp(-14) ~ 8e-7!) else 7.0 */
    double K_exp = (m_val >= 1e9) ? 24.0 : ((m_val >= 80000.0) ? 14.0 : 7.0);
    iv K_val = iv_sqrt(iv_div(iv_pt(K_exp), c2_lo));
    iv tau_m0 = iv_div(K_val, iv_sqrt(m));
    if (tau_m0.hi >= t1_val) return 0;

    iv near_tail_s = iv_div(iv_exp(iv_pt(-K_exp)), iv_mul(iv_mul(iv_pt(2.0), c2_lo), K_val));
    iv K3 = iv_mul(iv_sqr(K_val), K_val);
    iv E_max = iv_div(iv_mul(iv_mul(r13, s_hi), K3),
                      iv_mul(iv_mul(iv_pt(3.0), iv_sub(iv_pt(1.0), iv_mul(r1_hi, tau_m0))), iv_sqrt(m)));
    if (E_max.hi >= 1.5) return 0;
    iv fac_exp = (E_max.lo > 1e-12) ? iv_div(iv_sub(iv_exp(E_max), iv_pt(1.0)), E_max) : iv_add(iv_pt(1.0), E_max);
    iv err3_s = iv_div(iv_mul(fac_exp, iv_mul(iv_mul(iv_pt(2.0), r13), s_hi)),
                       iv_mul(iv_mul(iv_pt(3.0), iv_sub(iv_pt(1.0), iv_mul(r1_hi, tau_m0))),
                              iv_mul(iv_sqr(re2_lo), iv_sqrt(m))));
    iv s_pow = iv_exp(iv_mul(iv_mul(iv_pt(0.5), m), iv_log(s_hi)));
    iv rhs_s = iv_div(iv_mul(iv_sqrt(m), iv_mul(iv_pt(up_exp(1.0)), s_pow)), iv_add(m, iv_pt(1.0)));

    /* Total error scaled by sqrt(m) (monotonically decreasing in m for ALL m >= m0!) */
    iv tot_err_s = iv_add(iv_add(err3_s, near_tail_s), iv_add(iv_mul(iv_sqrt(m), far_tail), rhs_s));

    /* Case 1: exact b = -1 (eb_hi == 0) -> pure real Gaussian lower bound! */
    iv C0_s = iv_mul(iv_sqrt(m), L_sp);
    if (eb_hi_v <= 1e-12) {
        double u0_v = fmin(K_val.lo, iv_div(iv_pt(2.0), iv_add(C0_s, iv_sqrt(re2_hi))).lo);
        iv u0 = iv_pt(u0_v);
        iv A_eff = iv_add(C0_s, iv_mul(iv_mul(iv_pt(0.5), re2_hi), u0));
        iv main_s = iv_div(iv_sub(iv_pt(1.0), iv_exp(iv_neg(iv_mul(A_eff, u0)))), A_eff);
        return (main_s.lo > tot_err_s.hi) ? 1 : 0;
    }

    /* Case 2: general small eps_b > 0! Split |Im(alpha_c)| / sqrt(m) at M_ibp!
     * Note: |alpha_c| <= sqrt(C0_s^2 + im1_s^2) * sqrt(m), where im1_s = sqrt(m) * im1_ub ~ m^{1/4}!
     *Wait: in Theorem 22b (2-step IBP), for |alpha_c| >= A_ibp * sqrt(m):
     *   sqrt(m) * |int_0^tau g(t) dt| >= (1 / A_max) * [1 - |g(tau)| - (|gamma|*tau*|g(tau)|)/|alpha_c|
     *                                     - (|gamma|/|alpha_c|)*sqrt(pi/(2*re_gamma))*(1 + |gamma|/re_gamma)]
     * where |alpha_c| / sqrt(m) in [A_ibp, A_max], with A_max = sqrt(C0_s^2 + m * im1_ub^2) ~ O(m^{1/4})!
     * Check monotonicity in m for BOTH Subcase B1 (|Im(alpha_c)|/sqrt(m) <= A_ibp) and Subcase B2 (>= A_ibp):
     *   - In B1: im1_s <= A_ibp (CONSTANT in m!), im2_ub <= O(m^{-1/4}) (DECREASING in m!) -> 100% monotone!
     *   - In B2: |alpha_c| >= A_ibp * sqrt(m), so |gamma|/|alpha_c| * sqrt(pi/(2*re_gamma))
     *            = (|c^2*mu_2| / A_ibp) * sqrt(pi / (2*re2)) = CONSTANT / A_ibp (INDEPENDENT of m!)
     *            AND err3_s * A_max ~ m^{-1/2} * m^{1/4} = m^{-1/4} (STRICTLY DECREASING IN m!!)!
     */
    iv gamma_abs_s = iv_sqrt(iv_add(iv_sqr(re2_hi), iv_sqr(im2_ub))); /* |gamma| / m */
    iv pi_iv = iv_pt(3.1415926535897932385);
    iv ibp_const = iv_mul(gamma_abs_s,
                          iv_mul(iv_sqrt(iv_div(pi_iv, iv_mul(iv_pt(2.0), re2_lo))),
                                 iv_add(iv_pt(1.0), iv_div(gamma_abs_s, re2_lo))));
    /* Try BOTH A_ibp choices: (0) 2.5*ibp_const (best for B1), (1) 1.4*ibp2_num (best for A_max-free B2)! */
    iv D_hi_p2 = iv_mul(iv_sqr(r1_hi), s_hi);
    iv d1_p2 = iv_sub(iv_pt(1.0), iv_mul(r1_hi, tau_m0));
    double A_tries[2] = { fmax(2.0, 2.5 * ibp_const.hi), -1.0 };
    iv ibp2_num_p2 = iv_pt(1e9);
    if (d1_p2.lo > 0.2) {
        iv sqrt_pi_2c2_p2 = iv_sqrt(iv_div(pi_iv, iv_mul(iv_pt(2.0), c2_lo)));
        ibp2_num_p2 = iv_div(iv_mul(sqrt_pi_2c2_p2, iv_mul(D_hi_p2, iv_add(iv_pt(1.0), iv_div(D_hi_p2, c2_lo)))),
                             iv_sqr(d1_p2));
        double A_dir = 1.4 * ibp2_num_p2.hi;
        if (A_dir > A_tries[0] && A_dir < 1e4) A_tries[1] = A_dir;
    }

    for (int ai = 0; ai < 2; ai++) {
        double A_ibp_v = A_tries[ai];
        if (A_ibp_v <= 0.0) continue;

        /* Subcase B1: |Im(alpha_c)|/sqrt(m) <= A_ibp_v */
        iv phase_rate = iv_add(iv_pt(A_ibp_v), iv_mul(iv_mul(iv_pt(0.5), im2_ub), K_val));
        double u1_v = fmin(K_val.lo, iv_div(pi_iv, iv_mul(iv_pt(3.0), phase_rate)).lo);
        if (u1_v <= 1e-4) continue;
        double u0_v = fmin(u1_v, iv_div(iv_pt(2.0), iv_add(C0_s, iv_sqrt(re2_hi))).lo);
        iv u0 = iv_pt(u0_v);
        iv A_eff = iv_add(C0_s, iv_mul(iv_mul(iv_pt(0.5), re2_hi), u0));
        double cos_lo = dn_cos_pos(iv_mul(phase_rate, u0).hi);
        iv main_b1 = iv_mul(iv_pt(cos_lo), iv_div(iv_sub(iv_pt(1.0), iv_exp(iv_neg(iv_mul(A_eff, u0)))), A_eff));
        if (main_b1.lo <= tot_err_s.hi) continue;

        /* Subcase B2a: A_max-free Direct 2-Step IBP on F(t) */
        if (d1_p2.lo > 0.2) {
            iv F_tau = iv_exp(iv_neg(iv_pt(K_exp)));
            iv g1_tau_s = iv_div(iv_mul(D_hi_p2, K_val), d1_p2);
            iv b2_dir = iv_add(F_tau,
                               iv_add(iv_div(iv_mul(F_tau, g1_tau_s), iv_pt(A_ibp_v)),
                                      iv_div(ibp2_num_p2, iv_pt(A_ibp_v))));
            double cmu_ub = fmin(2.0, iv_mul(r1_hi, iv_sqrt(s_hi)).hi);
            iv tail_b2 = iv_mul(iv_pt(cmu_ub),
                                iv_add(iv_mul(iv_sqrt(m), near_tail_s),
                                       iv_add(iv_mul(m, far_tail), iv_mul(iv_sqrt(m), rhs_s))));
            if (iv_add(b2_dir, tail_b2).hi < 1.0) return 1;
        }
        /* Subcase B2b: Original Theorem 22b with A_max */
        iv A_max = iv_sqrt(iv_add(iv_sqr(C0_s), iv_mul(m, iv_sqr(im1_ub))));
        if (A_max.hi <= A_ibp_v) return 1;
        iv g_tau = iv_exp(iv_neg(iv_mul(iv_mul(iv_pt(0.5), re2_lo), iv_sqr(K_val))));
        iv c_ibp = iv_add(iv_mul(iv_mul(gamma_abs_s, K_val), g_tau), ibp_const);
        iv one_m_g = iv_sub(iv_pt(1.0), g_tau);
        double A_mono = iv_div(iv_mul(iv_pt(2.0), c_ibp), one_m_g).hi;
        double A_eval_lo = (A_ibp_v >= A_mono) ? A_max.hi : A_ibp_v;
        iv ibp_factor = iv_sub(one_m_g, iv_div(c_ibp, iv_pt(A_eval_lo)));
        if (ibp_factor.lo > 0.1) {
            iv main_b2 = iv_div(ibp_factor, A_max);
            if (main_b2.lo > tot_err_s.hi) return 1;
        }
    }
    return 0;
}

/* ==================== FULL 4D BOX CERTIFIER ==================== */
typedef struct { double aL, aU, bxL, bxU, byL, byU, sL, sU; } Box4D;

static int certify_box_c(double N0, Box4D b) {
    iv a = iv_mk(b.aL, b.aU);
    iv bx = iv_mk(b.bxL, b.bxU);
    iv by = iv_mk(b.byL, b.byU);
    iv s = iv_mk(b.sL, b.sU);
    double m_val = N0 - 1.0;

    /* 1. Geometric & Theorem 23a/23d pruning */
    iv b2 = iv_add(iv_sqr(bx), iv_sqr(by));
    if (b2.lo > 1.0) return 1;
    iv cx = iv_sub(a, bx);
    iv cy = iv_neg(by);
    iv r1 = iv_sqrt(iv_add(iv_sqr(cx), iv_sqr(cy)));
    if (r1.hi <= 1.0 && cx.hi <= 0.0) return 1;

    /* Theorem 23d: s >= 1/(r1+1)^2 */
    iv s_min = (b.bxL == -1.0 && b.bxU == -1.0 && b.byL == 0.0 && b.byU == 0.0)
               ? iv_div(iv_pt(1.0), iv_sqr(iv_pt(r1.hi)))
               : iv_div(iv_pt(1.0), iv_sqr(iv_add(iv_pt(r1.hi), iv_pt(1.0))));
    if (s.hi < s_min.lo) return 1;
    /* Theorem 23a: for r1 > 1, s <= (r1 + 2)/r1^2 */
    if (r1.lo > 1.0) {
        iv r1L = iv_pt(r1.lo);
        iv s_max = iv_div(iv_add(r1L, iv_pt(2.0)), iv_sqr(r1L));
        if (s.lo > s_max.hi) return 1;
    }

    iv alpha;
    if (cx.lo > 0.0) {
        iv cos_th = iv_div(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(cy, cx)))));
        alpha = iv_mul(a, cos_th);
    } else {
        alpha = iv_div(iv_mul(a, cx), r1);
    }
    iv abs_b = iv_sqrt(b2);

    /* Exact zero-dependency enclosure of eps_b = 1 - (r1 - alpha):
     * When cx > 0: r1 - alpha = (-bx)/sqrt(1 + (by/cx)^2) + by^2 / r1 (ZERO a-dependency at by=0!) */
    iv eps_b_iv;
    if (cx.lo > 0.0) {
        iv cos_th_z = iv_div(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(by, cx)))));
        iv r1_m_al = iv_add(iv_mul(iv_neg(bx), cos_th_z), iv_div(iv_sqr(by), r1));
        eps_b_iv = iv_sub(iv_pt(1.0), r1_m_al);
    } else {
        eps_b_iv = iv_sub(iv_pt(1.0), iv_div(iv_sub(b2, iv_mul(a, bx)), r1));
    }
    if (eps_b_iv.lo < 0.0) eps_b_iv.lo = 0.0;
    if (eps_b_iv.hi < 0.0) eps_b_iv.hi = 0.0;

    /* 2. Direct Path 1 via max(Theorem 16c, Theorem 16c-Corollary, Theorem 16g) */
    double L_cor = (r1.lo > 1.0 && eps_b_iv.lo > 0.0)
                   ? iv_mul(iv_div(iv_sub(iv_pt(r1.lo), iv_pt(1.0)), iv_mul(iv_pt(2.0), iv_pt(r1.lo))), iv_pt(eps_b_iv.lo)).lo
                   : 0.0;
    double L_lo = fmax(fmax(iv_thm16c_lb(r1, alpha), L_cor), iv_thm16g_recmu_lb(r1, alpha, s));
    double re2_dir = 0.0;
    if (r1.lo >= 1.0) {
        iv y2_d = iv_mul(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), iv_pt(r1.hi))), iv_pt(eps_b_iv.hi));
        iv r2_d = iv_mul(iv_sqr(iv_pt(r1.lo)), iv_sub(iv_pt(s.lo), iv_mul(iv_pt(2.0), y2_d)));
        if (r2_d.lo > 0.0) re2_dir = r2_d.lo;
    }
    if (L_lo > 1e-6 && path1_check(m_val, r1, s, abs_b, L_lo, re2_dir)) {
        return 1;
    }

    /* 3. Scale-Invariant Path 1 + Path 2a + Path 2b Dichotomy (works for BOTH b=-1 AND fat boxes near b=-1!) */
    if (r1.lo > 1.001) {
        double eps_b_hi = eps_b_iv.hi;
        double C0s[3] = {5.5, 7.5, 10.0};
        for (int ci = 0; ci < 3; ci++) {
            double L_sp = iv_div(iv_mul(iv_pt(C0s[ci]), iv_mul(iv_pt(r1.hi), iv_sqrt(iv_pt(s.hi)))),
                                 iv_sqrt(iv_pt(m_val))).hi;
            if (path2_check_dichotomy(m_val, r1, s, abs_b, eps_b_hi, L_sp)) {
                return 1;
            }
        }
    }

    return 0;
}

static void run_bnb(const char *label, double N0, Box4D init, int max_boxes) {
    Box4D *stack = (Box4D *)malloc((size_t)(max_boxes + 16) * sizeof(Box4D));
    int top = 0, cert = 0;
    stack[top++] = init;
    clock_t t0 = clock();

    while (top > 0 && cert + top < max_boxes) {
        Box4D box = stack[--top];
        if (certify_box_c(N0, box)) {
            cert++;
        } else {
            double w[4] = {1.5 * (box.aU - box.aL), 1.5 * (box.bxU - box.bxL),
                           1.5 * (box.byU - box.byL), 0.5 * (box.sU - box.sL)};
            int dim = 0;
            for (int i = 1; i < 4; i++) if (w[i] > w[dim]) dim = i;
            Box4D b1 = box, b2 = box;
            if (dim == 0) { double mid = 0.5 * (box.aL + box.aU); b1.aU = mid; b2.aL = mid; }
            else if (dim == 1) { double mid = 0.5 * (box.bxL + box.bxU); b1.bxU = mid; b2.bxL = mid; }
            else if (dim == 2) { double mid = 0.5 * (box.byL + box.byU); b1.byU = mid; b2.byL = mid; }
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
        Box4D ex = stack[top - 1];
        printf("  Sample remaining box: a=[%.4f,%.4f] bx=[%.4f,%.4f] by=[%.4f,%.4f] s=[%.4f,%.4f]\n",
               ex.aL, ex.aU, ex.bxL, ex.bxU, ex.byL, ex.byU, ex.sL, ex.sU);
    }
    fflush(stdout);
    free(stack);
}

int main(void) {
    fesetround(FE_UPWARD); /* Hardware IEEE-754 directed rounding (+inf) active for ENTIRE program! */

    /* Benchmark 1: Same macroscopic bulk box that took 38.6s in Python mpmath.iv! */
    run_bnb("1. Bulk Core", 5000.0, (Box4D){1.05, 1.35, -0.2, 0.1, 0.3, 0.5, 0.5, 0.85}, 20000);

    /* Benchmark 2: Same high-s box (s up to 0.98) that took 87.4s in Python mpmath.iv! */
    run_bnb("2. High-s Bulk (s<=0.98)", 5000.0, (Box4D){1.05, 1.35, -0.2, 0.1, 0.3, 0.5, 0.85, 0.98}, 20000);

    /* Benchmark 3: Same b=-1.000 slice that took 145.4s in Python mpmath.iv! */
    run_bnb("3. Singular b=-1.000 Slice (a in [0.5,3.0])", 10000.0, (Box4D){0.5, 3.0, -1.0, -1.0, 0.0, 0.0, 0.01, 0.99}, 50000);

    /* NEW 4: FAT 4D BOX TOUCHING b=-1.000 (bx in [-1.0, -0.8], by in [0.0, 0.25], a in [1.0, 2.5], s in [0.05, 0.95])! */
    run_bnb("4. FAT 4D BOX TOUCHING b=-1 (ALL eps_b>=0!)", 50000.0, (Box4D){1.0, 2.5, -1.0, -0.8, 0.0, 0.25, 0.05, 0.95}, 100000);

    /* NEW 5: HUGE 4D BULK REGION (a in [0.8, 3.0], bx in [-0.8, 0.8], by in [0.15, 1.0], s in [0.05, 0.98])! */
    run_bnb("5. HUGE 4D BULK REGION", 20000.0, (Box4D){0.8, 3.0, -0.8, 0.8, 0.15, 1.0, 0.05, 0.98}, 200000);

    return 0;
}
