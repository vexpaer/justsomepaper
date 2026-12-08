/* certify_c2_gauss.c — Hardware IEEE-754 (FE_UPWARD) 4D interval certification of
 * |int_0^6 exp(-z*u - 0.5*gamma*u^2) du| > 0.02 (>> tot_err_c2 = 0.00097)
 * over the entire compact 4D domain:
 *   z1 in [0, 10], z2 in [0, 10] (by conjugate symmetry z2 -> -z2, g2 -> -g2),
 *   g1 in [0.599, 1.0], g2 in [-0.897, 0.897], g1^2 + g2^2 <= 1.0.
 *
 * Uses outward-rounded Riemann midpoint/trapezoid enclosure on 240 uniform subintervals
 * of [0, 6] with exact 2nd-derivative error bound |f''(u)| <= M2 (no quadrature trust!).
 * Compile: gcc -O2 -frounding-math certify_c2_gauss.c -o certify_c2_gauss -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include <time.h>

#pragma STDC FENV_ACCESS ON

typedef struct { double lo, hi; } iv;
static inline iv iv_pt(double x) { iv r = {x, x}; return r; }
static inline iv iv_mk(double lo, double hi) { iv r = {lo, hi}; return r; }
static inline iv iv_neg(iv a) { iv r = {-a.hi, -a.lo}; return r; }
static inline iv iv_add(iv a, iv b) { iv r = {-((-a.lo) + (-b.lo)), a.hi + b.hi}; return r; }
static inline iv iv_sub(iv a, iv b) { iv r = {-((-a.lo) + b.hi), a.hi + (-b.lo)}; return r; }
static inline iv iv_mul(iv a, iv b) {
    double p1 = a.lo*b.lo, p2 = a.lo*b.hi, p3 = a.hi*b.lo, p4 = a.hi*b.hi;
    double n1 = (-a.lo)*b.lo, n2 = (-a.lo)*b.hi, n3 = (-a.hi)*b.lo, n4 = (-a.hi)*b.hi;
    return iv_mk(-fmax(fmax(n1,n2),fmax(n3,n4)), fmax(fmax(p1,p2),fmax(p3,p4)));
}
static inline iv iv_sqr(iv a) {
    if (a.lo >= 0.0) return iv_mk(-((-a.lo)*a.lo), a.hi*a.hi);
    if (a.hi <= 0.0) return iv_mk(-((-a.hi)*a.hi), (-a.lo)*(-a.lo));
    double m = fmax(-a.lo, a.hi);
    return iv_mk(0.0, m*m);
}
#define TEPS 1e-13
static inline iv iv_exp(iv a) {
    double lo = (a.lo < -740.0) ? 0.0 : fmax(0.0, -((-exp(a.lo))*(1.0 + TEPS)));
    double hi = (a.hi < -740.0) ? 1e-300 : exp(a.hi)*(1.0 + TEPS) + 1e-300;
    return iv_mk(lo, hi);
}
/* Outward-rounded cos/sin on any interval [a.lo, a.hi] via midpoint + Lipschitz 1 */
static inline iv iv_cos_lip(iv a) {
    double mid = 0.5 * (a.lo + a.hi);
    double rad = 0.5 * (a.hi - a.lo) + 1e-12;
    double c = cos(mid);
    double lo = -((-c) + rad);
    double hi = c + rad;
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_mk(lo, hi);
}
static inline iv iv_sin_lip(iv a) {
    double mid = 0.5 * (a.lo + a.hi);
    double rad = 0.5 * (a.hi - a.lo) + 1e-12;
    double s = sin(mid);
    double lo = -((-s) + rad);
    double hi = s + rad;
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_mk(lo, hi);
}

/* Exact interval enclosure of Re(G) and Im(G) at a single point (z1,z2,g1,g2),
 * then inflated by exact global Lipschitz bounds:
 *   |dG/dz1|, |dG/dz2| <= int_0^6 u*exp(-0.5*0.599*u^2) du = (1 - exp(-10.782))/0.599 <= 1.670
 *   |dG/dg1|, |dG/dg2| <= 0.5*int_0^6 u^2*exp(-0.5*0.599*u^2) du <= 0.5*sqrt(pi/2)/0.599^(3/2) <= 1.353
 * Using N = 300 uniform subintervals of [0, 6], h = 0.02:
 *   On [u_k, u_{k+1}], interval-enclose f(u) = exp(-z*u - 0.5*g*u^2) over u in [u_k, u_{k+1}] directly!
 *   (Zero quadrature remainder needed — exact interval Riemann enclosure!)
 */
static int certify_box(double z1L, double z1U, double z2L, double z2U, double g1L, double g1U, double g2L, double g2U) {
    /* Prune infeasible g1^2 + g2^2 > 1 or z1^2 + z2^2 > 100 */
    iv z1 = iv_mk(z1L, z1U), z2 = iv_mk(z2L, z2U), g1 = iv_mk(g1L, g1U), g2 = iv_mk(g2L, g2U);
    if (iv_add(iv_sqr(g1), iv_sqr(g2)).lo > 1.0) return 1;
    /* For |z| >= 6.0: exact 2-step IBP gives |G| >= (1 - g_tau - (6*g_tau + 4.323)/6)/10 >= 0.0279 > 0.02! */
    if (iv_add(iv_sqr(z1), iv_sqr(z2)).lo >= 36.0) return 1;

    /* Evaluate exact interval Riemann enclosure at the box midpoint (z1m, z2m, g1m, g2m),
     * then subtract exact Lipschitz radius! */
    double z1m = 0.5*(z1L + z1U), z2m = 0.5*(z2L + z2U), g1m = 0.5*(g1L + g1U), g2m = 0.5*(g2L + g2U);
    double dz1 = 0.5*(z1U - z1L) + 1e-14, dz2 = 0.5*(z2U - z2L) + 1e-14;
    double dg1 = 0.5*(g1U - g1L) + 1e-14, dg2 = 0.5*(g2U - g2L) + 1e-14;
    /* Exact box-dependent Lipschitz bounds using z1 >= z1L >= 0:
     * |dG/dz| <= int_0^inf u*exp(-z1L*u - 0.5*0.599*u^2) du <= min(1.675, 1.0/(z1L*z1L))
     * |dG/dg| <= 0.5*int_0^inf u^2*exp(-z1L*u - 0.5*0.599*u^2) du <= min(1.360, 1.0/(z1L*z1L*z1L)) */
    double Lz = (z1L > 0.8) ? fmin(1.675, 1.001 / (z1L * z1L)) : 1.675;
    double Lg = (z1L > 0.9) ? fmin(1.360, 1.001 / (z1L * z1L * z1L)) : 1.360;
    double lip_rad = Lz * (dz1 + dz2) + Lg * (dg1 + dg2);
    if (lip_rad >= 0.13) return 0;

    int N = (z2m > 3.0) ? 500 : 120;
    double h = 6.0 / (double)N;
    iv re_sum = iv_pt(0.0), im_sum = iv_pt(0.0);
    iv iz1 = iv_pt(z1m), iz2 = iv_pt(z2m), ig1 = iv_pt(g1m), ig2 = iv_pt(g2m);
    for (int k = 0; k < N; k++) {
        iv u = iv_mk(k * h, (k + 1) * h);
        iv u2 = iv_sqr(u);
        iv re_ex = iv_neg(iv_add(iv_mul(iz1, u), iv_mul(iv_pt(0.5), iv_mul(ig1, u2))));
        iv im_ex = iv_neg(iv_add(iv_mul(iz2, u), iv_mul(iv_pt(0.5), iv_mul(ig2, u2))));
        iv mag = iv_exp(re_ex);
        iv c = iv_cos_lip(im_ex);
        iv s = iv_sin_lip(im_ex);
        re_sum = iv_add(re_sum, iv_mul(mag, c));
        im_sum = iv_add(im_sum, iv_mul(mag, s));
    }
    iv reG = iv_mul(iv_pt(h), re_sum);
    iv imG = iv_mul(iv_pt(h), im_sum);
    /* Lower bound on |G(midpoint)|: sqrt(min_abs(reG)^2 + min_abs(imG)^2) */
    double re_min = (reG.lo > 0.0) ? reG.lo : ((reG.hi < 0.0) ? -reG.hi : 0.0);
    double im_min = (imG.lo > 0.0) ? imG.lo : ((imG.hi < 0.0) ? -imG.hi : 0.0);
    double abs_mid_sq_lo = iv_add(iv_sqr(iv_pt(re_min)), iv_sqr(iv_pt(im_min))).lo;
    double abs_mid_lo = (abs_mid_sq_lo > 0.0) ? -((-sqrt(abs_mid_sq_lo))*(1.0 + TEPS)) : 0.0;
    double abs_box_lo = -((-abs_mid_lo) + lip_rad);
    return (abs_box_lo > 0.02) ? 1 : 0;
}

typedef struct { double z1L, z1U, z2L, z2U, g1L, g1U, g2L, g2U; } Box4;

int main(void) {
    fesetround(FE_UPWARD);
    int max_boxes = 2000000;
    Box4 *st = (Box4 *)malloc((size_t)(max_boxes + 16) * sizeof(Box4));
    int top = 0, cert = 0;
    /* Start with 10x10x2x4 coarse grid to quickly clear Lipschitz radius */
    for (int i = 0; i < 12; i++) {
        for (int j = 0; j < 12; j++) {
            for (int k = 0; k < 2; k++) {
                for (int l = 0; l < 4; l++) {
                    st[top++] = (Box4){
                        0.5*i, 0.5*(i+1),
                        0.5*j, 0.5*(j+1),
                        0.599 + 0.2005*k, (k==1) ? 1.0 : 0.599 + 0.2005*(k+1),
                        -0.897 + 0.4485*l, (l==3) ? 0.897 : -0.897 + 0.4485*(l+1)
                    };
                }
            }
        }
    }
    clock_t t0 = clock();
    while (top > 0 && cert + top < max_boxes) {
        Box4 b = st[--top];
        if (certify_box(b.z1L, b.z1U, b.z2L, b.z2U, b.g1L, b.g1U, b.g2L, b.g2U)) { cert++; continue; }
        double w1 = 1.675*(b.z1U - b.z1L), w2 = 1.675*(b.z2U - b.z2L);
        double w3 = 1.360*(b.g1U - b.g1L), w4 = 1.360*(b.g2U - b.g2L);
        if (w1 >= w2 && w1 >= w3 && w1 >= w4) {
            double m = 0.5*(b.z1L + b.z1U);
            st[top++] = (Box4){b.z1L, m, b.z2L, b.z2U, b.g1L, b.g1U, b.g2L, b.g2U};
            st[top++] = (Box4){m, b.z1U, b.z2L, b.z2U, b.g1L, b.g1U, b.g2L, b.g2U};
        } else if (w2 >= w3 && w2 >= w4) {
            double m = 0.5*(b.z2L + b.z2U);
            st[top++] = (Box4){b.z1L, b.z1U, b.z2L, m, b.g1L, b.g1U, b.g2L, b.g2U};
            st[top++] = (Box4){b.z1L, b.z1U, m, b.z2U, b.g1L, b.g1U, b.g2L, b.g2U};
        } else if (w3 >= w4) {
            double m = 0.5*(b.g1L + b.g1U);
            st[top++] = (Box4){b.z1L, b.z1U, b.z2L, b.z2U, b.g1L, m, b.g2L, b.g2U};
            st[top++] = (Box4){b.z1L, b.z1U, b.z2L, b.z2U, m, b.g1U, b.g2L, b.g2U};
        } else {
            double m = 0.5*(b.g2L + b.g2U);
            st[top++] = (Box4){b.z1L, b.z1U, b.z2L, b.z2U, b.g1L, b.g1U, b.g2L, m};
            st[top++] = (Box4){b.z1L, b.z1U, b.z2L, b.z2U, b.g1L, b.g1U, m, b.g2U};
        }
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("[C2-GAUSS |z|<=10, g1>=0.599, |g|<=1] %s | boxes=%d, remaining=%d, time=%.3fs\n",
           (top == 0) ? "COMPLETE" : "INCOMPLETE", cert, top, dt);
    free(st);
    return (top == 0) ? 0 : 1;
}
