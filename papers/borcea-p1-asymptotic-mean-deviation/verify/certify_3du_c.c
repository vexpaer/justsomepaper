#define NO_3DE_MAIN
#include "certify_3de_c.c"

/* =========================================================================
 * AXIS-ALIGNED 3D (r1, eps_b, u_s = r1*s) CERTIFIER FOR r1 in [4.0, 40.0]!
 * Eliminates ALL diagonal splitting along the curve r1*s = 1!
 * Note: Theorem 41 becomes r1 * (u_s - 1 + 0.5*eps_b) — ZERO cancellation!
 *       s_max = (r1 + 2)/r1^2 => u_s <= 1 + 2/r1!
 *       Theorem 46A: s >= 1/r1^2 - (16/(19*r1^3))*(eb + 3/8) => u_s >= 1/r1 - (16/(19*r1^2))*(eb + 3/8)!
 * ========================================================================= */

typedef struct { double rlo, rhi, elo, ehi, ulo, uhi; } Box3DU;

static int certify_3du_box(double N0, Box3DU b) {
    iv r1 = {b.rlo, b.rhi};
    iv eb = {b.elo, b.ehi};
    iv us = {b.ulo, b.uhi};
    /* Exact u_s upper bound: u_s = r1*s <= 1 + 2/r1 <= 1 + 2/r1.lo */
    iv us_max = iv_add(iv_pt(1.0), iv_div(iv_pt(2.0), iv_pt(r1.lo)));
    if (us.lo > us_max.hi) return 1;
    /* Exact s = u_s / r1 */
    iv s = iv_div(us, r1);
    if (s.lo > 1.0) return 1;
    if (s.hi > 1.0) s.hi = 1.0;

    /* Fast Theorem 41 in (r1, eb, u_s) coordinates with ZERO r1-cancellation:
     * Re(c*mu) >= r1 * (u_s - 1 + 0.5*eb)! */
    iv t41_u = iv_mul(r1, iv_add(iv_sub(us, iv_pt(1.0)), iv_mul(iv_pt(0.5), eb)));
    if (t41_u.lo > 1e-6) {
        iv alpha = iv_add(iv_sub(r1, iv_pt(1.0)), eb);
        iv one_m_eb = iv_sub(iv_pt(1.0), eb);
        double rho_lo = (one_m_eb.lo > 0.0) ? one_m_eb.lo : ((one_m_eb.hi < 0.0) ? -one_m_eb.hi : 0.0);
        iv rho = {fmin(1.0, rho_lo), 1.0};
        if (path1_check_g1_alpha(N0 - 1.0, r1, s, rho, t41_u.lo, 0.0, 0.0, alpha.hi)) return 1;
    }
    return certify_3de_box(N0, (Box3DE){b.rlo, b.rhi, b.elo, b.ehi, s.lo, s.hi});
}

static int run_3du_bnb(const char *label, double N0, Box3DU init, int max_boxes) {
    Box3DU *st = (Box3DU *)malloc((size_t)(max_boxes + 16) * sizeof(Box3DU));
    int top = 0, cert = 0;
    st[top++] = init;
    clock_t t0 = clock();
    while (top > 0 && cert + top < max_boxes) {
        Box3DU b = st[--top];
        if (certify_3du_box(N0, b)) { cert++; continue; }
        double wr = (b.rhi - b.rlo) / fmax(1.0, b.rlo);
        double we = (b.ehi - b.elo) / fmax(1e-3, b.ehi);
        double wu = (b.uhi - b.ulo) / fmax(1e-3, fabs(b.uhi - 1.0) + 0.02);
        if (wr >= we && wr >= wu) {
            double m = 0.5 * (b.rlo + b.rhi);
            st[top++] = (Box3DU){b.rlo, m, b.elo, b.ehi, b.ulo, b.uhi};
            st[top++] = (Box3DU){m, b.rhi, b.elo, b.ehi, b.ulo, b.uhi};
        } else if (we >= wu) {
            double m = 0.5 * (b.elo + b.ehi);
            st[top++] = (Box3DU){b.rlo, b.rhi, b.elo, m, b.ulo, b.uhi};
            st[top++] = (Box3DU){b.rlo, b.rhi, m, b.ehi, b.ulo, b.uhi};
        } else {
            double m = 0.5 * (b.ulo + b.uhi);
            st[top++] = (Box3DU){b.rlo, b.rhi, b.elo, b.ehi, b.ulo, m};
            st[top++] = (Box3DU){b.rlo, b.rhi, b.elo, b.ehi, m, b.uhi};
        }
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (top == 0) {
        printf("[%s] COMPLETE | boxes=%d, remaining=0, time=%.3fs\n", label, cert, dt);
    } else {
        Box3DU s0 = st[top - 1];
        printf("[%s] INCOMPLETE | boxes=%d, remaining=%d, time=%.3fs | sample: r1=[%.4f,%.4f] eb=[%.4f,%.4f] us=[%.5f,%.5f]\n",
               label, cert, top, dt, s0.rlo, s0.rhi, s0.elo, s0.ehi, s0.ulo, s0.uhi);
    }
    fflush(stdout);
    free(st);
    return top == 0 ? 0 : 1;
}

int main(int argc, char **argv) {
    fesetround(FE_UPWARD);
    double N0 = (argc >= 4) ? atof(argv[3]) : 50000000.0;
    double rlo = (argc >= 3) ? atof(argv[1]) : 4.0;
    double rhi = (argc >= 3) ? atof(argv[2]) : 10.0;
    int mb = (argc >= 5) ? atoi(argv[4]) : 80000;
    double ulo = rlo / ((rhi + 1.0) * (rhi + 1.0)) * 0.9;
    double uhi = 1.0 + 2.0 / rlo + 0.01;
    char lbl[64];
    snprintf(lbl, sizeof(lbl), "3DU r1=[%.1f,%.1f] N0=%.0e", rlo, rhi, N0);
    return run_3du_bnb(lbl, N0, (Box3DU){rlo, rhi, 0.0, 2.0, ulo, uhi}, mb);
}
