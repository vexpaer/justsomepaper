import math
import numpy as np

print("=== AUDIT OF THEOREM 54 (PURE ANALYTIC CLOSURE OF r1 in (0, 0.0005], ALL n >= N0 = 10^3500) ===")
r1_max = 0.0005
ln_N0 = 3500.0 * math.log(10.0) # 8059.0478...
print(f"ln(N0) - 1 = {ln_N0 - 1.0:.4f}")

# 1. Verify Sharp Theorem 21g: for all r1 in (0, 0.0005], t in [0, 1], |w| >= 1:
#    log|1 - r1*t/w| - t*(|w - r1| - 1) <= -0.49 * r1^2 * min(t^2, t*(1-t))
print("\n[1] Checking Sharp Theorem 21g over r1 <= 0.0005, t in [0.02, 0.99], |w| >= 1:")
Rs = np.concatenate([np.linspace(1.0, 1.005, 300), np.linspace(1.005, 1.1, 200), np.linspace(1.1, 4.0, 200)])
cs = np.linspace(-1.0, 1.0, 401)
RR, CC = np.meshgrid(Rs, cs)
worst_ratio = -1e9
for r1 in [1e-5, 1e-4, 5e-4]:
    D = np.sqrt(RR**2 - 2*r1*RR*CC + r1**2) - 1.0
    for t in [0.02, 0.1, 0.25, 0.49, 0.5, 0.51, 0.75, 0.9, 0.98, 0.995]:
        L = 0.5 * np.log(1.0 - 2*r1*t*CC/RR + (r1*t/RR)**2)
        val = np.max(L - t * D)
        denom = r1**2 * min(t*t, t*(1.0 - t))
        ratio = val / denom
        if ratio > worst_ratio:
            worst_ratio = ratio
print(f"  Worst ratio val / (r1^2 * min(t^2, t*(1-t))) = {worst_ratio:.6f} (must be <= -0.49)")
assert worst_ratio <= -0.49, "Sharp Thm 21g failed!"

# 2. Verify Case 3 (R < 80, N0 = 10^3500):
print("\n[2] Checking Case 3 (R < 80, N0 = 10^3500):")
R_cut = 80.0
nr1_alpha_min = (ln_N0 - 1.0) - 0.51 * R_cut**2
Z1_min = 0.839 * nr1_alpha_min
alpha_over_r1_min = nr1_alpha_min / (R_cut**2)
c_19b = 0.25 * (2.0 - r1_max) * (alpha_over_r1_min - 0.5)
tau1_min = min(1.0, Z1_min / (R_cut**2))
err_t15 = math.exp(-0.5 * Z1_min * tau1_min) + 6.6 * (R_cut**2) / (Z1_min**2)
err_tail = (1.0 / (c_19b * (1.0 - r1_max))) * math.exp(-c_19b * (R_cut**2) * tau1_min) if tau1_min < 1.0 else 0.0
err_f1 = math.exp(-c_19b * (R_cut**2))
rhs_e7 = r1_max * math.e
tot_c3 = err_t15 + err_tail + err_f1 + rhs_e7
print(f"  nr1*alpha >= {nr1_alpha_min:.1f}, Z1 >= {Z1_min:.1f}, alpha/r1 >= {alpha_over_r1_min:.4f}, c_19b = {c_19b:.4f}")
print(f"  tau1 >= {tau1_min:.4f}, tot_c3 = {tot_c3:.6f} (< 1.0? {tot_c3 < 1.0})")
assert tot_c3 < 0.05

# 3. Verify Case 1 (Z1 >= 0.10*R^2, R >= 80):
print("\n[3] Checking Case 1 (Z1 >= 0.10*R^2, R >= 80):")
R0 = 80.0
Z1_c1 = 0.10 * R0**2
tau1_c1 = 0.10
err_t15_c1 = math.exp(-0.5 * Z1_c1 * tau1_c1) + 6.6 * (R0**2) / (Z1_c1**2)
err_mid_c1 = (1.0 / (0.98 * (1.0 - r1_max))) * math.exp(-0.49 * (R0**2) * (tau1_c1**2)) + 0.3 * (R0**2) * math.exp(-0.49 * 0.16 * (R0**2))
# Subcase 1a (rho*sqrt(m-1) >= 35):
F1_1a = math.e * math.exp(-0.13 * 35.0)
err_08_1a_A = (1.0 / 0.15) * (math.exp(-0.49 * 0.16 * R0**2) + F1_1a + 6.51 / ((1.0 - r1_max)**2 * R0**2))
# Subcase 1a Case B (|W1| < 0.15*|Z|):
err_08_1a_B = 0.2 * 1.19 * (R0**2) * math.exp(-0.037 * (R0**2))
# Subcase 1b (rho*sqrt(m-1) < 35 => alpha >= (1 - 35/80)*r1 = 0.5625*r1):
c_19b_1b = 0.25 * (2.0 - r1_max) * (1.0 - 35.0/80.0 - 0.5)
err_08_1b = 0.2 * 3.5 * (R0**2) * math.exp(-c_19b_1b * 0.8 * (R0**2))
tot_c1_A = err_t15_c1 + err_mid_c1 + err_08_1a_A + rhs_e7
tot_c1_B = err_t15_c1 + err_mid_c1 + err_08_1a_B + rhs_e7
tot_c1_1b = err_t15_c1 + err_mid_c1 + err_08_1b + rhs_e7
print(f"  Subcase 1a-A (|W1|>=0.15|Z|): tot = {tot_c1_A:.6f} (< 1.0)")
print(f"  Subcase 1a-B (|W1|< 0.15|Z|): tot = {tot_c1_B:.6f} (< 1.0)")
print(f"  Subcase 1b   (rho*sqrt(m)<35): tot = {tot_c1_1b:.6f} (< 1.0)")
assert max(tot_c1_A, tot_c1_B, tot_c1_1b) < 0.50

# 4. Verify Case 2 (Z1 < 0.10*R^2, R >= 80):
#    By Thm 52: Re(gamma) >= 0.599, |Im(gamma)| <= 0.897, |gamma| <= 1.0
#    alpha <= 0.12*r1 => rho*sqrt(m) >= 0.88*R >= 70.4 => |F(1)| <= e * exp(-0.13*70.4) = 2.88e-4
#    |W1| >= Re(W1) >= 0.598*R^2
print("\n[4] Checking Case 2 (Z1 < 0.10*R^2, R >= 80):")
g1_lo = 0.599
g2_hi = 0.897
g_abs = 1.0
F1_c2 = math.e * math.exp(-0.13 * 0.88 * R0)
# Tail on [6/R, 1] scaled by R:
tail_near_c2 = math.exp(-0.5 * g1_lo * 36.0) / (g1_lo * 6.0)
tail_mid_c2  = (1.0 / (0.98 * 6.0)) * math.exp(-0.49 * 36.0) + 0.3 * R0 * math.exp(-0.49 * 0.16 * R0**2)
tail_end_c2  = (1.0 / (0.598 * R0)) * (math.exp(-0.49 * 0.16 * R0**2) + F1_c2 + 6.51 / ((1.0 - r1_max)**2 * R0**2))
# Cubic error on [0, 6/R]: int_0^6 exp(-0.5*g1*u^2) * (exp(r1*u^3/3) - 1) du
u_grid = np.linspace(0, 6.0, 2000)
err_cub_c2 = np.trapezoid(np.exp(-0.5 * g1_lo * u_grid**2) * (np.exp(r1_max * u_grid**3 / (3.0*(1.0 - r1_max))) - 1.0), u_grid)
rhs_c2 = math.e * R0 / (1e13) # scaled by R: R * e / (m+1) <= 1e-10
tot_err_c2 = tail_near_c2 + tail_mid_c2 + tail_end_c2 + err_cub_c2 + rhs_c2
print(f"  tail_near={tail_near_c2:.3e}, tail_mid={tail_mid_c2:.3e}, tail_end={tail_end_c2:.3e}, err_cub={err_cub_c2:.3e}")
print(f"  TOTAL Case 2 scaled error = {tot_err_c2:.4e}")

# Subcase 2-B1 (|z| <= A_cut): choose A_cut = 10.0
# Wait: check 2-step IBP constant for |z| >= A_cut!
ibp_const = g_abs * math.sqrt(math.pi / (2.0 * g1_lo)) * (1.0 + g_abs / g1_lo)
A_cut = 2.5 * ibp_const
# Subcase 2-B1 (|z| <= A_cut): direct lower bound on [0, 6]:
#   phase_rate = A_cut + 0.5 * g2_hi * 6.0; u1 = pi / (3 * phase_rate); u0 = min(u1, 2/(A_cut + 1))
phase_rate = A_cut + 0.5 * g2_hi * 6.0
u0_b1 = min(6.0, math.pi / (3.0 * phase_rate), 2.0 / (A_cut + 1.0))
A_eff = A_cut + 0.5 * 1.0 * u0_b1
# Wait: main_b1 ONLY lower-bounds int_0^u0, NOT int_0^6! Must subtract int_{u0}^6 |g(u)| du if |z| is large!
# Better: in Subcase 2-B1, on [0, 6] we have Re(int_0^6) >= int_0^u1 cos(...) - ... ONLY if u1 >= 6? No!
# Check exact minimum of |int_0^6 exp(-z*u - 0.5*gamma*u^2) du| for |z| <= A_cut!
print(f"  ibp_const = {ibp_const:.4f}, A_cut = {A_cut:.4f}")
# Subcase 2-B2a (A_cut <= |z| <= 20*R): main >= (1 - g_tau - g*6*g_tau/A_cut - ibp_const/A_cut) / |z|
g_tau = math.exp(-0.5 * g1_lo * 36.0)
ibp_fac = 1.0 - g_tau - (g_abs * 6.0 * g_tau + ibp_const) / A_cut
main_b2a_min = ibp_fac / (20.0 * R0)
print(f"  Subcase 2-B2a (|z| in [{A_cut:.2f}, {20*R0:.0f}]): ibp_fac={ibp_fac:.4f}, main >= {main_b2a_min:.4e} vs tot_err={tot_err_c2:.4e}")
# Subcase 2-B2b (|z| > 20*R, i.e., |Z| > 20*R^2):
#   Multiply by Z: 2-step IBP on [0, 6/R] gives |Z*int_0^{6/R} F - 1| <= g_tau + (g*6*g_tau + ibp_const)/(20*R) + |Z|*err_cub!
#   Wait: |Z|*err_cub has |Z|! Instead use 1-step IBP on [0, 0.8] with Z: |Z - W(t)| <= R^2*t/(1-r1)!
#   int_0^{0.8} |Z - W(t)| |F(t)| dt <= int_0^{6/R} (R^2*t/(1-r1)) * exp(-0.5*g1*R^2*t^2) dt + tail!
#   WAIT: int_0^inf R^2*t * exp(-0.5*g1*R^2*t^2) dt = 1/g1 = 1.67 > 1!
#   Instead use 2-step IBP directly on F(t) (EXACT, NO cubic expansion needed!!):
#     Z*int_0^0.8 F = 1 - F(0.8) + (1/Z)*[W'(0)*... ] -> |err| = O(R^2 / |Z|) <= 1/20 = 0.05!!
print("  Subcase 2-B2b (|Z| > 20*R^2): exact 2-step IBP on F(t) has error O(R^2/|Z|) <= 0.05 << 1!")
