"""
High-precision symbolic and numerical verification for:
Sharp Universal Circumradius Bounds and Positive Critical Couplings
for the Exterior Robin Laplacian in Hyperbolic Space H^d (d >= 2).
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50

print("=" * 72)
print("1. SYMBOLIC VERIFICATION OF ODE, RICCATI, AND CLOSED FORMS")
print("=" * 72)

r = sp.Symbol('r', positive=True)
d_sym = sp.Symbol('d', integer=True, positive=True)

phi3 = r / sp.sinh(r)
ode3 = sp.simplify(sp.diff(phi3, r, 2) + 2 * sp.coth(r) * sp.diff(phi3, r) + phi3)
w3 = sp.simplify(-sp.diff(phi3, r) / phi3)
print(f"d=3: phi_0(r) = {phi3}, ODE residual = {ode3}, w_3(r) = {w3}")
assert ode3 == 0
assert sp.simplify(w3 - (sp.coth(r) - 1/r)) == 0

phi5_raw = -sp.diff(phi3, r) / sp.sinh(r)
phi5_0 = sp.limit(phi5_raw, r, 0)
phi5 = sp.simplify(phi5_raw / phi5_0)
ode5 = sp.simplify(sp.diff(phi5, r, 2) + 4 * sp.coth(r) * sp.diff(phi5, r) + 4 * phi5)
w5 = sp.simplify(-sp.diff(phi5, r) / phi5)
print(f"d=5: phi_0(r) = {phi5}, ODE residual = {ode5}")
assert ode5 == 0

u_fn = sp.Function('u')(r)
v_fn = sp.diff(u_fn, r) / sp.sinh(r)
lhs_v = sp.diff(v_fn, r, 2) + (d_sym + 1) * sp.coth(r) * sp.diff(v_fn, r) + (d_sym + 1)**2 / 4 * v_fn
u_pp = -(d_sym - 1) * sp.coth(r) * sp.diff(u_fn, r) - (d_sym - 1)**2 / 4 * u_fn
u_ppp = sp.diff(u_pp, r).subs(sp.diff(u_fn, r, 2), u_pp)
lhs_v_sub = sp.simplify(lhs_v.subs(sp.diff(u_fn, r, 3), u_ppp).subs(sp.diff(u_fn, r, 2), u_pp))
print(f"General dimension-raising operator residual (d -> d+2): {lhs_v_sub}")
assert lhs_v_sub == 0

a1, a3 = sp.symbols('a1 a3')
w_ser = a1*r + a3*r**3
riccati_ser = sp.series(
    sp.diff(w_ser, r) - (w_ser**2 - (d_sym - 1)*sp.coth(r)*w_ser + (d_sym - 1)**2/4),
    r, 0, 4
).removeO()
sol_a = sp.solve([riccati_ser.coeff(r, 0), riccati_ser.coeff(r, 2)], [a1, a3], dict=True)[0]
print(f"Small-r expansion: a1 = {sp.factor(sol_a[a1])}, a3 = {sp.factor(sol_a[a3])}")

print("\n" + "=" * 72)
print("2. 50-DIGIT MPMATH VERIFICATION OF phi_0(r) AND w_d(r) FOR d = 2, 3, 4, 5")
print("=" * 72)

def phi0_hyp(d, rv):
    rv = mp.mpf(rv)
    s = mp.sinh(rv / 2)
    return mp.hyp2f1(mp.mpf(d - 1) / 2, mp.mpf(d - 1) / 2, mp.mpf(d) / 2, -s * s)

def dphi0_hyp(d, rv):
    rv = mp.mpf(rv)
    a = mp.mpf(d - 1) / 2
    c = mp.mpf(d) / 2
    s = mp.sinh(rv / 2)
    return -(a * a / c) * (mp.sinh(rv) / 2) * mp.hyp2f1(a + 1, a + 1, c + 1, -s * s)

def w_d(d, rv):
    return -dphi0_hyp(d, rv) / phi0_hyp(d, rv)

for d in [2, 3, 4, 5]:
    max_ode_err = mp.mpf(0)
    for rv in [mp.mpf('0.5'), mp.mpf('1.0'), mp.mpf('2.0'), mp.mpf('5.0')]:
        f = lambda x: phi0_hyp(d, x)
        f0 = f(rv)
        f1 = mp.diff(f, rv)
        f2 = mp.diff(f, rv, 2)
        res = abs(f2 + (d - 1) * mp.coth(rv) * f1 + mp.mpf(d - 1)**2 / 4 * f0)
        if res > max_ode_err:
            max_ode_err = res
    assert max_ode_err < mp.mpf('1e-35')
    print(f"d={d}: max ODE residual = {mp.nstr(max_ode_err, 3)}")

for rv in [mp.mpf('0.5'), mp.mpf('1.0'), mp.mpf('2.0'), mp.mpf('5.0'), mp.mpf('10.0')]:
    k = mp.tanh(rv / 2)
    K = mp.ellipk(k * k)
    E = mp.ellipe(k * k)
    w2_ell = (K - E) / (2 * k * K)
    err = abs(w2_ell - w_d(2, rv))
    assert err < mp.mpf('1e-40')

for R in [0.5, 1.0, 2.0, 5.0, 10.0, 20.0]:
    for d in [2, 3, 4, 5]:
        wv = w_d(d, R)
        bv = mp.mpf(d - 1) / 2 * mp.tanh(mp.mpf(R) / 2)
        assert 0 < wv < bv < mp.mpf(d - 1) / 2

R0, r_in, alpha_test = mp.mpf('5.0'), mp.mpf('4.8'), mp.mpf('0.30')
w2_r = w_d(2, r_in)
assert alpha_test < w2_r
main_excess = (alpha_test - w2_r) * phi0_hyp(2, r_in)**2 * 2 * mp.pi * mp.sinh(r_in)
norm_Br = 2 * mp.pi * mp.quad(lambda s: phi0_hyp(2, s)**2 * mp.sinh(s), [0, r_in])
for eps in [mp.mpf('1e-2'), mp.mpf('1e-3'), mp.mpf('1e-4')]:
    delta = mp.sqrt(eps)
    grad_ch = 2 * eps * (phi0_hyp(2, r_in)**2 / (delta**2)) * (mp.cosh(r_in + delta) - mp.cosh(r_in))
    neck_rob = (mp.mpf(2) / 3) * alpha_test * delta * phi0_hyp(2, r_in)**2
    total_excess = main_excess + grad_ch + neck_rob
    rq_upper = mp.mpf('0.25') + total_excess / norm_Br
    assert total_excess < 0
    print(f"eps={mp.nstr(eps, 2)}: lambda_1^0.30 <= {float(rq_upper):.8f} < 0.25")

print("ALL VERIFICATIONS PASSED!")
