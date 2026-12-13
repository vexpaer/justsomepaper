import sympy as sp
import numpy as np
import mpmath as mp

mp.mp.dps = 50

print("==========================================================")
print("SUITE 1: Exact Symbolic Verification of Step 2 Identity")
print("==========================================================")
for m in [5, 7, 9, 11, 13, 15]:
    k = (m - 1) // 2
    O = list(range(3, m - 1, 2))
    E = list(range(4, m - 2, 2))
    assert len(O) == k - 1 and len(E) == k - 2

    def pair(i, j):
        return (i, j) if i < j else (j, i)

    v = {i: sp.Rational(2) for i in range(m)}
    v[0] = v[1] = sp.Rational(1)
    v[2] = v[m - 1] = sp.Rational(3, 2)
    assert sum(v.values()) == 2 * m - 3

    lhs = {}
    for i in range(m):
        for j in range(i + 1, m):
            val = v[i] * v[j]
            if (j - i) % m == 1 or (i - j) % m == 1:
                val -= (m - 2)
            lhs[(i, j)] = val

    rhs = {(i, j): sp.Rational(0) for i in range(m) for j in range(i + 1, m)}

    def add_term(i, j, coeff):
        if i == j:
            return
        rhs[pair(i, j)] += sp.Rational(coeff)

    def add_tri(p, q, r, coeff):
        add_term(p, r, coeff)
        add_term(r, q, coeff)
        add_term(p, q, -coeff)

    add_term(0, 2, sp.Rational(3, 2))
    add_term(1, 2, sp.Rational(-3, 2))
    add_term(1, m - 1, sp.Rational(3, 2))
    add_term(0, m - 1, sp.Rational(-3, 2))
    add_term(2, m - 1, sp.Rational(9, 4))

    for o in O:
        add_tri(0, 1, o, 2)

    for e in E:
        add_tri(0, m - 1, e, 2)
        add_tri(1, 2, e, 2)

    for a in range(2, m - 1):
        for u in range(2, a):
            if (u - a) % 2 == 0:
                w = 1 if u == 2 else 2
                add_tri(a, a + 1, u, w)
        for u in range(a + 2, m):
            if (u - (a + 1)) % 2 == 0:
                w = 1 if u == m - 1 else 2
                add_tri(a, a + 1, u, w)

    mismatches = [(p, lhs[p], rhs[p]) for p in lhs if lhs[p] != rhs[p]]
    assert len(mismatches) == 0, f"m={m} MISMATCH: {mismatches}"
    print(f"  m={m:2d} (k={k}): ALL {len(lhs):3d} pair coefficients match IDENTICALLY (0 mismatches)!")

print("\n==========================================================")
print("SUITE 2: Exact Symbolic Verification of Lemma A & Lemma B")
print("==========================================================")
a2, b2, am, bm, x, y, s2, sm, Delta = sp.symbols('a2 b2 am bm x y s2 sm Delta', real=True)
exprA = am * b2 - a2 * bm
subA = exprA.subs({a2: b2 - x, bm: am - y})
targetA = am * x + b2 * y - x * y
assert sp.simplify(subA - targetA) == 0
eps = sp.Symbol('eps', nonnegative=True)
subA2 = sp.expand(targetA.subs(b2, am - y + Delta - eps) - (am * (x + y) + y * (Delta - x - y) - y * eps))
assert subA2 == 0
print("  Lemma A identity verified identically: am*b2 - a2*bm = am*(x+y) + y*(Delta-x-y) - y*eps.")

exprB = am * b2 - a2 * bm
subB = sp.simplify(exprB.subs({a2: (s2 - x)/2, b2: (s2 + x)/2, am: (sm + y)/2, bm: (sm - y)/2}))
assert sp.simplify(subB - (s2 * y + sm * x)/2) == 0
print("  Lemma B determinant identity verified: am*b2 - a2*bm = (s2*y + sm*x)/2.")

F_B1 = sp.simplify((sp.Rational(9,8)*(2-y) - sp.Rational(3,2))*1 + (sp.Rational(9,8)*2 - sp.Rational(3,2))*y)
assert sp.simplify(F_B1 - (sp.Rational(3,4) - sp.Rational(3,8)*y)) == 0
print(f"  Case B1 worst corner (s2=2, sm=2-y, x=1): F = {F_B1} >= 3/8 > 0 for y in [0,1].")

margin = 3 * sp.sqrt(2) - sp.Rational(31, 8)
assert margin > 0
print(f"  Case B2 AM-GM margin: 3*sqrt(2) - 31/8 = {float(margin):.12f} > 0.")

for C in [1.0, 1.1, 1.3, 1.5, 1.8, 2.0, 2.5]:
    sO_grid = np.linspace(1.0, 5.0, 50000)
    sE_grid = np.maximum(1.0, 2.0 / sO_grid)
    vals = 2.0 * (sO_grid - 1.0) + np.maximum(0.0, 4.0 * (sE_grid - C))
    exact = max(0.0, 4.0 / C - 2.0)
    assert abs(np.min(vals) - exact) < 1e-4, f"C={C}: {np.min(vals)} vs {exact}"
print("  Subcase B-int exact minimization verified: min = max(0, 4/C - 2) >= max(0, 4/max(s2,sm) - 2).")

print("\n==========================================================")
print("SUITE 3: 50-digit mpmath Upper/Lower Bound Matching")
print("==========================================================")
def omega_rect(a, b, c):
    arr = sorted([a, b, c], reverse=True)
    a, b, c = arr
    num = max(mp.mpf(0), (a + b) * c - a * b)
    return a + b + (num**2) / (4 * a * b * c)

for m in [5, 7, 9, 11, 13, 15, 101]:
    upper = mp.mpf((2*m - 3)**2) / mp.mpf(4*(m - 2))
    lower = omega_rect(mp.mpf(m - 2), mp.mpf(1), mp.mpf(1))
    diff = abs(upper - lower)
    assert diff < mp.mpf('1e-48'), f"m={m}: diff={diff}"
    print(f"  C_{m:3d}: upper = lower = {mp.nstr(upper, 18)} = {m-1} + 1/{4*(m-2)} (50-digit diff = {mp.nstr(diff, 3)})")

print("\n==========================================================")
print("SUITE 4: Adversarial Numerical Stress Tests")
print("==========================================================")
def eval_Tm(D, m):
    edges = [D[i, (i+1)%m] for i in range(m)]
    e0_idx = int(np.argmin(edges))
    perm = [(e0_idx + i) % m for i in range(m)]
    Dp = D[np.ix_(perm, perm)]
    v = np.full(m, 2.0); v[0]=v[1]=1.0; v[2]=v[m-1]=1.5
    return 0.5 * v @ Dp @ v - (m - 2) * sum(Dp[i, (i+1)%m] for i in range(m))

for m in [5, 7, 9, 11]:
    min_t = 1e9
    for mask in range(1, 1 << (m - 1)):
        x = np.array([(mask >> i) & 1 for i in range(m)], dtype=float)
        D = np.abs(x[:, None] - x[None, :])
        min_t = min(min_t, eval_Tm(D, m))
    assert min_t >= -1e-12
    print(f"  All 2^{m-1}-1 cuts (m={m:2d}): min T_m = {min_t:.6f} (exact tightness = 0.0)")

rng = np.random.default_rng(2026)
for m in [5, 7, 9, 11, 13]:
    min_euc = 1e9
    for _ in range(500):
        d = rng.choice([1, 2, 3, 5])
        pts = rng.normal(size=(m, d))
        D = np.linalg.norm(pts[:,None,:] - pts[None,:,:], axis=-1)
        min_euc = min(min_euc, eval_Tm(D, m))
    min_hyp = 1e9
    for _ in range(300):
        r = rng.uniform(0, 0.92, size=m)
        th = rng.uniform(0, 2*np.pi, size=m)
        z = r * np.exp(1j * th)
        num = 2.0 * np.abs(z[:,None] - z[None,:])**2
        den = (1.0 - np.abs(z[:,None])**2) * (1.0 - np.abs(z[None,:])**2)
        D = np.arccosh(1.0 + num / den)
        np.fill_diagonal(D, 0.0)
        min_hyp = min(min_hyp, eval_Tm(D, m))
    min_star = min(
        eval_Tm(np.linalg.norm(
            np.array([[np.cos(2*np.pi*q*i/m), np.sin(2*np.pi*q*i/m)] for i in range(m)])[:,None,:] -
            np.array([[np.cos(2*np.pi*q*i/m), np.sin(2*np.pi*q*i/m)] for i in range(m)])[None,:,:], axis=-1), m)
        for q in range(1, m//2 + 1)
    )
    assert min_euc >= -1e-10 and min_hyp >= -1e-10 and min_star >= -1e-10
    print(f"  m={m:2d}: min Euclidean={min_euc:.6f}, min H^2={min_hyp:.6f}, min Star={min_star:.6f}")

print("\nALL 4 VERIFICATION SUITES PASSED!")
