"""Deterministic replays of scalar identities and finite split-flag dilations."""
import math
import numpy as np

J = 8 / (3 * math.pi)
K = 1024 / (105 * math.pi)
NODES, WGTS = np.polynomial.legendre.leggauss(120)


def small_x_minus_sin(x):
    if abs(x) >= 0.1:
        return x - math.sin(x)
    return x**3 * (1/6 + x*x*(-1/120 + x*x*(1/5040 - x*x/362880)))


def clipped(a):
    if a <= 0.5:
        return a, a*a, 1.0
    th = math.asin(1/(2*a))
    p = (2*th + math.sin(2*th))/math.pi
    lower_y = J * (-math.expm1(3*math.log1p(-2*math.sin(th/2)**2))) if th < 1 else J*(1-math.cos(th)**3)
    lower_y2 = small_x_minus_sin(4*th)/(2*math.pi)
    return J-lower_y+a*lower_y2, 1-p+a*a*lower_y2, p


def root(gamma):
    lo, hi = 0.5, max(2., 16/gamma)
    for _ in range(70):
        mid = (lo+hi)/2
        b, s, _ = clipped(mid)
        # Stable in the small-gamma end.
        if gamma*(s-b*b) > 1-s:
            hi = mid
        else:
            lo = mid
    a = (lo+hi)/2
    b, s, p = clipped(a)
    assert abs((1+gamma)*s-1-gamma*b*b) <= 3e-12*(1+gamma)
    assert p <= 1.5*gamma*(s-b*b)+3e-12
    assert p < gamma and s-b*b <= 1-J*J+3e-13
    assert .25 < b*b < J*J
    return b*b


def mp_cost(c, s):
    a, b = (1-math.sqrt(c))**2, (1+math.sqrt(c))**2
    lo = max(a, c/s)
    if lo >= b:
        return 0.
    # Substitution x=b-y^2 regularizes the upper endpoint.
    y_hi = math.sqrt(b-lo)
    y = (NODES+1)*y_hi/2
    x = b-y*y
    vals = (np.sqrt(s*x/c)-1)**2 * y * np.sqrt(x-a) / (2*math.pi*x)
    return float((WGTS @ (2*y*vals))*y_hi/2)


def perspective_replay():
    count = 0
    for c in np.geomspace(.04, 30, 41):
        for s in np.linspace(.02, 1.6, 21):
            rhs = (1+c)/2*mp_cost(1, 2*s/(1+c))
            assert mp_cost(c,s) >= rhs - 3e-7
            count += 1
    for u in [1e-3, 1e-4, 1e-5]:
        assert abs(mp_cost(1,.25+u) / (K*u**3.5)-1) < .007
    for g, expected in [(1,.69782344),(4,.63907992),(9,.58883069),(99,.44045613)]:
        assert abs(root(g)-expected) < 2e-7
    return count


def construction_replay():
    rng = np.random.default_rng(20261208)
    count = 0
    for m in range(2, 12):
        for f in [0,1,m//2,m,2*m]:
            for a in [.53,.84,1.3,5.]:
                z = rng.normal(size=(m,m)) + 1j*rng.normal(size=(m,m))
                z /= np.linalg.norm(z, axis=0)
                u,y,vh = np.linalg.svd(z)
                d = np.ones(m)
                if f:
                    d[max(0,m-f):] = np.minimum(a*y[max(0,m-f):],1)
                a_top = (u*d) @ vh
                inds = np.flatnonzero(d < 1)
                flag_rows = np.zeros((f,m),complex)
                comp = np.zeros((m+f,f),complex)
                for out,j in enumerate(inds):
                    ell = math.sqrt(1-d[j]**2)
                    flag_rows[out] = ell*vh[j]
                    comp[:m,out] = ell*u[:,j]
                    comp[m+out,out] = -d[j]
                for out in range(len(inds),f):
                    comp[m+out,out] = 1.
                sig = np.vstack([a_top,flag_rows])
                full = np.hstack([sig,comp])
                assert np.linalg.norm(full.conj().T @ full-np.eye(m+f)) < 1e-11
                assert np.linalg.norm(full @ full.conj().T-np.eye(m+f)) < 1e-11
                assert abs(np.sum(np.abs(flag_rows)**2) - (m-np.sum(d*d))) < 1e-11
                if f:
                    np.testing.assert_allclose(np.sum(np.abs(comp[m:,:])**2)/f,
                                               1-(m-np.sum(d*d))/f,atol=1e-12)
                # Test the exact clipping-distance lower bound.
                ray_inner = np.sum(z.conj()*a_top,axis=0)
                bmat = z*ray_inner
                b = float(np.sum(np.abs(ray_inner)**2))
                t = float(np.sum(d*d)-b)
                for q in [.3,1,1.2,5]:
                    singular = np.linalg.svd(q*bmat,compute_uv=False)
                    assert t+(q-1)**2*b+1e-10 >= sum(np.maximum(singular-1,0)**2)
                    assert abs(np.linalg.norm(a_top-q*bmat)**2-t-(q-1)**2*b) < 1e-10
                count += 1
    return count


if __name__ == "__main__":
    n = perspective_replay()
    vals = [root(float(g)) for g in np.geomspace(1e-3,1e4,71)]
    assert all(x>y for x,y in zip(vals,vals[1:]))
    count = construction_replay()
    print(f"Verified {n} spectral-perspective tests and 3 soft-edge coefficient checks.")
    print("Verified 71 monotone clipping roots and their strict flag-dimension slack.")
    print(f"Verified {count} complex native dilations and {4*count} scaled distance identities.")
    print("These finite checks supplement the analytic proof; they do not estimate a limit.")
