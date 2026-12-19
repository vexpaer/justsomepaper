"""Independent algebra and numerical probes for the equal-direction median regimes.

The analytic optimization in paper.tex proves the theorem. These probes
do not determine the size of the small-atom neighborhood.
"""
import itertools
import math
from fractions import Fraction as F

def verify_algebra():
    from sympy import Matrix, Rational, diff, expand, simplify, sqrt, symbols
    h = symbols("h")
    e1, e2 = symbols("e1 e2")
    e = [e1, e2, -e1-e2]
    r = [Rational(1, 3) - Rational(2, 9)*x*h for x in e]
    q = [expand(r[i]**2 + r[j]**2 + (1-2*h*e[3-i-j])*r[i]*r[j])
         for i, j in itertools.combinations(range(3), 2)]
    assert all(p.coeff(h, 1) == 0 for p in q)
    a = simplify(sqrt(3)*sum(p.coeff(h, 2) for p in q)/2)
    b = simplify(sqrt(3)*sum(p.coeff(h, 3) for p in q)/2)
    assert simplify(a + sqrt(3)*sum(x*x for x in e)/27) == 0
    assert simplify(b + 4*sqrt(3)*e[0]*e[1]*e[2]/27) == 0
    z = symbols("z")
    expr = (3-z)*sqrt(3-2*z-z*z)/(3-2*z)
    assert simplify(diff(expr, z, 2).subs(z, 0)/2 + sqrt(3)/9) == 0
    assert simplify(diff(expr, z, 3).subs(z, 0)/6 + 2*sqrt(3)/27) == 0
    for j in range(10001):
        t = F(j, 10000)
        S = 2*t*t+2*t-1
        qm = 1+(S-1)**2/2
        qt = (2*t*t-1)**2+2*t*t
        assert qm-qt == 2*(1-t)**3*(1+t) >= 0
    print("Five symbolic identities and 10,001 exact Gram endpoint checks")

def gram(t, lam):
    ux, uy = math.cos(t), math.sin(t)
    vx, vy = lam-ux, -uy
    v = math.hypot(vx, vy)
    if v > 2+1e-12 or v < 1e-14:
        return None
    k = math.sqrt(max(0, 1-v*v/4))
    hx, hy = -vy*k/v, vx*k/v
    a, b = (vx/2+hx, vy/2+hy), (vx/2-hx, vy/2-hy)
    return [a[0]*b[0]+a[1]*b[1], a[0]*ux+a[1]*uy, b[0]*ux+b[1]*uy]

def perimeter(r, g):
    return sum(math.sqrt(max(0, r[i]**2+r[j]**2-2*c*r[i]*r[j]))
               for (i, j), c in zip(itertools.combinations(range(3), 2), g))

def optimize_radii(g):
    best = math.inf
    for seed in [[1/3]*3, [.499, .499, .002]]:
        r, step = seed[:], .2
        while step > 1e-7:
            for _ in range(30):
                now, moved = perimeter(r, g), False
                for i, j in itertools.permutations(range(3), 2):
                    if r[i] >= step:
                        t = r[:]
                        t[i] -= step
                        t[j] += step
                        v = perimeter(t, g)
                        if v < now-1e-14:
                            r, now, moved = t, v, True
                if not moved:
                    break
            step /= 2
        best = min(best, perimeter(r, g))
    return best

def probe():
    lambdas = [.005, .02, .05, .1, .15, .4, .6, .8, 1.01, 1.25,
               1.5, math.sqrt(3), 1.8, 2, 2.4, 2.8, 2.97]
    checked = 0
    for l in lambdas:
        low = l <= .15  # a probe, not an explicit certified neighborhood
        exact = ((3-l)*math.sqrt(3-2*l-l*l)/(3-2*l) if low else
                 1 if 1 < l <= math.sqrt(3) else
                 math.sqrt((9-l*l)*(l*l-1))/(2*l) if l > math.sqrt(3)
                 else None)
        for i in range(241):
            g = gram(math.pi*i/240, l)
            if g:
                z = optimize_radii(g)
                checked += 1
                if exact is not None:
                    assert z >= exact-1e-8, (l, i, z, exact)
        if low:
            assert abs(optimize_radii(gram(math.pi, l))-exact) < 2e-10
    print(f"{checked:,} feasible angular/radial probes (numerical only)")

if __name__ == "__main__":
    verify_algebra()
    probe()
