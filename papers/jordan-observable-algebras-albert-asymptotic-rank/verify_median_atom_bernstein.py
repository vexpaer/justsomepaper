"""Exact endpoint checks for the reflected perimeter bound (requires SymPy)."""
from math import comb
from sympy import Poly, Rational, cancel, expand, fraction, symbols
K, t = symbols("K t")
c = K*(1-K)
x = K/2
d = 4*c*c/(1+4*c)
T2 = 16*(1-x)*(x+c)**2*(x+2*c)**2/((1+4*c)*x+4*c*c)**2
P2 = 16*(1-K*K)*(2-K)**2/(5-4*K)**2
M = 2*K*(3-2*K)**2
Z = 2-K*K
F = -1/(2*(1-x))+1/(x+c)+1/(x+2*c)-1/(x+d)
lo, switch = Rational(19,30), Rational(4,5)
checks = [
    ("log derivative", F, lo, 1),
    ("interior T squared", T2-P2, lo, switch),
    ("interior A", M-P2, lo, switch),
    ("boundary T sign", T2-Z, switch, 1),
    ("boundary T square", (T2-Z)**2-4*(1-K*K), switch, 1),
    ("boundary A sign", M-Z, switch, 1),
    ("boundary A square", (M-Z)**2-4*(1-K*K), switch, 1),
]
def bernstein(poly, a, b):
    q = Poly(expand(poly.subs(K, a+(b-a)*t)), t)
    n = q.degree()
    return [sum(q.nth(i)*Rational(comb(j,i),comb(n,i))
                for i in range(j+1)) for j in range(n+1)]
count = 0
for name, expression, a, b in checks:
    p, q = fraction(cancel(expression))
    if q.subs(K,(a+b)/2)<0:
        p,q = -p,-q
    for poly in [p,q]:
        coeff = bernstein(poly,a,b)
        assert min(coeff)>0, (name, coeff)
        count += len(coeff)
print(f"PASS: {len(checks)} rational inequalities; {count} positive exact Bernstein coefficients.")
