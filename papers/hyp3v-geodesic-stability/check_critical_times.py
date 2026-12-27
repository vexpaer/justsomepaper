"""Independent exact checks of the physical critical-time normalizations."""
import sympy as S

R = S.Rational
c = S.symbols("c", positive=True)
s2 = c**2-1
g = -c-1/(4*c)
m = 2*c+g
z = 2*c**2-1
f = lambda x: -2/(x*x-1)
A = S.factor(g*(f(c)-f(z))/(m*(z-1)))
assert S.cancel(A + g/(c*s2**2)) == 0
B = -g/(2*m*s2**4)
density = 2*(-g)/(s2*m)
# Fourth power of the factor multiplying Beta(1/4,1/2) in the period.
assert S.cancel((density/2)**4/(A**2*B) - 2*s2**4*c**2*(-g)/m**3) == 0

def sh(a):
    return (a-1/a)/2

def ch(a):
    return (a+1/a)/2

count = 0
for i in range(2, 26):
    for j in range(2, 26):
        a, b = R(i, 1), R(j, 1)
        x, y, z = ch(a), ch(b), ch(a*b)
        su, sv, sw = sh(a), sh(b), sh(a*b)
        assert x*z-y == su*sw
        assert x*y-z == -su*sv
        # Dot-product gradients and fixed-momentum Gram differential.
        for aa, bb, cc in [(1, 2, 3), (1, -2, 3), (-1, 3, -2)]:
            G1, G2, G3 = map(S.Integer, (aa, bb, cc))
            p2, p3 = G2*G3, G1*G3
            Cv = p2*sv+p3*sw
            if Cv == 0:
                continue
            # Compute tau's dy Jacobian by cofactors of the actual vortex positions.
            X = S.Matrix([[su, 0, x], [0, 0, 1], [-sv, 0, y]])
            tau_y = [X.cofactor(k, 1) for k in range(3)]
            bracket = (tau_y[0]/G1-tau_y[1]/G2)/2
            assert bracket == -Cv/(2*G1*G2*G3)
            dgram = 2*(x*z-y)-2*(x*y-z)*p2/p3
            assert dgram == 2*su*Cv/p3
            apart = p2*(f(y)-f(z))/dgram
            assert apart == p2*p3*(f(y)-f(z))/(2*su*Cv)
            count += 1

# Separate quadrature (not the proof of the beta identity). Substitutions
# remove both the turning-point square root and the slowly decaying tail.
import mpmath as mp
mp.mp.dps = 48
i0 = mp.quad(lambda t: 2/mp.sqrt(3-3*t*t+t**4), [0,1])
itail = mp.quad(lambda t: 2/mp.sqrt(1+t**6), [0,1])
# direct integral from 0 to 1 plus t=1/sqrt(y) for the tail
iplus = i0 + mp.quad(lambda t:1/mp.sqrt(1+t**3),[0,1]) + itail
iminus = mp.quad(lambda t: 4/mp.sqrt(sum((1-t*t)**i for i in range(6))),
                 [0, 1]) # y=1/(1-t^2)^2
assert abs(iplus/iminus-mp.sqrt(3)) < mp.mpf("1e-40")
print(f"{count} exact bracket/Gram/transverse tests; exact isosceles normalization; 40-digit beta ratio")
