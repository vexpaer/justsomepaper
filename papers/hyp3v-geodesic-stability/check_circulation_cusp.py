"""Check the physical pitchfork coefficients by independent symbolic differentiation."""
import sympy as S
a,e,U,g,c=S.symbols('a e U g c', real=True)
r=S.sqrt(U-1)
x=S.sqrt(U)*S.cosh(a)+r*S.sinh(a)
y=S.sqrt(U)*S.cosh(a)-r*S.sinh(a)
F=lambda t:S.log((t+1)/(t-1))
V=g*(1+e)*F(x)+g*(1-e)*F(y)+(1-e**2)*F(2*U-1)
C=4*U+g**2+4*g*S.sqrt(U)*S.cosh(a)+4*e*g*r*S.sinh(a)-4*e**2*(U-1)
s=S.symbols('s', positive=True)
cp=S.symbols('cp',positive=True)
zero=lambda expr: S.factor(expr.subs({a:0,e:0}).subs(U,cp**2).subs(cp,c))
simp=lambda z: S.cancel(z)
CU=zero(S.diff(C,U))
Uaa=-zero(S.diff(C,a,2))/CU
Uae=-zero(S.diff(C,a,e))/CU
Q=(zero(S.diff(V,a,2))+zero(S.diff(V,U))*Uaa)/(2*(c**2-1))
assert S.simplify(Q-g*(4*c*(g+c)+1)/((2*c+g)*(c**2-1)**2))==0
L=(zero(S.diff(V,a,e))+zero(S.diff(V,U))*Uae)/S.sqrt(c**2-1)
assert S.simplify(L-2*g*(1-4*c**2)/(c*(2*c+g)*(c**2-1)))==0
g0=-c-1/(4*c)
assert S.simplify(S.diff(Q,g).subs(g,g0)-4*c*g0/((2*c+g0)*(c**2-1)**2))==0

# Independent weighted-jet verification of the root, fold and barrier constants.
q,B,k,l,d,f=S.symbols('q B k l d f',nonzero=True)
J=B*q**4+k*d*q**2+l*f*q
assert S.solve([S.diff(J,q),S.diff(J,q,2)],[d,f])=={d:-6*B*q**2/k,f:8*B*q**3/l}
assert S.cancel(J.subs({f:0,d:-2*B*q**2/k})+B*q**4)==0
assert S.cancel((S.diff(J,q,2)+4*k*d).subs({f:0,d:-2*B*q**2/k}))==0
print('Exact physical quadratic, tilt, fold, barrier and frequency-ratio jets passed')
