import sympy as S
from pathlib import Path
s,y=S.symbols('s y',real=True)
t=S.factor(2*(s**3-s-2)/(s*(s*s-2)));c=S.factor(t*(1-1/s**2));a=S.factor(t/(2*s));y2=S.factor(a*(2-a))
alpha=S.factor((t+c)/2);beta=S.factor((2*t-c)/(2*(s*s+1)));gamma=2/s**2
# y scaled plane cross: v=2y/s. normalized K squared compute using z,v inner, K = z^T Y v/(||z||||v|| sqrt(r1*r2))
z=S.Matrix([0,0,1,-1]);v=S.Matrix([s,s,-1,-1]);l=S.Matrix([1,-1,0,0])
R=S.Matrix([[t,0,-a,-a],[0,t,-a,-a],[-a,-a,t,-c],[-a,-a,-c,t]])
Y=S.Matrix([[0,0,y,-y],[0,0,y,-y],[-y,-y,0,2*y/s],[y,y,-2*y/s,0]])
kap2=S.factor(S.factor((z.T*Y*v)[0]**2/(z.dot(z)*v.dot(v)*(t+c)*(2*t-c))).subs(y**2,y2))
print('t,c,a,y2,alpha,beta,k2',t,c,a,y2,alpha,beta,kap2,flush=True)
C0=alpha*z*z.T+beta*v*v.T+gamma*(z*v.T-v*z.T)
scale=S.factor((1-kap2)*alpha*beta/(alpha*beta+gamma**2))
D=(t/2*l*l.T).applyfunc(lambda x:S.factor(x*x))+C0.applyfunc(lambda x:S.factor(scale*x*x))
P=S.Matrix([[1,0,0],[1,0,0],[0,1,0],[0,0,1]])
A=R+S.I*Y
M=(P.T*A*P).row_join(-P.T*D*P/2).col_join((-P.T*D.T*P/2).row_join(P.T*S.conjugate(A)*P))
W=S.eye(6)[:,:5];W[5,:]=S.Matrix([[-2,-1,-1,-2,-1]])
H=(W.T*M*W).applyfunc(S.factor)
# rational function denominator common positive times sign. multiply square of common denominator if needed
den=S.lcm([S.denom(S.cancel(h)) for h in H]);print('den',S.factor(den),flush=True)
# all denominators positive? evaluate at 1.1 and sign constant; choose signed den if needed
if den.subs(s,S.Rational(11,10))<0:den=-den
Hn=H.applyfunc(lambda z:S.cancel(z*den))
hi=S.Rational(1205363264,10**9);lo=S.Rational(1205363263,10**9)
assert S.Poly(den,s).count_roots(1,hi)==0 and den.subs(s,1)>0
assert S.factor(4*y2/s**2-c*(2-c))==0
assert (R*S.Matrix([1,1,s,s])).applyfunc(S.factor)==S.zeros(4,1)
assert (Y*S.Matrix([1,1,s,s])).applyfunc(S.factor)==S.zeros(4,1)
print('matrix degrees',max(S.Poly(z,s,y).total_degree() if z else 0 for z in Hn),flush=True)
# use polynomial ring quotient y²=y2 rational; after determinant substitution
for k in range(1,6):
 d=S.Poly(Hn[:k,:k].det(method='domain-ge'),y)
 assert all(i[0]%2==0 for i,a0 in d.terms())
 value=S.factor(sum(a0*y2**(i[0]//2) for i,a0 in d.terms()))
 num,dn=S.fraction(value);print(k,'num',S.factor(num),'den',S.factor(dn),flush=True)
 # exact interval sign by count roots and sign at midpoint
 assert S.Poly(num,s).count_roots(1,hi)==(1 if k==5 else 0)
 if k==5:
  assert S.Poly(num,s).count_roots(lo,hi)==1 and value.subs(s,lo)>0 and value.subs(s,hi)<0
 assert S.Poly(dn,s).count_roots(1,hi)==0
 assert value.subs(s,S.Rational(11,10))>0
print('PASS exact compressed Sylvester certificate below isolated first determinant root')
