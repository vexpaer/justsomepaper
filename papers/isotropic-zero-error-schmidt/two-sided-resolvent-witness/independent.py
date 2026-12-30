import sympy as s
from itertools import combinations
from math import comb
w=[-s.Rational(4653,1000),s.Rational(2021,1000),s.Rational(2183,1000),s.Rational(2398,1000),s.Rational(4)]
d=-w[0]; p=5*d/11
H=s.Matrix(16,16,lambda x,z:(-1)**((int(x)&int(z)).bit_count()))/4
D=H*s.diag(*([p]+[w[z.bit_count()] for z in range(1,16)]))*H.T
E=H*s.diag(*([1/p]+[1/w[z.bit_count()] for z in range(1,16)]))*H.T
assert D*E==s.eye(16)
profiles={}
for S in combinations(range(16),5):
 P=s.Matrix([int(x in S) for x in range(16)])
 # integer Walsh transform, independent bitwise construction
 v=list(4*H.T*P); prof=tuple(sum(v[z]**2 for z in range(16) if z.bit_count()==j) for j in range(5))
 profiles.setdefault(prof,S)
n=1
for prof,S in profiles.items():
 R=[x for x in range(16) if x not in S]; one=s.ones(5,1)
 alpha=(one.T*D.extract(S,S).inv()*one)[0]
 y=E.extract(R,S)*one
 le=(y.T*E.extract(R,R).inv()*y)[0]
 jensen=(one.T*E.extract(S,S)*one)[0]
 assert alpha==jensen-le and le>=w[1]*(y.T*y)[0];n+=2
 assert (alpha**-1-(p+d)/16)>=0;n+=1
 # regularizer independence for reciprocal compression on another choice
 D2=D+(s.Rational(3)-p)*s.ones(16)/16
 alpha2=(one.T*D2.extract(S,S).inv()*one)[0]
 assert 1/alpha2-(3+d)/16==1/alpha-(p+d)/16;n+=1
# direct minimum of completed-square polynomial, independent of enumeration
l=[1/w[1]-1/ww for ww in w[2:]]
x=s.symbols('x',nonnegative=True)
q=l[0]*(55-s.Rational(856,25)-s.Rational(32,25)*x-s.Rational(18,25)*x*x)+(l[2]-l[0])*x*x
xm=s.solve(s.diff(q,x),x)[0]
minimum=q.subs(x,xm)
assert xm>0 and s.diff(q,x,2)>0;n+=1
C=55/w[1]-minimum
assert C==s.Rational(374142194591960,14142590685271);n+=1
z=s.Rational(1869,2500)
mass=(sum(w[j]*comb(4,j)*z**(4-j)*(1-z)**j for j in range(5)))/(5*(121/C-d)/16)
assert mass>s.Rational(61,500);n+=1
print('20 representative profile exact complement inversions, regularizer invariance, independently optimized scalar mass')
print('PASS',n,'exact assertions')
