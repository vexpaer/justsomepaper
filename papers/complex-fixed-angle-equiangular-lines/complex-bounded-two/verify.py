"""Exact algebra/rational supporting checks for the analytic proof; not a formal verification."""
from fractions import Fraction as F
import itertools,random
import sympy as sp
rng=random.Random(20261229)
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
# Weighted trace/Gram algebra and asymptotic defect identities.
s,t,W,L=sp.symbols('s t W L',real=True)
lam=W+s; P=lam**2/(W+1)-1
ck(sp.simplify(lam-P-1-lam*(W+1-lam)/(W+1))==0)
ck(sp.simplify(W*(W+1)-lam**2-(W-2*W*s-s*s))==0)
for _ in range(8000):
 ts=[F(rng.randint(1,1000),1000) for i in range(rng.randint(2,12))]
 ts[rng.randrange(len(ts))]=F(1,10**rng.randint(3,12))
 ws=[1/(t*(t+2)) for t in ts]; n=len(ts)
 S=sum(w*t for w,t in zip(ws,ts)); W=sum(ws)
 ck(W>=F(n,3) and F(n,3)<=S<=F(n,2))
 ck(S-F(n,3)==sum((1-t)/(3*(2+t)) for t in ts))
 ck(all(w*t<=F(1,2) and w<=W for w,t in zip(ws,ts)))
 for t,w in zip(ts,ws):
  e=F(rng.randint(-3,3),100)/W
  h=t-e
  D=(1-w*h*h)/2; f=1+e
  ck(D+w*(1-f*f)/2==w*f*h)
# Rational counting, finite degeneracy of cluster components.
for d in range(1,130):
 for b in range(1,3*d+2,3):
  j=(b-1)//3
  for b0 in range(1,b+1):
   k=(b-b0)//4; m=d-j
   if j: ck(3*d+1-m-k>=2*d+2)
 for n in range(3*d+2,3*d+14):
  ck(F(2*n,3)-1>2*d)
# Threshold and spectral test constants
ck(F(1,2)*F(996,1000)**3>F(49,100))
ck(F(998,1000)**2>F(996,1000))
ck(F(343,100)/F(325,100)>1)
# Finite-weight Schur complement exact scalar cancellation.
beta=sp.symbols('beta',positive=True)
ck(sp.simplify(beta/2-((1-beta)**2*2*beta/4)/(1-beta)**2)==0)
# Triangle defect formula at the maximal h, same-triangle centroid baseline.
g=sp.symbols('g',positive=True)
h=2-g
ck(sp.simplify(6*h*h-6*(1-g*g)-6*g*h-18*(1-g)**2)==0)
ck(sp.simplify(h+(1-g*g)/g-h*h/g+3*(1-g)**2/g)==0)
# Monotonicity in all three h; exact finite grid rational inequalities.
for _ in range(16000):
 g=F(rng.randint(980,1000),1000)
 hmax=2-g
 hs=[F(rng.randint(950,int(hmax*1000)),1000) for i in range(3)]
 face=2*sum(hs[i]*hs[j] for i in range(3) for j in range(i+1,3))-6*(1-g*g)-2*g*sum(hs)
 ck(face+sum(hmax-h for h in hs)<=18*(1-g)**2)
# Lower construction over Q(omega), omega^2+omega+1=0.
def mul(x,y):
 a,b=x;c,d=y
 return a*c-b*d,a*d+b*c-b*d
def add(x,y):return x[0]+y[0],x[1]+y[1]
def conj(x):a,b=x;return a-b,-b
w=[(1,0),(0,1),(-1,-1)]
for d in range(1,31):
 labels=list(itertools.product(range(d),range(3)))
 for i,k in labels:
  for j,l in labels:
   ov=add((1,0),mul(conj(w[k]),w[l])) if i==j else (1,0)
   ck(mul(ov,conj(ov))==((4 if (i,k)==(j,l) else 1),0))
print(f'{checks:,} exact supporting checks passed.')
