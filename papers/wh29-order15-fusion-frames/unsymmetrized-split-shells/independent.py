import json, math, importlib.util
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
spec=importlib.util.spec_from_file_location("g","verify_round410.py");g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
checks=0
def ck(t):
 global checks
 assert t;checks+=1
# independent finite-field exponents for the fixed displacement convention.
pairs={(c["p1"],c["g1"]) for c in g.CERTS if c["type"]=="2split"}|{(c["p2"],c["g2"]) for c in g.CERTS if c["type"]=="2split"}|{(c["p"],c["gp"]) for c in g.CERTS if c["type"]!="2split"}
for p,h in sorted(pairs):
 inv2=pow(2,-1,p);powers=[pow(h,k,p) for k in range(p-1)]
 ck(len(set(powers))==p-1)
 cs={k:((powers[k]+1)*pow(2*(powers[k]-1),-1,p))%p for k in range(1,p-1)}
 ck(set(cs.values())==set(range(p))-{inv2,-inv2%p})
 for k in cs:ck(cs[p-1-k]==(-cs[k])%p)
 for r in range(1,p):
  # full direct displacement exponent a->b; signed 00,01 off-diagonal and all nonzero pairs
  for k in range(1,p):
   t=(-k)%p; b=(r*pow(t,-1,p))%p
   ck((b*(k+t*inv2))%p==(-r*inv2)%p)
   t=k;b=(r*pow(t,-1,p))%p
   ck((b*t*inv2)%p==(r*inv2)%p)
  for k in cs:
   t=(powers[k]-1)%p; b=(r*pow(t,-1,p))%p
   ck((b*(1+t*inv2))%p==(r*cs[k])%p)
  for j in range(1,p-1):
   # character phases are opposites for k and -k; exactly real eigenvalues
   den=p*(p-1); exps=Counter((j*k*p+r*cs[k]*(p-1))%den for k in cs)
   ck(all(exps[x]==exps[(-x)%den] for x in exps))
 # trace and fixed-sector character multiplicities
 ck((sum(j%3==0 for j in range(1,p-1))+2)*3==p+2)
# Independent rational pi and cos/sin intervals at each scalar argument used by original tables.
def atan_br(q,N):
 z=sum((F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(N)),F(0));e=F(1,(2*N+1)*q**(2*N+1))
 return (z,z+e) if N%2==0 else (z-e,z)
a,b=atan_br(5,54);c,d=atan_br(239,24);pl,ph=16*a-4*d,16*b-4*c
D=10**24
P0,P1=g.prove_pi_bracket(D)
ck(F(P0,D)<=pl<=ph<=F(P1,D))
H=10**30;pl=F(pl.numerator*H//pl.denominator,H);ph=F(-(-ph.numerator*H//ph.denominator),H)
@lru_cache(None)
def cosrat(r,n):
 r%=n
 if r==0:return F(1),F(1)
 if 2*r==n:return F(-1),F(-1)
 if 2*r>n:r=n-r
 if 4*r==n:return F(0),F(0)
 sig=1
 if 4*r>n:r=F(n,2)-r;sig=-1
 x0=2*r*pl/n;x1=2*r*ph/n
 def partial(x,k):return sum(((-1)**i*x**(2*i)/math.factorial(2*i) for i in range(k+1)),F(0))
 lo,hi=partial(x1,25),partial(x0,24)
 return (lo,hi) if sig==1 else (-hi,-lo)
denoms=set()
for p,_ in pairs:denoms.update([p,p-1])
for q in (5,23):denoms.update([q,q+1])
for n in sorted(denoms):
 for r in range(n):
  l,h=cosrat(r,n);L,H=g.cos_2pi_frac_bracket(r,n,P0,P1,D)
  ck(F(L,D)<=l<=h<=F(H,D))
  l,h=cosrat(n-4*r,4*n);L,H=g.sin_2pi_frac_bracket(r,n,P0,P1,D)
  ck(F(L,D)<=l<=h<=F(H,D))
# census and actual pinned intersection.
def factors(n):
 d=2;out={}
 while d*d<=n:
  while n%d==0:out[d]=out.get(d,0)+1;n//=d
  d+=1
 if n>1:out[n]=out.get(n,0)+1
 return out
old=json.load(open('baseline.json'));ck(len(old)==40)
covered=[]
for m,X,Y in old:
 hits=[]
 for c in g.CERTS:
  M=c['M']
  if X%M:continue
  f=factors(X//M)
  if all(v%2==0 or (p%3==1 and M%p!=0) for p,v in f.items()):
   ck(X*X<3*m*m);ck(M*m*c['S']>X*(c['l1_sum']+c['S']));hits.append(M)
 if hits:covered.append([m,X,Y,hits])
ck(len(covered)==9)
new=[r for r in old if r[1] not in {c[1] for c in covered}];ck(len(new)==31)
ck(all(all(v==1 for v in factors(r[1]).values()) for r in new))
ck(all(any(p%3==2 for p in factors(r[1])) for r in new))
json.dump(new,open('new_residual.json','w'),indent=2);json.dump(covered,open('new_cleared.json','w'),indent=2)
print('independent exact checks',checks,'cleared',[(x[0],x[1]) for x in covered], 'residual',len(new))
