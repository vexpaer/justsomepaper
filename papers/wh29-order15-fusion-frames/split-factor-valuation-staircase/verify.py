"""Exact modular checks of covariance, normalized top lifts, DFT and Mellin identities.
No SIC existence test: overlap inputs to Fourier-algebra checks are artificial."""
from itertools import product
from random import Random
from sympy import isprime, primitive_root
rng=Random(364)
count=[0,0,0,0,0]
for p in (3,5,7,11,13,17,19):
 q=next(q for q in range(p*(p-1)+1,500000,p*(p-1)) if isprime(q))
 g=int(primitive_root(q)); z=pow(g,(q-1)//p,q); w=pow(g,(q-1)//(p-1),q)
 u=pow(2,-1,p); F=list(product(range(p),repeat=2))
 br=lambda x,y:(x[0]*y[1]-x[1]*y[0])%p
 for a,b,c in product(range(p),repeat=3):
  det=(-a*a-b*c)%p
  if det==0: continue
  MM=lambda x:((a*x[0]+b*x[1])%p,(c*x[0]-a*x[1])%p)
  inv=lambda x:(((-a*x[0]-b*x[1])*pow(det,-1,p))%p,((-c*x[0]+a*x[1])*pow(det,-1,p))%p)
  phi=lambda x:(u*br(inv(x),x))%p
  sig=1 if pow((-det)%p,(p-1)//2,p)==1 else -1
  for j in range(1,p):
   sample=F if p<=7 else rng.sample(F,3)
   for x in sample:
    y=rng.choice(F); my=MM(y); r=((x[0]-j*my[0])%p,(x[1]-j*my[1])%p)
    assert (phi(x)-phi(r))*pow(j,-1,p)%p==(-br(x,y)-j*u*br(y,my))%p
    count[0]+=1
  # Check normalized Gauss lift on all character labels for one representative per sign.
  if (a,b,c) in ((1,0,0),(0,next(d for d in range(1,p) if pow(d,(p-1)//2,p)!=1),1)):
   for l in F:
    vals=[sum(pow(z,(phi(x)*pow(j,-1,p)+l[0]*x[0]+l[1]*x[1])%p,q) for x in F)*sig*pow(p,-1,q)%q for j in range(1,p)]
    assert all(vals[j-1]==pow(vals[0],j,q) for j in range(1,p)) and pow(vals[0],p,q)==1
    count[1]+=p-1
 # Kloosterman second-order, finite field residues; p=3 directly included.
 for k,c,d in product(range(1,p),repeat=3):
  if c==d:continue
  ex=lambda j,c:(k*j+c*pow(j,-1,p))%p
  import math
  coeff=lambda c,n:sum(math.comb(ex(j,c),n) for j in range(1,p))%p
  assert coeff(c,1)==coeff(d,1) and (coeff(c,2)-coeff(d,2))%p==(-k*(c-d))%p
  count[2]+=1
 # Arbitrary Fourier data; build S_j from exact split identity.
 for k in range(p):
  for sign in (-1,1):
   B=rng.randrange(1,q); A=rng.randrange(1,q); e=rng.choice((-1,1)); s=rng.choice((2,3,4)); R=[rng.randrange(q) for _ in range(p)]
   zj=lambda n:pow(z,n%p,q)
   S={j: ((B*(A+sum(R[c]*zj(-c*pow(j,-1,p)) for c in range(p)))*pow(sign*e*p*zj(k*j)%q,-1,q)-A)*pow(pow(p,s,q),-1,q))%q for j in range(1,p)}
   for c,d in product(range(p),repeat=2):
    assert (B*(R[c]-R[d])-B*A*(int(d==0)-int(c==0))-sign*e*sum(zj(k*j)*(zj(c*pow(j,-1,p))-zj(d*pow(j,-1,p)))*(A+p**s*S[j]) for j in range(1,p)))%q==0
    count[3]+=1
   logs={pow(int(primitive_root(p)),i,p):i for i in range(p-1)}
   for h in range(1,p-1):
    chi=lambda c:pow(w,(-h*logs[c])%(p-1),q) if c else 0
    G=sum(chi(c)*zj(c) for c in range(1,p))%q
    lhs=B*sum(chi(c)*R[c] for c in range(1,p))
    rhs=sign*e*G*(A*(pow(chi(k),-1,q) if k else 0)*G+p**s*sum(zj(k*j)*chi(j)*S[j] for j in range(1,p)))
    assert (lhs-rhs)%q==0
    count[4]+=1
print('Covariance, lift, Kloosterman moment, DFT, Mellin:',count)
print('Total exact checks:',sum(count))
