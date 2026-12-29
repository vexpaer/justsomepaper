"""Exact Gaussian-rational projector verification; no optimizer used."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from collections import defaultdict
rng=Random(1618)
I=(F(0),F(1)); ZERO=(F(0),F(0)); ONE=(F(1),F(0))
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def sc(a,b):return a[0]*b,a[1]*b
def sq(a):return a[0]**2+a[1]**2
def clean(M):return {k:v for k,v in M.items() if v!=ZERO}
def lin(a,b,c,d):
 out={k:mul(c,v) for k,v in a.items()}
 for k,v in b.items():out[k]=add(out.get(k,ZERO),mul(d,v))
 return clean(out)
def T(v,n): return {((1<<n)-1)^k:sc(conj(x),(-1)**(n-k.bit_count())) for k,x in v.items()}
def norm(v): return sum(map(sq,v.values()))
def inner(a,b): 
 out=ZERO
 for k,v in a.items(): out=add(out,mul(conj(v),b.get(k,ZERO)))
 return out
def outer(v):
 q=norm(v)
 return {(i,j):sc(mul(a,conj(b)),F(1,q)) for i,a in v.items() for j,b in v.items()}
def plus(A,B,m=1):return lin(A,B,ONE,(F(m),F(0)))
def projs(vs):
 A={}
 for v in vs:A=plus(A,outer(v))
 return A
def mm(A,B):
 rows=defaultdict(list)
 for (i,j),v in B.items():rows[i].append((j,v))
 out={}
 for (i,k),v in A.items():
  for j,w in rows[k]:out[i,j]=add(out.get((i,j),ZERO),mul(v,w))
 return clean(out)
def pauli(A,n,lab):
 out=ZERO
 for x in range(1<<n):
  y=x;phase=ONE
  for j,l in enumerate(lab):
   bit=(x>>j)&1
   if l==1:y^=1<<j
   if l==2:y^=1<<j;phase=mul(phase,sc(I,(-1)**bit))
   if l==3:phase=sc(phase,(-1)**bit)
  out=add(out,mul(A.get((x,y),ZERO),phase))
 assert out[1]==0
 return out[0]
def all_pair_basis(n,zero):
 D=1<<n
 if not zero:return [{i:ONE} for i in range(D//2)]
 if n%2:return [{i:ONE,(D-1)^i:ONE} for i in range(D//2)]
 out=[]
 for p in range(2):
  reps=[i for i in range(D//2) if i.bit_count()%2==p]
  for a,b in zip(reps[::2],reps[1::2]):
   for sign in (1,-1):
    h=[]
    for x in (a,b):
     v={x:ONE,(D-1)^x:(F(sign),F(0))}
     if T(v,n)!=v:v={k:mul(I,u) for k,u in v.items()}
     assert T(v,n)==v
     h.append(v)
    out.append(lin(h[0],h[1],ONE,I))
 return out
counts=defaultdict(int)
params=[(1,0),(1,1),(4,3),(12,5),(15,8)]
for n in range(3,7):
 D=1<<n
 for zero in (False,True):
  base=all_pair_basis(n,zero)
  full=[x for e in base for x in (e,T(e,n))]
  assert len(full)==D
  for i,j in combinations(range(D),2):
   assert inner(full[i],full[j])==ZERO
   counts['basis orthogonality']+=1
  for e in full:
   if zero:
    for j in range(n):
     for a in (1,2,3):
      lab=[0]*n;lab[j]=a
      assert pauli(outer(e),n,lab)==0
      counts['zero local basis entries']+=1
  for r in range(1,D//2+1):
   for repeat in range(2):
    es=rng.sample(base,r);es=[T(e,n) if rng.randrange(2) else e for e in es]
    vs=[];sines=[];i=0
    if n%2 and r%2:
     vs.append(es[0]);sines.append(F(1));i=1
    while i<r:
     c,d=rng.choice(params);s=F(c*c-d*d,c*c+d*d)
     if n%2:
      e,f=es[i:i+2]
      vs.extend((lin(e,T(f,n),(F(c),0),(F(d),0)),lin(f,T(e,n),(F(c),0),(F(-d),0))))
      sines.extend((s,s));i+=2
     else:
      vs.append(lin(es[i],T(es[i],n),(F(c),0),(F(d),0)));sines.append(s);i+=1
    A=projs(vs);TA=projs([T(v,n) for v in vs]);X=plus(A,TA,-1)
    assert mm(A,A)==A;counts['projector idempotence']+=1
    want={}
    for e,s in zip(es,sines):
     want=lin(want,plus(outer(e),outer(T(e,n)),-1),ONE,(s,0))
    assert X==want;counts['spin-flip spectrum']+=1
    o=F(D,2)*sum(s*s for s in sines)
    assert sum(sq(x) for x in X.values())*D/4==o
    counts['odd norm']+=1
    a1=0
    for j in range(n):
     for a in (1,2,3):
      lab=[0]*n;lab[j]=a
      a1+=pauli(A,n,lab)**2
    expected=0 if zero else sum(sum(s*((-1)**((next(iter(e))>>j)&1)) for e,s in zip(es,sines))**2 for j in range(n))
    assert a1==expected;counts['one-body formula']+=1
    if n<=4 and repeat==0:
     odd=sum(pauli(A,n,lab)**2 for lab in product(range(4),repeat=n) if sum(x!=0 for x in lab)%2)
     assert odd==o;counts['full odd Pauli replays']+=1
# Independent cube sign enumeration (and max bound for r=5).
reps=[(1,)+t for t in product((-1,1),repeat=3)]
mx=0
for idx in combinations(range(8),5):
 for sig in product((-1,1),repeat=5):
  b=sum(sum(sig[i]*reps[k][j] for i,k in enumerate(idx))**2 for j in range(4))
  assert b<=36
  mx=max(mx,b);counts['rank-five corner bounds']+=1
assert mx==36
# Exact max witnesses for low/high rank-five branch using rational s.
E=[(1,1,a,b) for a,b in product((-1,1),repeat=2)]
for k in range(101):
 s=F(k,100)
 for vecs,weights in [(E,[s]*4),(E+[(1,-1,1,1)],[F(1)]*4+[s])]:
  u=sum(w*w for w in weights)
  b=sum(sum(v[j]*w for v,w in zip(vecs,weights))**2 for j in range(4))
  assert b==min(8*u,16+4*u)
  counts['rank-five sharp witnesses']+=1
# Odd rank parity inequality on all compression grid vectors of lengths 1,3,5.
for r in (1,3,5):
 for xs in product((F(0),F(1,4),F(1,2),F(3,4),F(1)),repeat=r):
  t=2*sum(xs)-r
  delta=2*sum(x*(1-x) for x in xs)
  assert t*t+2*delta>=1;counts['parity exact grid']+=1
for h in range(8):
 for i in range(101):
  x=F(i,100);xs=[F(1)]*h+[x]+[F(0)]*h
  t=2*sum(xs)-len(xs);delta=2*sum(v*(1-v) for v in xs)
  assert t*t+2*delta==1;counts['parity sharp equality']+=1
# Exact endpoint rational brackets.
lo,hi=F(74767439,10**8),F(74767440,10**8)
assert (2*lo)**4<5<(2*hi)**4
# Enclose A1 and A3 by elementary interval multiplication.
a1lo,a1hi=320*lo**3*(1-hi),320*hi**3*(1-lo)
a3lo,a3hi=320*lo*(1-hi)**3,320*hi*(1-lo)**3
assert 0<a1lo<a1hi<a1lo+a3lo and a1hi+a3hi<40
assert a1hi-a3lo<32
assert 80*(1-lo)**4<F(324292,10**6)
assert (1-F(324292,10**6))/2==F(337854,10**6)
counts['endpoint rational certificates']+=5
for k,v in counts.items():print(k,v)
print('TOTAL exact assertions:',sum(counts.values()))
