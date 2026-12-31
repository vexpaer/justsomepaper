"""Exact spectral interlacing and rational Gram replay; no numeric eigenvalues."""
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from functools import lru_cache
from collections import Counter
from random import Random
import sympy as sp
rng=Random(41319)
checks=0
def check(ok):
 global checks
 assert ok
 checks+=1
def sym(k,n):
 return tuple(k)+(F(0),)*(n%2)+tuple(-x for x in reversed(k))
def count(k,t):return sum(x>t for x in k)
def formula(k,m,l,n):
 t=sorted(set((F(0),)+tuple(x for x in k+l if x<1)))
 d=[count(l,x)-count(k,x) for x in t]
 return max(m+max(d),n-min(d))
def alpha(k,m,N):
 a=k.count(F(1));s=N-m+a
 return (F(1),)*s+sym(tuple(x for x in k if x<1),m)+(-F(1),)*s
def inter(a,b):
 h=len(a)-len(b)
 return h>=0 and all(a[i]>=x>=a[i+h] for i,x in enumerate(b))
def mid(a,b):
 h=len(a)-len(b);n=len(b)
 lo=[max(a[j+1],b[j]) if j<n else a[j+1] for j in range(len(a)-1)]
 hi=[min(a[j],b[j-h+1]) if j>=h-1 else a[j] for j in range(len(a)-1)]
 z=tuple((x+y)/2 for x,y in zip(lo,hi))
 check(all(x<=y for x,y in zip(lo,hi)));check(z==tuple(-x for x in reversed(z)))
 check(inter(a,z));check(inter(z,b));return z
def evalpoly(roots,t):
 r=F(1)
 for x in roots:r*=t-x
 return r
@lru_cache(None)
def residue(a,b):
 check(len(a)==len(b)+1 and inter(a,b))
 # Remove common factors; the remainder poles are simple by interlacing.
 qa=list(a);qb=list(b)
 for v in b:
  if v in qa:qa.remove(v);qb.remove(v)
 check(len(qa)==len(set(qa)))
 w={v:evalpoly(qb,v)/evalpoly([x for x in qa if x!=v],v) for v in qa}
 check(all(x>=0 for x in w.values()))
 check(sum(w.values())==1)
 check(all(w.get(-v,0)==x for v,x in w.items()))
 # Compare the polynomial identity at enough exact points.
 for t in range(2,2+len(qa)):
  check(evalpoly(qb,t)==sum(x*evalpoly([r for r in qa if r!=v],t) for v,x in w.items()))
def chain(a,b):
 while len(a)>len(b):
  z=b if len(a)==len(b)+1 else mid(a,b)
  residue(a,z);a=z
 check(a==b)
def verify_pair(k,m,l,n,full=True):
 N=formula(k,m,l,n)
 check(N>=max(m-k.count(F(1)),n-l.count(F(1))))
 a=alpha(k,m,N);b=sym(l,n)
 check(inter(a,b));check(len(a)==2*N-m)
 if N-1>=max(m-k.count(F(1)),n-l.count(F(1))):
  check(not inter(alpha(k,m,N-1),b))
 if full:chain(a,b)
 check(N==formula(l,n,k,m))
 return N
values=tuple(F(i,4) for i in range(5))
spec=[(tuple(reversed(x)),m) for m in range(1,7) for x in combinations_with_replacement(values,m//2)]
pairs=0
for k,m in spec:
 for l,n in spec:
  verify_pair(k,m,l,n,full=(pairs%13==0))
  pairs+=1
for _ in range(1200):
 m,n=rng.randint(1,16),rng.randint(1,16)
 k=tuple(sorted([F(rng.randrange(13),12) for _ in range(m//2)],reverse=True))
 l=tuple(sorted([F(rng.randrange(13),12) for _ in range(n//2)],reverse=True))
 verify_pair(k,m,l,n,full=True)
print('finite spectrum pairs:',pairs,'random rational pairs: 1200; residue identities:',residue.cache_info().misses,'exact assertions:',checks,flush=True)
# Explicit exact rational Gram: all three nonzero skew magnitudes change, yet rank only 7.
# Construct X in C^7, W=(iX)^perp (dimension 8), then choose real orthonormal Y from W.
I=sp.I
Q=sp.Rational
P=sp.zeros(7,6);W=sp.zeros(7,8)
ks=[Q(3,5),Q(5,13),Q(7,25)]
cs=[Q(4,5),Q(12,13),Q(24,25)]
for j,(k,c) in enumerate(zip(ks,cs)):
 P[2*j,2*j]=1;P[2*j,2*j+1]=I*k;P[2*j+1,2*j+1]=c
 W[2*j+1,2*j]=1;W[2*j,2*j+1]=c;W[2*j+1,2*j+1]=I*k
W[6,6]=1;W[6,7]=I
check(P.conjugate().T*P==sp.eye(6)+I*(P.conjugate().T*P).applyfunc(sp.im))
check((W.conjugate().T*W).applyfunc(sp.re)==sp.eye(8))
check((P.conjugate().T*W).applyfunc(sp.im)==sp.zeros(6,8))
# Mix both added axes with all old axes, using rational Givens.
O=sp.eye(8)
moves=[(0,6,3,4,5),(1,7,5,12,13),(2,6,8,15,17),(3,7,7,24,25),(4,6,20,21,29),(5,7,9,40,41)]
for i,j,a,b,c in moves:
 v=O[:,i];w=O[:,j];O[:,i]=Q(a,c)*v+Q(b,c)*w;O[:,j]=-Q(b,c)*v+Q(a,c)*w
check(O.T*O==sp.eye(8))
Y=W*O[:,:6]
M=P.row_join(Y);G=M.conjugate().T*M
check(G[:6,6:].applyfunc(sp.im)==sp.zeros(6,6))
check(G[6:,6:].applyfunc(sp.re)==sp.eye(6))
check(M.rank()==7)
# Determine that all nonzero L magnitudes differ from every old one, L positive-definite diagonal block.
J=G[6:,6:].applyfunc(sp.im)
x=sp.symbols('x');p=J.charpoly(x).as_expr()
for k in ks:check(sp.simplify(p.subs(x,I*k))!=0)
check(J.det()!=0);check((G[6:,6:]).det()>0)
print('rational six-by-six example rank:',M.rank(),'all old positive skew magnitudes absent from new spectrum.')
print('new skew characteristic polynomial:',sp.Poly(p,x))
print('total exact assertions:',checks)
