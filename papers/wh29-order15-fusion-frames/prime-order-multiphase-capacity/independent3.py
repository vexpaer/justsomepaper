from fractions import Fraction as Q
from collections import defaultdict,Counter
from math import gcd
import ast, itertools
# extract immutable certificates, do not invoke submitting verifier
def literal(n,name):
 t=ast.parse(open('v'+str(n)+'.py').read());return next(ast.literal_eval(s.value) for s in t.body if isinstance(s,ast.Assign) and name in [v.id for v in s.targets if isinstance(v,ast.Name)])
# rational Laurent complex coefficients as ordered pairs
def cp(a,b):return (Q(a),Q(b))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return(a[0],-a[1])
Z=cp(0,0)
def put(P,k,v):P[k]=add(P.get(k,Z),v)
def realpart(P,scale=Q(1)):
 R={}
 for k,v in P.items():
  put(R,k,mul(v,cp(scale/2,0)));put(R,-k,mul(conj(v),cp(scale/2,0)))
 return R
def imaginarypart(P,scale=Q(1)):
 return realpart({k:mul(v,cp(0,-1)) for k,v in P.items()},scale)
def audit(n,typ,cert):
 a0=Q(cert['a0'],cert['D']);N=cert['N'];M={0:cp(a0,0)}
 for k,(a,b) in enumerate(zip(cert['am'],cert['bm']),1):
  M[k]=cp(Q(a,2*cert['D']),Q(-b,2*cert['D']));M[-k]=conj(M[k])
 margins=[];ubs=[]
 lo,hi=Q(1732050,10**6),Q(1732051,10**6)
 assert lo**2<3<hi**2
 for s in (lo,hi):
  if n==297:zz=cp(Q(-1,2),s/2) if typ==0 else cp(1,0);L=2;primary=mul(cp(0,1),conj(zz))
  else:zz=cp(1,0) if typ==0 else cp(Q(-1,2),s/2);L=3;primary=conj(zz)
  F=realpart({L:primary})
  for coeff,meta in zip(cert['cs'],cert['meta']):
   c=Q(coeff,cert['D'])
   if n==297:p0,p1,eta,part=meta
   else:p0,p1,part=meta;eta=1
   if part=='w1_im':P={p0:conj(zz)};R=imaginarypart(P,c)
   else:
    P={};put(P,p1,cp(1,0));put(P,p0,mul(zz,cp(-eta,0)))
    R=(realpart if part=='re' else imaginarypart)(P,c)
   for k,v in R.items():put(F,k,v)
  ubs.append(abs(sum(x[0] for x in F.values())))
  for sign,label in [(-1,'minus'),(1,'plus')]:
   R=dict(M)
   for k,v in F.items():put(R,k,mul(v,cp(sign,0)))
   V=[cp(Q(a,cert['Dq']),Q(b,cert['Dq'])) for a,b in zip(cert['q_'+label+'_re'],cert['q_'+label+'_im'])]
   for i,a in enumerate(V):
    for j,b in enumerate(V):put(R,i-j,neg(mul(a,conj(b))))
   assert R[0][1]==0 and all(R.get(-k,Z)==conj(v) for k,v in R.items())
   # Conservative full Laurent triangle bound (sum of absolute real and imaginary)
   margin=R[0][0]-sum(abs(a)+abs(b) for k,(a,b) in R.items() if k)
   assert margin>0;margins.append(margin)
 S0=Q(0)
 for m,(a,b,r) in enumerate(zip(cert['am'],cert['bm'],cert['rm']),1):
  rr=Q(r,cert['Dr']);assert rr**2>=Q(a*a+b*b,cert['D']**2)
  k=m
  while k%2==0:k//=2
  if n==298:
   while k%3==0:k//=3
  S0+=rr*k
 C0=max(ubs)*(hi if n==297 else 1)
 def bound(A):return ((1-C0/A)/(a0/(lo if n==297 else 1)+S0/A))**2
 print(n,typ,'min margin',float(min(margins)),'S',float(S0),'C',float(C0),'at 1024',float(bound(1024)),'lim',float((3 if n==297 else 1)/a0**2),flush=True)
 if n==297:assert bound(129)>Q(72,10) and bound(153)>Q(7402205,10**6) and bound(309)>8
 if n==298 and typ==0:assert bound(85)>Q(2467402,10**6)
 if n==298 and typ==1:assert bound(95)>3
for n in (297,298):
 for typ in (0,1):audit(n,typ,literal(n,('CERT_K'+str(typ)) if n==297 else ('CERT_P0' if typ==0 else 'CERT_P12')))
# direct normalized Gauss sums squared via bilinear kernel identity and exact additive character counts
# verify the Möbius completion using companion F with trace -1 across composite examples.
def pairing(a,b):return a[0]*b[1]-a[1]*b[0]
def F(v,A):return (-v[1]%A,(v[0]-v[1])%A)
def addv(a,b,A):return tuple((x+y)%A for x,y in zip(a,b))
def subv(a,b,A):return tuple((x-y)%A for x,y in zip(a,b))
checks=0
for A in [5,7,9,15,21,27,33,45,63,81,105]:
 inv2=pow(2,-1,A); L={}
 for v in itertools.product(range(A),repeat=2):
  w=subv(v,F(v,A),A);q=pairing(v,F(v,A))*inv2%A
  assert w not in L or L[w]==q;L[w]=q
 assert len(L)==A*A//gcd(3,A)
 for t in [0,1,-2,7,-9,11]:
  if gcd(t+1,A)!=1:continue
  # completion identity Q(w-y)+tQ(y)+<w,y>/2=(t+1)Q(y+c)+TQ(w)
  inv=pow(t+1,-1,A);T=(t-3)*inv%A
  W=list(L); stride=max(1,len(W)//19)
  for w in W[::stride]:
   c=tuple(2*inv*x%A for x in F(w,A))
   for y in W[::stride]:
    lhs=L[subv(w,y,A)]+t*L[y]+pairing(w,y)*inv2
    rhs=(t+1)*L[addv(y,c,A)]+T*L[w]
    assert (lhs-rhs)%A==0;checks+=1
print('Möbius coefficient identity checks',checks,'PASS')
