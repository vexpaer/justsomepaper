from fractions import Fraction as Q
from math import comb,prod
from itertools import combinations,product
from collections import Counter
import sympy as sp
N=4
E=[x for x in range(1,1<<N) if x.bit_count()%2==0]
O=[x for x in range(1,1<<N) if x.bit_count()%2==1]
edges=list(combinations(O,2))
B=[[Q(int((x^y)==m)) for x,y in edges] for m in E]+[[Q(int(m in (x,y)),2) for x,y in edges] for m in O]
BM=sp.Matrix(B)
assert BM.rank()==14
piv=list(BM[:14,:].rref()[1]);C=BM[:14,piv]; assert len(piv)==14
Ci=C.inv();M=max(sum(abs(x) for x in Ci.row(i)) for i in range(14))
# Exact Pauli recheck of rank-three compact seed (3 physical sites).
# Matrix has rational diagonal and signed offdiag coefficient b*sqrt(1-s*s)/2.
def spectral(s,u):
 a=(1-2*u*u)/(1+2*u*u); b=2*u/(1+2*u*u)
 assert a>=0 and b>0 and a*a+2*b*b==1
 A0=(a+2*b)**2; A1=(a+2*b*s)**2+2*a*a; A3=(a-2*b*s)**2
 return [A0,A1,8-A0-A1-A3,A3]
def direct(s,u):
 a=(1-2*u*u)/(1+2*u*u);b=2*u/(1+2*u*u)
 # e0=0, e1=1, e2=2. (iY)^3 e1=+|6>, (iY)^3 e2=+|5>.
 d={0:a,1:b*(1+s)/2,2:b*(1+s)/2,5:b*(1-s)/2,6:b*(1-s)/2}
 off={(1,5):1,(5,1):1,(2,6):-1,(6,2):-1}
 vals=[Q(0)]*4
 for word in product(range(4),repeat=3):
  z=Q(0);v=Q(0)
  for x in range(8):
   y=x; phase=0
   for i,ch in enumerate(word):
    bit=x>>(2-i)&1
    if ch in (1,2): y^=1<<(2-i)
    if ch==2: phase+=1+2*bit
    if ch==3: phase+=2*bit
   phase%=4
   if phase%2:continue # real symmetric matrix gives imaginary trace cancellation
   sig=1 if phase==0 else -1
   if x==y:z+=sig*d.get(x,0)
   else:v+=sig*off.get((x,y),0)*b/2
  assert not(z and v)
  vals[sum(ch!=0 for ch in word)]+=z*z+v*v*(1-s*s)
 return vals
for s in [Q(i,10) for i in range(11)]:
 for u in [Q(i,20) for i in range(3,11)]:
  assert spectral(s,u)==direct(s,u)
print('88 exact direct sector checks, 5632 Pauli words')
def V(s,u):
 A=spectral(s,u)
 K=[[sum((-1)**h*comb(l,h)*comb(3-l,j-h) for h in range(max(0,j-(3-l)),min(j,l)+1)) for l in range(4)] for j in range(1,4)]
 return [sum(p*x for p,x in zip(row,A))/8 for row in K]+[Q(0)]
def residual(F,s,u,w):
 R={m:(prod(2*F[i]-1 for i in range(N) if m>>i&1)-w*V(s,u)[m.bit_count()-1]/comb(N,m.bit_count()))/(1-w) for m in range(1,16)}
 e=sum(R[m] for m in E);o=sum(R[m] for m in O)
 assert min(R.values())>0 and 0<e<1 and o>0 and 8*e*(1-e)>o*o
 return R,e,o,[R[m]/e for m in E]+[R[m]/o for m in O]
def check(F,s,u,w,weights):
 R,e,o,T=residual(F,s,u,w)
 assert all(x>=0 for x in weights) and sum(weights)==1
 assert [sum(a*b for a,b in zip(row,weights)) for row in B]==T
 bell=prod(2*x for x in F); assert 2<bell<3
 E0=sum(prod(2*F[i]-1 for i in range(4) if m>>i&1) for m in E)
 O0=sum(prod(2*F[i]-1 for i in range(4) if m>>i&1) for m in O)
 # parity witness for diagonal factor-width three: E0+O0²/(8E0)>1 and 1/2<u<1/sqrt2, v=1-2u².
 v=O0/(4*E0); assert v>Q(1,2) and v*v<Q(1,2) and E0+O0*O0/(8*E0)>1
 return R,e,o,T
F=[Q(65803603703,10**11)]*4;s=Q(9067932133466302,10**16);w=Q(9850097938101843,10**16);u=Q(3649308219131109,10**16)
R,e,o,T=residual(F,s,u,w)
f4=R[15]/e; f2=1-f4; p=(sum(R[m] for m in O if m.bit_count()==3)/o-f4/2)/f2
assert 0<p<1
typew={(1,1,2):f2*(1-p)**2,(1,3,2):f2*2*p*(1-p),(3,3,2):f2*p*p,(1,3,4):f4}
def typ(x,y): return tuple(sorted((x.bit_count(),y.bit_count())))+((x^y).bit_count(),)
counts=Counter(typ(x,y) for x,y in edges)
ww=[typew[typ(x,y)]/counts[typ(x,y)] for x,y in edges]
check(F,s,u,w,ww)
# interval F* <= upper algebraically certified at 0.658037006477
assert (2*Q(658037006477,10**12))**4>3
assert Q(658037006477,10**12)-F[0]<Q(97,10**8)
print('equal lower:',float(F[0]),'gap < 0.00000097, smallest weight',float(min(ww)))
print('positive type weights',[(k,float(v)) for k,v in typew.items()])
# rigorous open-box radius via fixed support positive affine repair.
rho=Q(1,10**16);delta=8*rho/(1-w);de=7*delta;do=8*delta
assert de<min(e,1-e)/2 and do<o/2 and o+do<2
assert 8*de+4*do<8*e*(1-e)-o*o
err=max(2*(delta+de)/e,2*(delta+do)/o)
assert Q(M)*err<min(ww)
print('open box radius',float(rho),'basis inverse infinity norm',M,'repair bound',float(Q(M)*err))
# Exact heterogeneous witnesses from rational linear solves on explicit supports, no floating solver.
cases=[([Q(659,1000),Q(657,1000),Q(657,1000),Q(657,1000)],Q(3,10)),
       ([Q(66,100),Q(657,1000),Q(657,1000),Q(657,1000)],Q(31,100))]
support=[(1,2),(1,4),(1,7),(1,8),(1,13),(1,14),(2,4),(2,7),(2,8),(4,8),(4,11),(4,13),(8,13),(11,14)]
ix=[edges.index(x) for x in support]; A=BM[:14,ix];assert A.det()!=0
for Fs,ws in cases:
 ss=Q(87,100);uu=Q(355,1000)
 R,e,o,T=residual(Fs,ss,uu,ws)
 sol=A.inv()*sp.Matrix(T[:14]);weights=[Q(0)]*28
 for j,z in zip(ix,sol):weights[j]=Q(z)
 check(Fs,ss,uu,ws,weights)
 print('heterogeneous',list(map(float,Fs)),'min positive weight',float(min(weights[j] for j in ix)))
print('PASS')
