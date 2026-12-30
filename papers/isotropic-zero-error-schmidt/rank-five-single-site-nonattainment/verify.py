from fractions import Fraction as Q
from math import comb
checks=0
def ck(v):
 global checks
 assert v
 checks+=1
b=Q(9,8); c=Q(87,20); p=1+b; K=4*c*p/(p+c); a=(c-p)/(p+c)
M=37-3*b-K; d=Q(17,5000); M1=M-d
ck(M==Q(57839,2072)); ck(a==Q(89,259)); ck(0<a<Q(1,2))
C1=8*p-4*(b*b-1); C2=8*p-2*K-8*(b*b-1)
ck(C1>0); ck(C2>0)
# 1/4 branch, outward rational sqrt inequalities.
z2=d/C1; dr=d/K
s=Q('.02292'); u=Q('.06902') # sqrt(8*dr)
ck(s*s>d/(p+c));ck(u*u>8*dr)
q=Q('.0467');ck(s+a*u<q)
t=Q('.01598');ck(t*t>(d/8+2*(b-1)*z2)/(3-b))
drs=Q('.02442');ck(drs*drs>dr)
rho=Q('.0404');ck(t+drs<=rho)
e=Q('.0265');ck(e*e>(16*z2+q*q)/8)
L=Q('.0366');ck(8*(rho+e)**2+e*e<L)
ck(2*L+q<Q('.12')<a)
# 2/3 branch.
z2=d/C2;e1=6*z2+d/K
e1s=Q('.08064');ck(e1s*e1s>e1)
g=2-2*e1s;ck(g>0)
s0=e1/(2*g);s0s=Q('.04207');ck(s0s*s0s>s0)
t=Q('.02213');ck(t*t>(d/8+4*(b-1)*z2)/(3-b))
ck((t+s0s)**2<1)
q2=s+4*(t+s0s)+4*a*s0s;ck(q2<Q('.338')<a)
# Independently check exact integer identities for the 3-vertex subspace.
from itertools import product
from math import gcd
# Rational/Gaussian rank-one complement |v><v| at normalized Gaussian integer v.
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def conj(x):return (x[0],-x[1])
def abs2(x):return x[0]**2+x[1]**2
support=(0,1,2)
# exact 27 weight-3 words, each local X,Y,Z; compute tr for S0 minus normalized vv*.
paulis=list(product('XYZ',repeat=3))
def act(w,j):
 ph=(1,0); k=j
 for n,ch in enumerate(reversed(w)):
  bit=(j>>n)&1
  if ch=='Z':ph=mul(ph,(-1 if bit else 1,0))
  elif ch=='X':k^=1<<n
  else:ph=mul(ph,(0,-1 if bit else 1));k^=1<<n
 return k,ph
def trace_num(v,w,norm):
 out=(0,0)
 for j in support:
  k,ph=act(w,j)
  if k not in support:continue
  if j==k:out=add(out,(norm*ph[0],norm*ph[1]))
  out=add(out,mul((-1,0),mul(conj(v[k]),mul(ph,v[j]))))
 ck(out[1]==0)
 return out[0]
vecs=list(product(range(-1,2),repeat=2))
for v in product(vecs,repeat=3):
 n=sum(map(abs2,v))
 if n==0:continue
 qv=[]
 for w in paulis:
  z=Q(trace_num(v,w,n),n)
  if w==('Z','Z','Z'):z+=a
  qv.append(z)
 ck(sum(i*i for i in qv)>=a*a+4*(1-a)*Q(abs2(v[0]),n))
# inherited bounds independent of updated cap.
ck(36-4*b-c<M1);ck(18<M1)
ck((M1-2-2*Q(6,5)**2)**2>512 and M1>2+2*Q(6,5)**2)
ck(26+2*Q(4,5)**2<M1);ck(Q(160867,5800)<M1)
ck(Q('27.91')<M1 and Q('27.9')<M1 and 36-9*b<M1 and 32-c<M1)
# exact Bell-weight transfer, monotonic bracket.
l=Q(1612,10**6); h=Q(819,10**6); v=[0,1,0,-b,-c]
w=[1+l*(x-M1/80)+h*((j==0)-Q(5,16)) for j,x in enumerate(v)]
ck(min(w)>0)
coef=[-1/w[4-i]+(Q(16,5) if i==4 else 0) for i in range(5)]
ck(all(coef[i+1]>coef[i] for i in range(4)))
f=Q('.747674390610');ck(f**4<Q(5,16)<(f+Q(1,10**12))**4)
for eps,lower in [('0','.000612'),('.0000001','.000304'),('.00000015','.000150'),('.00000018','.0000579'),('.000000198','.0000025')]:
 F=f-Q(eps)
 bracket=Q(16,5)*F**4-sum(Q(comb(4,j))*F**(4-j)*(1-F)**j/w[j] for j in range(5))
 ck(5*min(w)*bracket/(l*(1+c))>Q(lower))
 print(eps,lower,float(5*min(w)*bracket/(l*(1+c))))
print('PASS',checks,'exact comparisons; 728 Gaussian-integer complements')
