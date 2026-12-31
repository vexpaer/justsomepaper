from fractions import Fraction as F
from math import isqrt
from itertools import product
import json
D=10**30
def fl(x):return x.numerator*D//x.denominator
def ce(x):return -fl(-x)
class I:
 def __init__(self,a,b=None,raw=False):
  if isinstance(a,I):self.l,self.u=a.l,a.u;return
  if raw:self.l,self.u=a,b;return
  self.l=fl(F(a));self.u=ce(F(a if b is None else b))
 def __add__(a,b):
  b=I(b);return I(a.l+b.l,a.u+b.u,True)
 __radd__=__add__
 def __neg__(a):return I(-a.u,-a.l,True)
 def __sub__(a,b):return a+-I(b)
 def __rsub__(a,b):return I(b)+-a
 def __mul__(a,b):
  b=I(b);z=[x*y for x,y in product((a.l,a.u),(b.l,b.u))]
  return I(min(z)//D,-(-max(z)//D),True)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I(b);assert b.l*b.u>0,(b.l,b.u)
  x=[F(D*v,w) for v,w in product((a.l,a.u),(b.l,b.u))]
  return I(min(x).__floor__(),max(x).__ceil__(),True)
 def __rtruediv__(a,b):return I(b)/a
 def sqrt(a):
  assert a.l>=0
  return I(isqrt(a.l*D),isqrt(a.u*D)+1,True)
 def norm(a):return F(max(abs(a.l),abs(a.u)),D)
 def lo(a):return F(a.l,D)
 def hi(a):return F(a.u,D)
 def __repr__(a):return f'[{float(a.lo()):.12g},{float(a.hi()):.12g}]'
def zero(n,m):return [[I(0) for _ in range(m)] for _ in range(n)]
def eye(n):return [[I(i==j) for j in range(n)] for i in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum((x*y for x,y in zip(a,b)),I(0)) for b in tr(B)] for a in A]
def mscale(A,c):return [[c*x for x in a] for a in A]
def madd(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def chol(A):
 n=len(A);L=zero(n,n)
 for i in range(n):
  for j in range(i+1):
   z=A[i][j]-sum((L[i][k]*L[j][k] for k in range(j)),I(0))
   if i==j:
    assert z.lo()>0;L[i][j]=z.sqrt()
   else:L[i][j]=z/L[j][j]
 return L
def inv_lower(L):
 n=len(L);X=zero(n,n)
 for j in range(n):
  for i in range(j,n):X[i][j]=(I(i==j)-sum((L[i][k]*X[k][j] for k in range(j,i)),I(0)))/L[i][i]
 return X
t=F(17,4);a=(t-12/t)/2;y=I(a*(2-a)).sqrt();b=6/t
edges=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
re0=[I(1-a)]*3+[I(-1)]*3;im0=[y,-y,y,I(0),I(0),I(0)]
# exact target weights (p4 fixed as at apex)
u=F(1,1000);v=F(2,1000)
def build(z):
 R=zero(4,4);Y=zero(4,4);p=[z[6],I(1+u),I(1+v),I(b)];ss=[];cc=[]
 for i in range(4):R[i][i]=I(t)
 for k,(i,j) in enumerate(edges):
  x=z[k];den=1+x*x
  c=(re0[k]*(1-x*x)-2*im0[k]*x)/den
  s=(im0[k]*(1-x*x)+2*re0[k]*x)/den
  R[i][j]=R[j][i]=c-1;Y[i][j]=s;Y[j][i]=-s
  cc.append(c);ss.append(s)
 f=mm(R,[[w] for w in p])+mm(Y[:3],[[w] for w in p])
 J=zero(7,7)
 for k,(i,j) in enumerate(edges):
  dr=-2*ss[k]/(1+z[k]*z[k]);dy=2*cc[k]/(1+z[k]*z[k])
  J[i][k]=dr*p[j];J[j][k]=dr*p[i]
  if i<3:J[4+i][k]=dy*p[j]
  if j<3:J[4+j][k]=-dy*p[i]
 for i in range(4):J[i][6]=R[i][0]
 for i in range(3):J[4+i][6]=Y[i][0]
 return R,Y,p,[f[0] for f in f],J
cert=json.load(open('explicit.json'))
center=[F(v) for v in cert['center']]
C=[[I(F(v)) for v in row] for row in cert['inverse']]
rad=F(cert['radius']);box=[I(x-rad,x+rad) for x in center];R,Y,p,_,J=build(box)
f0=build([I(x) for x in center])[3];err=mm(C,[[x] for x in f0])
jerr=madd(eye(7),mscale(mm(C,J),I(-1)))
m=max(sum(x.norm() for x in row) for row in jerr);e=max(row[0].norm() for row in err)
assert m<F(1,2) and e+m*rad<rad
print('contraction',float(m),'center residual',float(e),'radius',float(rad))
# p distinct and all Y edges nonzero
assert all((p[i]-p[j]).l*(p[i]-p[j]).u>0 for i,j in edges)
assert all(Y[i][j].l*Y[i][j].u>0 for i,j in edges)
# normalized skew and real cross for any exact root in the box
L=chol([r[:3] for r in R[:3]]);Lin=inv_lower(L);K=mm(mm(Lin,[r[:3] for r in Y[:3]]),tr(Lin))
axis=[K[1][2],-K[0][2],K[0][1]];kap=sum((x*x for x in axis),I(0));assert kap.lo()>0 and kap.hi()<1
P=[[x*z/kap for z in axis] for x in axis];O=madd(mscale(madd(eye(3),mscale(P,I(-1))),(1-kap).sqrt()),mscale(P,I(-1)))
X=L+[[(-sum((p[i]*L[i][j] for i in range(3)),I(0)))/p[3] for j in range(3)]]
C0=mm(mm(X,O),tr(X));Q=[[x*x for x in row] for row in C0]
H=[R[i]+mscale(Q,I(F(-1,2)))[i] for i in range(4)]+[mscale(tr(Q),I(F(-1,2)))[i]+R[i] for i in range(4)]
V=[[I(int(i==j)-int(i==7)) for j in range(7)] for i in range(8)]
G=mm(mm(tr(V),H),V);Ld=chol(G)
print('kernel weights',p,'phase skew',[Y[i][j] for i,j in edges],'kappa²',kap)
print('Cholesky pivots',[float((Ld[i][i]*Ld[i][i]).lo()) for i in range(7)])
assert all(p[i].lo()>=F(cert['p_bounds'][i][0]) and p[i].hi()<=F(cert['p_bounds'][i][1]) for i in range(4))
print('all root and positivity interval assertions PASS')
