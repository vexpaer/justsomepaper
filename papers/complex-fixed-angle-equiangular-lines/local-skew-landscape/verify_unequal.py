from interval import *
from itertools import permutations
# 14-dimensional interval AD; constants are always lifted before operations.
n=14
class AD:
 def __init__(self,x,dx=None):
  self.x=I(x);self.dx=[I(0)]*n if dx is None else dx
 def __add__(a,b):
  b=b if isinstance(b,AD) else AD(b);return AD(a.x+b.x,[x+y for x,y in zip(a.dx,b.dx)])
 __radd__=__add__
 def __neg__(a):return AD(-a.x,[-x for x in a.dx])
 def __sub__(a,b):return a+-lift(b)
 def __rsub__(a,b):return lift(b)+-a
 def __mul__(a,b):
  b=lift(b);return AD(a.x*b.x,[x*b.x+a.x*y for x,y in zip(a.dx,b.dx)])
 __rmul__=__mul__
 def __truediv__(a,b):
  b=lift(b);return AD(a.x/b.x,[(x*b.x-a.x*y)/(b.x*b.x) for x,y in zip(a.dx,b.dx)])
 def __rtruediv__(a,b):return lift(b)/a
def lift(x):return x if isinstance(x,AD) else AD(x)
t=F(17,4);a=(t-12/t)/2;y=I(a*(2-a)).sqrt();b=6/t
edges=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
re0=[I(1-a)]*3+[I(-1)]*3;im0=[y,-y,y,I(0),I(0),I(0)]
def det3(A):
 return sum((A[0][p[0]]*A[1][p[1]]*A[2][p[2]]*(-1 if sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2 else 1) for p in permutations(range(3))),AD(0))
def data(z,p2,p3):
 R=[[AD(t if i==j else 0) for j in range(4)] for i in range(4)];Y=[[AD(0) for j in range(4)] for i in range(4)];p=[z[6],lift(p2),lift(p3),AD(b)]
 for l,(i,j) in enumerate(edges):
  x=z[l];c=((1-x*x)*re0[l]-2*x*im0[l])/(1+x*x);s=((1-x*x)*im0[l]+2*x*re0[l])/(1+x*x)
  R[i][j]=R[j][i]=c-1;Y[i][j]=s;Y[j][i]=-s
 f=[sum((x*w for x,w in zip(r,p)),AD(0)) for r in R+Y[:3]]
 v=[Y[1][2],-Y[0][2],Y[0][1]]
 d=det3([r[:3] for r in R[:3]]);kap=sum((v[i]*R[i][j]*v[j] for i in range(3) for j in range(3)),AD(0))/d
 return R,Y,p,f,kap
def build(z):
 w=[AD(x,[I(i==j) for j in range(n)]) for i,x in enumerate(z)]
 A=data(w[:7],F(1001,1000),F(1002,1000));B=data(w[7:14],F(1003,1000),F(1006,1000))
 fs=A[3]+B[3]
 return A,B,[f.x for f in fs],[f.dx for f in fs]
cert=json.load(open('unequal.json'));c=[F(s) for s in cert['center']];r=F(cert['radius']);C=[[I(F(x)) for x in row] for row in cert['inverse']]
A,B,_,J=build([I(x-r,x+r) for x in c])
f=build([I(x) for x in c])[2]
err=mm(C,[[x] for x in f]);Jerr=madd(eye(n),mscale(mm(C,J),I(-1)))
m=max(sum(x.norm() for x in row) for row in Jerr);e=max(x[0].norm() for x in err)
assert m<F(1,2) and e+m*r<r
print('14-dim contraction',float(m),'residual',float(e),'radius',float(r))
def factor(A):
 R,Y,p=[[x.x for x in row] for row in A[0]],[[x.x for x in row] for row in A[1]],[x.x for x in A[2]]
 L=chol([r[:3] for r in R[:3]]);Li=inv_lower(L)
 K=mm(mm(Li,[r[:3] for r in Y[:3]]),tr(Li))
 axis=[K[1][2],-K[0][2],K[0][1]];kap=sum((x*x for x in axis),I(0))
 assert 0<kap.lo() and kap.hi()<1
 X=L+[[(-sum((p[i]*L[i][j] for i in range(3)),I(0)))/p[3] for j in range(3)]]
 assert all((p[i]-p[j]).l*(p[i]-p[j]).u>0 for i,j in edges)
 assert all(Y[i][j].l*Y[i][j].u>0 for i,j in edges)
 return R,Y,p,X,axis,kap
R,Y,p,X,ax,k=factor(A);Rp,Yp,pp,Xp,bx,kp=factor(B)
# Strictly distinct normalized skew magnitudes are certified by disjoint intervals.
assert k.lo()>kp.hi()
av=[x/k.sqrt() for x in ax];bv=[x/kp.sqrt() for x in bx]
cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
v=cross(bv,av);d=sum((a*b for a,b in zip(av,bv)),I(0));assert d.lo()>0
W=[[I(0),-v[2],v[1]],[v[2],I(0),-v[0]],[-v[1],v[0],I(0)]]
Q=madd(madd(eye(3),W),mscale(mm(W,W),1/(1+d)))
P=[[a*b for b in av] for a in av]
S=madd(mscale(madd(eye(3),mscale(P,I(-1))),((1-k.sqrt())*(1+kp.sqrt())).sqrt()),mscale(P,I(-1)))
C0=mm(mm(mm(X,S),Q),tr(Xp));D2=[[x*x for x in row] for row in C0]
H=[R[i]+mscale(D2,I(F(-1,2)))[i] for i in range(4)]+[mscale(tr(D2),I(F(-1,2)))[i]+Rp[i] for i in range(4)]
V=[[I(int(i==j)-int(i==7)) for j in range(7)] for i in range(8)]
G=mm(mm(tr(V),H),V);Ld=chol(G)
assert all(p[3].lo()>p[i].hi() and pp[3].lo()>pp[i].hi() for i in range(3))
assert all((p[i]-pp[j]).l*(p[i]-pp[j]).u>0 for i in [1] for j in range(4))
print('kernel weights A',p,'B',pp,'kappa²',k,kp)
print('all mixed real-core pivots',[float((Ld[i][i]*Ld[i][i]).lo()) for i in range(7)])
print('A≠B even up to permutation and conjugation; strictly unequal normalized skew. PASS')
