# Use the rational interval definitions and local model, independent numeric proposal only.
exec(open('certificate.py').read().split('certify(F(')[0])
import numpy as np
def bound(U,rg):
 t=I(t2(I(U.l)).l,t2(I(U.h)).h)
 R,Y,l,X,k=e2(U,t)
 cp=(1-rg**2)/(1+rg**2);sp=2*rg/(1+rg**2);O=[[cp,sp],[-sp,cp]]
 D=[[(l[i]*l[j])**2+(1-k**2)*sum(X[i][a]*O[a][b]*X[j][b] for a,b in product(range(2),repeat=2))**2 for j in range(4)] for i in range(4)]
 G=[[C(R[i][j],Y[i][j]) if i<4 and j<4 else C(R[i-4][j-4],-Y[i-4][j-4]) if i>=4 and j>=4 else C(-D[i][j-4]/2) if i<4 else C(-D[j][i-4]/2) for j in range(8)] for i in range(8)]
 A=[[G[i][j]-G[i][7]-G[7][j]+G[7][7] for j in range(7)] for i in range(7)]
 v=np.array([[float((a.r.l+a.r.h)/2)+1j*float((a.i.l+a.i.h)/2) for a in row] for row in A])
 vals,vecs=np.linalg.eigh(v);q=[C(F(round(x.real*10**6),10**6),F(round(x.imag*10**6),10**6)) for x in vecs[:,0]]
 return sum((q[i].conj()*A[i][j]*q[j]).r for i,j in product(range(7),repeat=2))
def cover(U):
 stack=[I(0,1)];cnt=0;m=-10000;depth=0
 while stack:
  r=stack.pop();cnt+=1;z=bound(U,r)
  if z.h<0:m=max(m,z.h);continue
  if r.h-r.l<F(1,2**16):raise RuntimeError((r,z))
  mid=(r.l+r.h)/2;stack.extend([I(r.l,mid),I(mid,r.h)])
 print('self rotation obstruction',U,'nodes',cnt,'upper witness',float(m))
for lo,hi in [('1.24334666','1.24334667'),('1.42830404','1.42830405')]:cover(I(lo,hi))
