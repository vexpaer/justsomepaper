"""Exact integer verification of the paired Walsh identities and component squares."""
import itertools,random
import numpy as np
PRIM={2:0b111,3:0b1011,4:0b10011,5:0b100101}
def mul(x,y,m):
 z=0
 while y:
  if y&1:z^=x
  y>>=1;x<<=1
  if x&(1<<m):x^=PRIM[m]
 return z
def apply(a,M,m):
 mask=(1<<m)-1; x,y=a&mask,a>>m
 s,t=M
 return (mul(s,x,m)^mul(t,y,m)) | (mul(s,y,m)<<m)
def signs(m,M):
 L=1<<(2*m)
 return np.array([[(-1)**((a&apply(b,M,m)).bit_count()%2) for b in range(L)] for a in range(L)],dtype=np.int64)
def rank(m,M):
 images={apply(b,M,m) for b in range(1<<(2*m))}
 return len(images).bit_length()-1
checks=0
for m in (2,3,4,5):
 # Each pair uses same diagonal coefficient and independent shear coefficient.
 params=[(1<<j,t) for j in range(m) for t in (0,1<<j)]
 masks=range(1,1<<len(params))
 for mask in masks:
  s=t=0
  for j,(a,b) in enumerate(params):
   if mask>>j&1:s^=a;t^=b
  assert (s,t)!=(0,0)
  assert rank(m,(s,t))==(2*m if s else m)
  checks+=2
 if m<=3:
  L=1<<(2*m)
  mats=[signs(m,p) for p in params]
  I=np.eye(L,dtype=np.int64)
  for j in range(m):
   X,Y=mats[2*j:2*j+2]
   for Z in [X,Y]:
    assert np.array_equal(Z@Z.T,L*I);checks+=L*L
   assert np.array_equal(X.T@Y,Y.T@X);checks+=L*L
   assert np.array_equal((X.T@Y)@(X.T@Y),L*L*I);checks+=L*L
   # Realification of (X+iY)/sqrt(2L) is orthogonal.
   W=np.block([[X,-Y],[Y,X]])
   assert np.array_equal(W@W.T,2*L*np.eye(2*L,dtype=np.int64));checks+=4*L*L
  for mask in masks:
   T=np.ones((L,L),dtype=np.int64);s=t=0
   for j,(a,b) in enumerate(params):
    if mask>>j&1:T*=mats[j];s^=a;t^=b
   assert np.array_equal(T,signs(m,(s,t)));checks+=L*L
   G=T@T.T;r=rank(m,(s,t));bottom=L//(1<<r)
   assert set(np.unique(G))<={0,L};checks+=1
   assert np.all(np.sum(G!=0,axis=1)==bottom);checks+=L
   assert np.array_equal(G@G,L*bottom*G);checks+=L*L
# Exact plane identity, including mixed row contractions.
rng=random.Random(1908)
for _ in range(12000):
 a,b,c,d=[rng.randint(-1000,1000) for j in range(4)]
 u=a*c+b*d;v=a*d-b*c
 assert u*u+v*v==(a*a+b*b)*(c*c+d*d);checks+=1
 # paired matrix coefficient square contributes constant when row lengths are fixed
 assert (a*c+b*d)**2+(-a*d+b*c)**2==(a*a+b*b)*(c*c+d*d);checks+=1
 # Inner product of a row and its 90-degree rotation
 assert a*b-b*a==0;checks+=1
 # orthogonal rotation with 3-4-5 rational cosine/sine
 assert (3*a-4*b)**2+(4*a+3*b)**2==25*(a*a+b*b);checks+=1
print(f"PASS: {checks:,} exact integer assertions/entries (Walsh ranks, involutions, realification, parity products, and component squares)")
H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],dtype=object)
ij=[(1,2),(0,2),(0,1)]
def det3(M):
 return sum((1 if p in [(0,1,2),(1,2,0),(2,0,1)] else -1)*M[0,p[0]]*M[1,p[1]]*M[2,p[2]] for p in itertools.permutations(range(3)))
count=0
for _ in range(2000):
 w,x,y,z=[rng.randint(-50,50) for j in range(4)]
 d=w*w+x*x+y*y+z*z
 if not d:continue
 N=np.array([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]],dtype=object)
 assert np.array_equal(N@N.T,d*d*np.eye(3,dtype=object));count+=9
 C=2*H@N@H.T; D=C*C
 M=np.array([[N[i,a]*N[j,b]+N[i,b]*N[j,a] for a,b in ij] for i,j in ij],dtype=object)
 assert np.array_equal(H.T@D@H,128*M);count+=9
 T=d**4*np.eye(3,dtype=object)-M.T@M
 assert det3(T)==0;count+=1
 for r in range(3):
  assert T[r,r]>=0;count+=1
  for s in range(r):
   assert T[r,r]*T[s,s]-T[r,s]**2>=0;count+=1
print(f"PASS: {count:,} exact tetrahedral compression and spectral-bound entries; total {checks+count:,}")
