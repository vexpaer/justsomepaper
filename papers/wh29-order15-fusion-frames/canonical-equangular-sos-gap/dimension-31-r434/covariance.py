from itertools import product
p=31
FZ=((0,30),(1,30));FT=((3,22),(9,25));K=((0,30),(1,0));FJ=((0,1),(1,0))
def mm(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2))%p for j in range(2))for i in range(2))
def pw(A,k):
 R=((1,0),(0,1))
 for _ in range(k):R=mm(R,A)
 return R
def mv(A,w):return tuple(sum(A[i][j]*w[j] for j in range(2))%p for i in range(2))
assert len({pw(FT,i) for i in range(30)})==30
assert pw(FT,5)==tuple(tuple(-a%p for a in row)for row in FZ)
for F in (FZ,FT):
 assert mm(mm(FJ,F),FJ)==pw(F,2 if F==FZ else 29)
cnt=0
for F in (FZ,FT,K):
 a,b=F[0];c,d=F[1];half=pow(2,-1,p);ib=pow(b,-1,p)
 def ex(x,y):return half*ib*(d*x*x-2*x*y+a*y*y)%p
 E=[[ex(x,y) for y in range(p)]for x in range(p)]
 for u,v in product(range(p),repeat=2):
  up,vp=mv(F,(u,v))
  for x,y in product(range(p),repeat=2):
   assert (E[x][(y+u)%p]+half*u*v+v*y-E[(x-up)%p][y]-vp*x+half*up*vp)%p==0
   cnt+=1
print('Exact covariance exponent identities:',cnt)
