from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def exact_rowbound(n,A,q,ell=3,diagzero=True):
 assert ell==3
 m=n-1 if diagzero else n;best=None
 def g(x):return x**3-A*x*x
 def test(k,p,h,u,v):
  nonlocal best
  if not(0<=u<=q and 0<=v<=q and k*q+p*u+h*v==1):return
  z=k*g(q)+p*g(u)+h*g(v)
  if best is None or z>best:best=z
 for k in range(m+1):
  S=1-k*q
  if S<0:continue
  for p in range(m-k+1):
   if p:test(k,p,0,S/p,F(0))
   elif S==0:test(k,0,0,F(0),F(0))
   for h in range(1,m-k-p+1):
    if not p:continue
    # two distinct positive critical values satisfy u+v=2A/3
    c=F(2,3)*A
    if p==h:
     if S==p*c:test(k,p,h,c/2,c/2)
    else:
     u=(S-h*c)/(p-h);v=c-u
     test(k,p,h,u,v)
 assert best is not None
 return best
if __name__=='__main__':
 n=13;q=F(3,n-3)
 for x in [F(1,10),F(15,100),F(2,10),F(22,100),F(24,100),F(26,100),F(28,100),q]:
  B=exact_rowbound(n,x,q)
  print(float(x),float(B),float(x*F(14,100)+B))
