from fractions import Fraction as F
from math import gcd,isqrt
from round400_verify_round400 import certify_rational_majorant,factorize
nodes={
2:[F(1,2)],
4:[F(4,5),F(3,10)],
8:[F(47,50),F(19,25),F(1,2),F(9,50)],
12:[F(97,100),F(89,100),F(3,4),F(57,100),F(7,20),F(3,25)],
}
majorants={K:certify_rational_majorant(K,N)[:2] for K,N in nodes.items()}
def split(m):
 d=m*m-1
 pp=[p**e for v in (m-1,m+1) for p,e in factorize(v).items()]
 z=[1]
 for p in pp:z += [x*p for x in z]
 for X in z:
  if X<m+3 or X>=3*(m-1):continue
  Y=d//X
  if any(((X+s)//2+(X+s)//2%2)*(X+Y)>=2*m*m for s in (-1,1)):continue
  R=(m*m+X+Y-1)//(X+Y)
  e=factorize(X).get(3,0)
  P=3**e
  B=(X+2)//3 if not e else (X+isqrt(4*P*P//3))//3
  yield X,Y,R,B,e
def signed_gauss(X,k,fac):
 sign=1
 for p,e in fac.items():
  if p%3==2:
   n=k;v=0
   while n%p==0:v+=1;n//=p
   if max(e-v,0)%2:sign=-sign
 return sign*X*gcd(X,k)
# Re trace 2*Re eps = s*2 if phase root 0, else -s. cos2k theta=1 if k multiple3 or phase0, else -1/2
old=new=base=ram=0;all_dims=set();new_dims=set();remain=[];checks=0;counts={K:0 for K in nodes}; extra=[];bad=[]
for m in range(4,20001,2):
 for X,Y,R,B,e in split(m):
  if R>B:base+=1;new_dims.add(m);continue
  if e:ram+=1;new_dims.add(m);continue
  M=(X+2)//3
  oldresult=False
  for K,(D,A) in majorants.items():
   if 6*D*m*(X-M)>4*(A[0]*X*X+sum(abs(A[k])*X*gcd(k,X) for k in range(1,K+1)))-2*D:oldresult=True
  old+=oldresult
  s=1 if X%3==1 else -1
  fac=factorize(X)
  state=[]
  for r in (0,1):
   mt=(X+(2*s if r==0 else -s))//3
   assert 3*mt==X+(2*s if r==0 else -s)
   passed=[]
   for K,(D,A) in majorants.items():
    # sum cos majorant scaled by 2D
    moment=2*A[0]*X*X+sum(A[k]*signed_gauss(X,k,fac)*(2 if r==0 or k%3==0 else -1) for k in range(1,K+1))
    # subtract exact |Re eps| = 1 or 1/2
    bound=moment-D*(2 if r==0 else 1)
    ok=3*D*m*(X-mt)>bound
    if ok:passed.append(K)
    checks+=1
   state.append(passed)
  allpass=all(state)
  if oldresult and not allpass:bad.append((m,X))
  new+=allpass
  if allpass:
   new_dims.add(m)
   for K in nodes:
    if all(K in a for a in state):counts[K]+=1
   if not oldresult:extra.append((m,X))
  else:remain.append((m,X,Y,state))
print('baseline',base,'ram',ram,'old unram',old,'signed unram',new,'counts',counts,'lost',len(bad),'extra',len(extra),'total',base+ram+new,'dimension at least1',len(new_dims),'remaining',len(remain),'checks',checks)
print('new examples',extra[:30],'first surviving',remain[:10])
