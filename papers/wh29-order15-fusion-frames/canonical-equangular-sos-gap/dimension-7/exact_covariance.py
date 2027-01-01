from itertools import product
checks=0
for p,Fs in [(7,[(0,6,1,6)]),(13,[(0,12,1,12),(3,3,10,6),(0,12,1,0)])]:
 inv2=pow(2,-1,p)
 for a,b,c,d in Fs:
  assert (a*d-b*c)%p==1
  ib=pow(b,-1,p)
  u=lambda x,y:inv2*ib*(d*x*x-2*x*y+a*y*y)%p
  # U D(m,n) = D(m',n') U, actual entry exponents exact.
  for m,n,x,y in product(range(p),repeat=4):
   mp=(a*m+b*n)%p;np=(c*m+d*n)%p
   lhs=(u(x,y+m)+inv2*m*n+n*y)%p
   rhs=(u(x-mp,y)+inv2*mp*np+np*(x-mp))%p
   assert lhs==rhs,(p,a,b,c,d,m,n,x,y,lhs,rhs)
   checks+=1
print(checks,'exact finite-field covariance identities PASS')
for p in (7,13):
 seen=set()
 orbs=[]
 for a,b in product(range(p),repeat=2):
  if (a,b)==(0,0) or (a,b) in seen: continue
  o=set()
  for _ in range(3):
   o|={(a,b),((-a)%p,(-b)%p)}
   a,b=(-b)%p,(a-b)%p
  assert len(o)==6 and seen.isdisjoint(o)
  seen|=o
  orbs.append(o)
 assert len(seen)==p*p-1
 print(p,len(orbs),'disjoint six-point orbits PASS')
