from itertools import product
n=0
def ck(v):
 global n
 assert v;n+=1
# Fp^2 with non-square g, conjugation (a,b)->(a,-b).
for p in (5,13,17,29,37,41):
 g=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
 def mul(x,y):return ((x[0]*y[0]+g*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
 def sub(x,y):return ((x[0]-y[0])%p,(x[1]-y[1])%p)
 def conj(x):return (x[0],-x[1]%p)
 T=[(u,v) for u,v in product(range(p),repeat=2) if (u*u-g*v*v)%p==1]
 ck(len(T)==p+1)
 for x,y in product(T,repeat=2):
  numer=mul(mul(sub((1,0),x),sub((1,0),y)),sub(x,y))
  z=mul(numer,conj(mul(x,y)))
  # numerator /(delta*x*y), inverse delta=(0,1/g)
  h=mul(z,(0,pow(g,-1,p)))
  a,b=x;c,d=y
  ck(h==(2*(a*d-c*b+b-d)%p,0))
  ck((h[0]==0)==(x==(1,0) or y==(1,0) or x==y))
  ck(h==conj(h))
 # q congruent 1 mod 4; exact scalar bound via square comparison
 if p>=9:ck((p-1)*(p-9)>=0)
print('PASS',n,'exact descent and scalar checks')
