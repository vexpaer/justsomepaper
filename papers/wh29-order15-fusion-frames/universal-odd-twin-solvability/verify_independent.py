from math import gcd,isqrt
count=0
def ck(x):
 global count
 assert x
 count+=1
def w(p,e): return p**(e-1)*((2*e+1)*p-2*e if p%3==1 else (p if e%2==0 else p+2))
def factors(t):
 p=2
 while p*p<=t:
  if t%p==0:
   e=0
   while t%p==0: t//=p;e+=1
   yield p,e
  p+=1
 if t>1: yield t,1
for p in range(5,10000,2):
 if any(p%q==0 for q in range(2,isqrt(p)+1)):continue
 for e in range(1,8):
  v=w(p,e)
  ck(400*v*v<441*p**(3*e) if (p,e)==(7,1) else 25*v*v<16*p**(3*e))
  if p==5 or p%5 in (1,4):ck(9*v*v<4*p**(3*e))
for t in range(5,200000,2):
 if t%3==0:continue
 W=1
 for p,e in factors(t): W*=w(p,e)
 m=max(4,2*((isqrt(t)+2)//2))
 ck(t<m*m)
 ck(W-1<(t-1)*m)
# direct stratum counts independent from source, including exceptional 7 and split 13,19
for p,e in [(5,1),(5,2),(7,1),(7,2),(11,1),(13,1),(13,2),(19,1),(19,2),(23,1)]:
 n=p**e; a=b=0
 for x in range(n):
  for y in range(n):
   z=(x*x+x*y+y*y)%n
   a+=z==0;b+=(z!=0 and z%(n//p)==0)
 ck((p-1)*a+b==(p-1)*w(p,e))
print('Independent exact checks:',count)
