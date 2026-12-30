"""Independent integer checks of the twin kernel and parity implications.
The analytic proofs are not replaced by finite tests."""
from math import gcd
from itertools import product
count=0
def ck(x):
 global count
 assert x
 count+=1
def factors(n):
 ps=[]; p=2
 while p*p<=n:
  if n%p==0:
   v=1
   while n%p==0:n//=p;v*=p
   ps.append((p,v))
  p+=1
 if n>1:ps.append((n,n))
 return ps
def primes(n):return [x for x in range(3,n+1,2) if factors(x)==[(x,x)]]
Q=primes(251)
for m in range(4,10002,2):
 A,B=m-1,m+1; d=A*B
 ck(gcd(A,B)==1 and d+1==m*m)
 ck((A-1)//2<m//2==(A+1)//2 and (B+1)//2==m//2+1)
 ck(m%2==0 and (m+1)%2==1)
 for C in (A,B):
  fs=factors(C)
  # prime-to-characteristic M bound, for increasing q; maximum at 3.
  ck((C+2)//3<=m//2)
  for q in Q:
   if C%q:ck((C+q-1)//q<=m//2)
   ck(q*q%4==1) # rational modulus square q²/4 not integral
  if len(fs)>1:
   ck(C>=15 and 14*C<=15*(C-1))
   for q,P in fs:
    T=C//P
    ck(15*(T+q-1)<=7*q*T)
   # every proper actual support C0 is smaller than its complement by more than 2
   for mask in range(1,(1<<len(fs))-1):
    C0=1
    for i,(_,P) in enumerate(fs):
     if (mask>>i)&1:C0*=P
    ck(C0<=B//3 and d//C0>C0+2)
  else:
   p,P=fs[0]
   if p==P:ck(2<=m//2)
   elif p==3:ck(C>=9 and C//3+1<=(C-1)//2<=m//2)
   else:ck(p>=5) # use cited top congruence exclusion
  if m==4 and C==5:ck(3*4!=8)
  else:ck(C+3<2*m)
 # earlier rank-2 absent-type product equality: distinct odds >=m-1
 for u in range(m-1,m+20,2):
  for v in range(u+2,m+22,2):
   ck(u*v>=d and (u*v==d)==(u==A and v==B))
 # order cap numerical congruence: if q interior and q=±m mod 2s then s<m
 s=2
 while s<=2*m:
  ck(((m-2*s)>-m)==(s<m));s*=2
# Weyl CRT phase and parity trace, independently testing composite pairs
for A,B in [(3,5),(5,7),(7,9),(9,11),(15,17),(21,23)]:
 d=A*B
 for a,b,c,e in product(range(min(A,5)),range(min(A,5)),range(min(B,5)),range(min(B,5))):
  x=next(z for z in range(d) if z%A==a and z%B==c)
  y=(B*b+A*e)%d
  ck((pow(2,-1,d)*x*y-B*pow(2,-1,A)*a*b-A*pow(2,-1,B)*c*e)%d==0)
 for n in (A,B):
  for a,b in product(range(n),repeat=2):
   x=(-pow(2,-1,n)*a)%n
   ck((pow(2,-1,n)*a*b+x*b)%n==0)
print("Exact supplementary assertions:",count)
