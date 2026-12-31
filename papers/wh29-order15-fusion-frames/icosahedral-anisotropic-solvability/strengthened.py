from itertools import combinations,product
from math import gcd
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def factor(n):
 out=[];p=2
 while p*p<=n:
  if n%p==0:
   P=1
   while n%p==0:n//=p;P*=p
   out.append((p,P))
  p+=1
 if n>1:out.append((n,n))
 return tuple(out)
def divs(f):
 a=[1]
 for p,P in f:a+=[x*P for x in a]
 return a
def orbit(A,m,q):
 v=A*q-m
 base=A*A-1
 if A%5==0:return any((v-24*s)%120==0 and (base-24-(v-24*s))%240==0 and abs(v-24*s)<=base-24 for s in (-1,1))
 return v%120==0 and (base-v)%240==0 and abs(v)<=base
def parity_options(A,B,m,T):
 e=1 if T%4==1 else -1
 if A%5==0:A,B=B,A # free side always
 assert gcd(A,240)==1
 r=((m+A*A-1)*pow(A,-1,240))%240
 lo=max(-m+2,(m-(A*A-1)+A-1)//A)
 hi=min(m-2,(m+(A*A-1))//A)
 x=lo+(r-lo)%240
 out=[]
 for q in range(x,hi+1,240):
  assert q%2==0 and orbit(A,m,q)
  if orbit(B,m,e*q):out.append(q)
 return A,B,out
count=Counter(); survivors=[]; first={}; checks=0; examples=[]; anis_examples=[]; twin_total=0; twin_pass=0; lowpass=0
for m in range(4,20001,2):
 d=m*m-1; f=factor(m-1)+factor(m+1); f5=[(p,P) for p,P in f if p%5 in (1,4) or (p,P)==(5,5)]
 survive0=survive1=survive2=survive3=False
 for T in divs(f5):
  if T<=m+1:continue
  U=d//T
  assert T*U==d and gcd(T,U)==1
  # original bound and signed parity obstruction
  D=(T+(178 if T%5==0 else 119))//120
  if D*(T+U)<m*m:continue
  e=1 if T%4==1 else -1
  if not orbit(T,m,e*m):continue
  if T==d and m<122:continue
  survive0=True
  D=(T+(148 if T%5==0 else 119))//120
  if D*(T+U)<m*m:continue
  survive1=True
  ft=[(p,P) for p,P in f5 if T%P==0]
  valid=True; anis=True; qsets={}
  for A in divs(ft):
   if A<=1 or A>=T:continue
   B=T//A
   if A>B:continue
   A,B,q=parity_options(A,B,m,T)
   checks+=1
   if not q:
    valid=False
    if len(examples)<10:examples.append((m,T,A,B))
    break
   qsets[A]=q
   # q_p congruent m mod p-1 for an available nonsplit order 3,4,5.
   def types(P):
    return {r for r in (3,4,5) if any(p==P for p,_ in ft) and ((r==3 and P%3==2) or (r==4 and P%4==3) or (r==5 and T%5!=0 and P%5==4))}
   def required(P):return bool(types(P))
   qs=[x for x in q if (not required(A) or (x-m)%(A-1)==0) and (not required(B) or (e*x-m)%(B-1)==0)]
   checks+=len(q)
   if types(A)&types(B):
    qs=[x for x in qs if (m-x)*(B-1)==(m-e*x)*(A-1)]
   if not qs:anis=False
  if valid:
   survive2=True
   if anis:
    survive3=True
    if len(anis_examples)<8:anis_examples.append((m,T,len(ft),qsets))
   if len(survivors)<15:survivors.append((m,T,len(ft),qsets))
 if not survive0:count['original']+=1
 if not survive1:count['corrected_trace']+=1
 if not survive2:count['all_splits']+=1
 if not survive3:count['anisotropic']+=1
 if m<=1000 and not survive3:lowpass+=1
 if factor(m-1)==((m-1,m-1),) and factor(m+1)==((m+1,m+1),):
  twin_total+=1
  if not survive3:twin_pass+=1
 checks+=1
 for key,flag in [('original',survive0),('trace',survive1),('split',survive2),('anis',survive3)]:
  if flag and key not in first:first[key]=m
print(dict(count),first,'checks',checks)
print('first surviving split screen',survivors[:5]);print('first excluded by splits',examples)

assert count=={'original':8661,'corrected_trace':8661,'all_splits':8876,'anisotropic':9609} and first['anis']==182
print('anisotropic survivors',anis_examples,'m<=1000',lowpass,'twin primes',twin_pass,'/',twin_total)
