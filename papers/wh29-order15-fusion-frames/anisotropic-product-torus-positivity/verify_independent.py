from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import gcd
import json,ast
from pathlib import Path
import verify_round405 as orig
D=10**23
def floor(a):return a.numerator*D//a.denominator
def ceil(a):return -((-a.numerator*D)//a.denominator)
def atan(q,n=48):
 assert n%2==0
 s=sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))
 return s,s+F(1,(2*n+1)*q**(2*n+1))
a,b=atan(5);c,d=atan(239);pi=(floor(16*a-4*d),ceil(16*b-4*c))
def bracket_mul(x,y):
 z=[a*b for a in x for b in y];return min(z)//D,-(-max(z)//D)
def scale(x,k):
 return (x[0]*k,x[1]*k) if k>=0 else (x[1]*k,x[0]*k)
def cos_t(t):
 # t integer scaled D, Taylor terms independently rounded with recurrence;
 # summation interval bounds then bracket with next term
 tt=bracket_mul((t,t),(t,t));term=(D,D);L=H=D
 for k in range(1,18):
  term=bracket_mul(term,tt);div=2*k*(2*k-1);term=(term[0]//div,-(-term[1]//div))
  if k%2:L-=term[1];H-=term[0]
  else:L+=term[0];H+=term[1]
 # ending negative k17, lower L, upper H+next
 term=bracket_mul(term,tt);return L,H+(-(-term[1]//(36*35)))
@lru_cache(None)
def quarter(N,r):
 # r corresponds fraction π*r/N >=0, <=π/2
 lo=r*pi[0]//N;hi=-(-r*pi[1]//N)
 assert 0<=lo<=hi<2*D
 return cos_t(hi)[0],cos_t(lo)[1]
def cosine(N,r):
 r=min(r%N,(-r)%N)
 if r==0:return D,D
 if 2*r==N:return -D,-D
 if 4*r==N:return 0,0
 if 4*r<N:return quarter(N,2*r)
 a,b=quarter(N,N-2*r);return -b,-a
@lru_cache(None)
def dlogs(p):
 def mul(x,y):return ((x[0]*y[0]-3*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
 M=[(((k*k-3)*pow(k*k+3,-1,p))%p,(-2*k*pow(k*k+3,-1,p))%p) for k in range(p)]
 tor=sorted(M+[(1,0)],reverse=True)
 for g in tor:
  a=(1,0);ds={}
  for e in range(p+1):ds[a]=e;a=mul(a,g)
  if len(ds)==p+1 and ds[M[1]]==(p+1)//3:break
 assert len(ds)==p+1 and ds[M[1]]==(p+1)//3
 # exact group composition for all a,b; a+b=0 corresponds identity
 for a,b in product(range(p),repeat=2):
  assert mul(M[a],M[b])==((1,0) if (a+b)%p==0 else M[((a*b-3)*pow(a+b,-1,p))%p])
 return [ds[m] for m in M]
@lru_cache(None)
def table(p):
 log=dlogs(p);N=p*(p+1);cache=[cosine(N,r) for r in range(N)]
 T={}
 for j in range(1,p+1):
  row=[(D,D)]
  args=[j*d*p for d in log]
  for q in range(1,p):
   t=[cache[(v-k*q*(p+1))%N] for k,v in enumerate(args)]
   row.append((-sum(z[1] for z in t),-sum(z[0] for z in t)))
  T[j]=row
 print('prime',p,'exact Cayley compositions',p*p,'cos table',N,flush=True)
 return T
def verify(cert):
 p,q,S=cert['p1'],cert['p2'],cert['S'];norm=0;X=p*q
 for i,j,y in cert['nz']:norm+=abs(y)*(p+1 if i else 1)*(q+1 if j else 1)
 assert norm==cert['l1_sum'] and 3*norm*norm<(X*S)**2
 T,U=table(p),table(q);mini=None;n=0
 for j,k in product(range(1,p+1),range(1,q+1)):
  if (j+k)%3:continue
  l=sum(scale(bracket_mul(T[j][a],U[k][b]),y)[0] for a,b,y in cert['nz'])
  assert l>=S*D,(p,q,j,k,l)
  mini=l if mini is None else min(mini,l);n+=1
 print('X',X,'N eigen',n,'lower',float(F(mini,S*D)),'threshold',float(F(X*S,norm)),flush=True)
 return X,n
if __name__=='__main__':
 cs=orig.CERTIFICATES[:]
 if Path('extra_snapshot.json').exists():cs+=json.load(open('extra_snapshot.json'))
 vals=[verify(c) for c in cs]
 R=json.load(open('residual.json'));rem=[a for a in R if a[1] not in {x[0] for x in vals}];print('new exclusions',len(R)-len(rem),'remaining',len(rem),'coverage',4819-len(rem),'eigen checks',sum(x[1] for x in vals));json.dump(rem,open('new_residual.json','w'))
