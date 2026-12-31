import importlib.util,sys,json,math,ast
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from interval import D,cosine,scale,bracket_mul,dlogs
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
r406=load('r406','verify_round406.py');r407=load('r407','verify_round407.py')
def add(xs):
 xs=list(xs);return sum(x[0] for x in xs),sum(x[1] for x in xs)
def neg(x):return -x[1],-x[0]
def sine(N,r):return cosine(4*N,N-4*r)
@lru_cache(None)
def split(p):
 # direct multiplicative character ratio z'=(k-s)/(k+s), choose opposite root
 s=max(i for i in range(p) if (i*i+3)%p==0);m1=(1-s)*pow(1+s,-1,p)%p
 for g in range(p-1,1,-1):
  ds={pow(g,j,p):j for j in range(p-1)}
  if len(ds)==p-1 and ds[m1]==(p-1)//3:break
 assert len(ds)==p-1
 kmap={z:(s*(1+z)*pow(1-z,-1,p))%p for z in range(2,p)}
 assert set(kmap.values())==set(range(p))-{s,(-s)%p}
 dk=[(k,ds[z]) for z,k in kmap.items()]
 for z,k in kmap.items():assert (k-s)*pow(k+s,-1,p)%p==z
 return s,dk
@lru_cache(None)
def table(p):
 T={}
 if p%3==2:
  log=dlogs(p);N=p*(p+1);size={0:1,**{q:p+1 for q in range(1,p)}}
  for j in range(1,p+1):
   row={0:(D,D)}
   for q in range(1,p):row[q]=neg(add(cosine(N,j*e*p-k*q*(p+1)) for k,e in enumerate(log)))
   T[j]=row
  labels={j:j%3 for j in T}
 else:
  s,log=split(p);o=p-1;size={0:1,**{q:2*(p-1) for q in [-1,*range(1,p//2+1)]}}
  for j in range(1,p-1):
   row={0:(D,D),-1:(-2*D,-2*D)}
   for q in range(1,p//2+1):row[q]=scale(add(bracket_mul(cosine(o,j*e),cosine(p,k*q)) for k,e in log),2)
   T[j]=row
  sr=math.isqrt(p*D*D)
  for j,sign in [(0,1),(p-1,-1)]:
   sq=scale((sr,sr+1),sign);row={0:(D,D)}
   row[-1]=add([((p-2)*D,)*2,sq])
   for q in range(1,p//2+1):row[q]=scale(bracket_mul(add([sq,(-D,-D)]),cosine(p,s*q)),2)
   T[j]=row
  labels={j:j%3 for j in T};labels[0]=labels[p-1]=0
 return T,size,labels
def verify_composite(c):
 ps=c['primes'];S=c['S'];X=math.prod(ps);Ts,ss,ls=zip(*(table(p) for p in ps))
 norm=sum(abs(z[-1])*math.prod(s[q] for s,q in zip(ss,z[:-1])) for z in c['nz']);assert norm==c['l1_sum']
 n=0;mini=None
 for j in product(*(list(T) for T in Ts)):
  if sum(l[k] for l,k in zip(ls,j))%3:continue
  a=0
  for z in c['nz']:
   x=(D,D)
   for T,k,q in zip(Ts,j,z[:-1]):x=bracket_mul(x,T[k][q])
   a+=scale(x,z[-1])[0]
  assert a>=S*D,(X,j,a)
  n+=1;mini=a if mini is None else min(a,mini)
 assert n==(X+2*math.prod(1 if p%3==1 else -1 for p in ps))//3
 assert norm<c['m']*S
 print('composite',X,n,'minimum',float(F(mini,S*D)),'threshold',float(F(X*S,norm)),flush=True)
 return X,norm,S,n
def verify_base(c):
 p,S=c['p'],c['S'];nz=c['nz'];o=p-1 if p%3==1 else p+1
 if p%3==2:
  # independently regroup by torus Fourier frequency; use cos(a-b), sin(a-b) via separate rigorously directed cache
  log=list(enumerate(dlogs(p)));C=[add(scale(cosine(p,k*q),y) for q,y in nz) for k,e in log]
  V=[add(scale(sine(p,k*q),y) for q,y in nz) for k,e in log]
  rows=[neg(add(add([bracket_mul(cosine(o,j*e),c),bracket_mul(sine(o,j*e),v)]) for (k,e),c,v in zip(log,C,V))) for j in range(3,p+1,3)]
  norm=sum(abs(y)*(p+1) for q,y in nz)
 else:
  s,log=split(p); yiso=sum(y for q,y in nz if q==-1);ys=[(q,y) for q,y in nz if q!=-1]
  C=[add(scale(cosine(p,k*q),y) for q,y in ys) for k,e in log]
  rows=[add([(-2*yiso*D,)*2,scale(add(bracket_mul(cosine(o,j*e),c) for (k,e),c in zip(log,C)),2)]) for j in range(3,p-1,3)]
  sr=math.isqrt(p*D*D)
  cs=add(scale(cosine(p,s*q),y) for q,y in ys)
  for sign in [1,-1]:
   sq=scale((sr,sr+1),sign)
   rows.append(add([scale(add([((p-2)*D,)*2,sq]),yiso),scale(bracket_mul(add([sq,(-D,-D)]),cs),2)]))
  norm=sum(abs(y)*2*(p-1) for q,y in nz)
 assert norm==c['l1_sum'] and 3*(norm+S)**2<(p*S)**2
 assert len(rows)==(p+2*(1 if p%3==1 else -1))//3 and min(x[0] for x in rows)>=S*D,(p,min(x[0] for x in rows))
 print('R407',p,len(rows),float(F(min(x[0] for x in rows),S*D)),float(F(p*S,norm+S)),flush=True)
 return p,norm,S,len(rows)
if __name__=='__main__':
 cs=[verify_composite(c) for c in r406.CERTIFICATES];past=[verify_composite(c) for c in json.load(open('prior445.json'))];bs=[verify_base(c) for c in r407.BASE_CERTS]
 # independent lift to ANY split cofactor, incl prime powers.
 def split_only(a):
  n=a
  for p in range(5,math.isqrt(a)+1):
   if n%p:continue
   if p%3!=1:return False
   while n%p==0:n//=p
  return n==1 or n%3==1
 # include earlier 5 certified composite witnesses from original + dot extension via exact norms.
 # previous baseline already excludes them; use threshold for lifting only if audited source provided.
 allbase=bs+cs+past
 R=json.load(open('residual147.json'));Rfull=json.load(open('residual152.json')); covered={};universal={}
 for m,X,Y in Rfull:
  for M,n,S,k in allbase:
   if X%M:continue
   A=X//M
   if math.gcd(A,M)!=1 or not split_only(A):continue
   norm=(A-1)*S+A*n
   if norm<m*S:
    if (m,X) not in covered or F(norm,S)<F(covered[m,X][2],covered[m,X][3]):covered[m,X]=(M,A,norm,S)
    if 3*norm**2<(X*S)**2:universal[m,X]=(M,A)
 out=[z for z in R if tuple(z[:2]) not in covered]
 print('new from 147',len(R)-len(out),'remaining',len(out),'coverage',4819-len(out),'total from 152',len(covered),'universal',len(universal),flush=True)
 print('nonsquarefree lifted',[(m,X,v) for (m,X),v in covered.items() if any(X%(p*p)==0 for p in range(2,math.isqrt(X)+1))],flush=True)
 json.dump({'composite':cs,'earlier_base':past,'base':bs,'covered':[[*k,*v] for k,v in sorted(covered.items())],'universal':[[*k,*v] for k,v in sorted(universal.items())],'residual':out},open('certificate-summary.json','w'),indent=2)
