from signed import *
import mpmath as mp
mp.mp.dps=70
def divisors(fac):
 a=[1]
 for p,e in fac.items():a=[d*p**k for d in a for k in range(e+1)]
 return a
# coefficient of sample sum using multiplicative convolution
# C_d= d sum_{h|X,d|h}(X/h) chi(h) mu(h/d)
# = X chi(d) product_{p^e||X, v_p(d)<e}(1-chi(p)/p)
def scoeff(X,d,fac):
 n=X;den=1;s=1
 for p,e in fac.items():
  a=0;v=d
  while v%p==0:v//=p;a+=1
  ep=1 if p%3==1 else -1;s*=ep**a
  if a<e:n*=p-ep;den*=p
 assert n%den==0
 return s*n//den
def sample(N,r):
 # r=0 theta0=0, r=1 theta0=+-pi/3
 return (1 if r==0 else mp.cos(mp.pi/(3*N)))/mp.sin(mp.pi/(2*N))
def sumabs(X,r):
 fac=factorize(X)
 return sum(scoeff(X,d,fac)*sample(X//d,r) for d in divisors(fac))

mp.iv.dps=60
iv=mp.iv
def iv_sample(N,r):
 return (iv.mpf(1) if r==0 else iv.cos(iv.pi/(3*N)))/iv.sin(iv.pi/(2*N))
def iv_sumabs(X,r):
 fac=factorize(X)
 return sum(scoeff(X,d,fac)*iv_sample(X//d,r) for d in divisors(fac))
el=[];notel=[];undecided=[];dims=set(new_dims)
for m,X,Y,_ in remain:
 s=1 if X%3==1 else -1
 gaps=[]
 for r in (0,1):
  M=(X+(2*s if r==0 else -s))//3
  rhs=iv.mpf(2)/3*(iv_sumabs(X,r)-(1 if r==0 else iv.mpf(1)/2))
  gaps.append(m*(X-M)-rhs)
 if all(g.a>0 for g in gaps):el.append((m,X,gaps));dims.add(m)
 elif any(g.b<=0 for g in gaps):notel.append((m,X))
 else:undecided.append((m,X))
assert [(m,X) for m,X,_ in el]==[(428,671),(890,1397),(1352,2123)]
assert not undecided and len(notel)==1143
for m,X,g in el:print('certified extra',m,X,*map(str,g))
print('total',3673+len(el),'dimensions',len(dims),'residual',len(notel),'interval tests',2*len(remain))
