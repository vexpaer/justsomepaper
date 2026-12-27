from verify17 import *
from oldaff import oldaffine
from affine17 import A as AF,amax,amin
from functools import lru_cache
@lru_cache(4)
def af_coeff(n,box):
 co,c,v=coeffs(n,box);op,rm,mu=oldaffine(n,box)
 # each constant is a safe lower bound; choose formula pointwise where available.
 c=list(c)
 for k,(i,j,t,l,g) in enumerate(options):
  j1=21+k
  if t==10:c[j1]=-op(i,j)
  elif t>=5 and t!=10:
   a0,b0=events[i];x,y=events[j];ss=sorted((a0,b0,x,y));lens=sorted(ss[k+1]-ss[k]for k in range(3))
   if min(lens)==1:
    if t<10:ws=[F(1,3)]*3
    else:
     wopts=[(F(2,3),F(2,3),F(9,4)),(F(3,4),F(3,4),F(16,9)),(F(1,2),F(1,2),F(4)),(F(4,9),F(3,2),F(3,2)),(F(1,4),F(2),F(2)),(F(9,16),F(4,3),F(4,3)),(F(1,2),F(1),F(2)),(F(2,3),F(1),F(3,2)),(F(3,4),F(1),F(4,3)),(F(4,5),F(1),F(5,4)),(F(4,9),F(1),F(9,4))]
     ws=[w/3 for w in wopts[t-11]]
    c[j1]+=sum(w*(mu[k]**3-v[k-2]**3) for k,w in zip(lens,ws) if k>=2 and k<=7)
 # Reuse pointwise spectral moments in all lower intersection bounds.
 # baseL is a uniform lower bound on every row's sum of squares.
 fb=feasible_box(n,box);q=F(2,n-2);C0=(q*(n-1)-1)/n
 l=2;mean=F(-1,n-1);t=mean
 local=max(F(0),F(1,n)+F(n-1,n)*(t**l+l*t**(l-1)*(mean-t)))
 base=F(1,n)+F(n-1,n)*(-q)**l
 baseL=max(F(1,n-1),local,base+C0*min(secant(l,q,lo,hi)[0]for lo,hi in fb))
 v={**mu,8:sum((lam-2)**8/(n-2)**8 for lam in __import__('affine17').spectrum(n,box))/n+(1+(n-4)*q**8)/n}
 for k,e in enumerate(descs):
  kind,leaf,l,r,s,j=e;fac=baseL**leaf
  if kind==0:b=fac
  elif kind==1:
   if j==0:b=fac*v[l]
   else:b=fac*v[l]**r*max(1/F((n-1)**((l-1)*(r-1)))/q**s,1/F(n**((j-1)*(r-1)))/q**(s-(l-j)*(r-1)))
  elif kind==2:b=fac*v[3]**2/(n-1)
  elif kind==3:b=fac*v[3]**3
  elif kind==4:b=fac*v[3]**2
  elif kind==5:b=fac/n**3
  else:
   g=F(n-2,2);g=(g-1)**2/((n-2)*g)
   if kind==6:
    cand=[fac*g*g*v[4]**3,fac*rm*rm*v[4]]
   elif kind==7:cand=[fac*g*v[4]**3,fac*rm*v[4]**2]
   else:cand=[fac*g*v[4]**2/(n-1),fac*rm*v[4]**2]
   b=max(cand,key=lambda z:z.lower)
  c[21+no+k]=b
 for k,(gen,sign,m,core,l) in enumerate(higher):
  if sign!=1:continue
  j=21+no+nt+k;leaf=sum(e-1 for e in m);vtx=len(core)
  es=[core[i][j]for i,j in combinations(range(vtx),2)if core[i][j]]
  fac=baseL**leaf
  if vtx==1:
   r=max(m)-1;c[j]=baseL**(leaf-r)*v[2]**r
  elif len(es)==vtx:
   R=max(es);s=vtx*R-sum(es);j0=sum(x>1 for x in es)
   if R==1:c[j]=fac*v[vtx]
   else:c[j]=fac*v[vtx]**R*max(1/F((n-1)**((vtx-1)*(R-1)))/q**s,1/F(n**((j0-1)*(R-1)))/q**(s-(vtx-j0)*(R-1)))
  elif vtx==4 and len(es)==5:
   R=max(es);s=5*R-sum(es);base=v[3]**2
   single=[(i,k)for i,k in combinations(range(vtx),2)if core[i][k]==1];comps=[{i}for i in range(vtx)]
   for i,k in single:
    u=next(j for j,g in enumerate(comps)if i in g);w=next(j for j,g in enumerate(comps)if k in g)
    if u!=w:comps[u]|=comps[w];comps.pop(w)
   c[j]=fac*base**R*max(1/F(n**((vtx-1)*(R-1)))/q**s,1/F(n**((len(comps)-1)*(R-1)))/q**sum(R-x for x in es if x>1))
 return co,c,mu
def af_row(n,box,row):
 co,c,mu=af_coeff(n,box);w=dict(row)
 den=max(max(sum(w.get(j,0) for j in pos)-sum(w.get(j,0) for j in neg) for pos,neg in wordrows),1)
 assert all(sum(w.get(j,0) for j in pos)-sum(w.get(j,0) for j in neg)<=den*bool(E) for E,(pos,neg) in zip(valid,wordrows))
 gain=(sum(sum(a[j]*w[j] for j in w)*mu[k+2] for k,a in enumerate(co))+sum(c[j]*w[j] for j in w))/den
 return gain.lower-target(n)
