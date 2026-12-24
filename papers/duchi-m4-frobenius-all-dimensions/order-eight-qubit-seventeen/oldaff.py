from verify17 import *
from affine17 import A as AF,amax,amin,asqrt,spectrum
def bestupper(*a):
 return min((AF.cast(x) for x in a), key=lambda x:x.upper)
def oldaffine(n,box):
 fb=feasible_box(n,box);ls=spectrum(n,box);q=AF(F(2,n-2))
 # PSD bounds use exact upper eigenvalues, right budgets use concavity maximum.
 ranges=[(max(F(0),(n-2)*l+2),min(F(n),(n-2)*u+2))for l,u in fb]
 lamhi=[u for l,u in ranges]
 def budget(w):
  return sum(wj*(x-x*x/n)for wj,(l,u)in zip(w,ranges)for x in [min(u,max(l,F(n,2)))])
 ws=[(1,1,1),(1,1,0),(1,0,1),(0,1,1),(1,2,0),(2,1,0),(1,2,1),(2,1,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1)]
 bb=[(w,budget(w))for w in ws]
 rho=amax(q,(ls[0]-2)/(n-2));qq=(n+ls[0]-4)/((n-2)**2);off=(n-4+amax(ls[0]-4,4-ls[-1]))/((n-2)**2)
 rs=[(l-2)/(n-2)for l in ls];FF=sum(l**2 for l in ls);
 M3=max(F(0),(FF-FF**2/(n*n)).upper)
 for w,B in bb:
  beta=harmonic_beta(lamhi,w)
  if beta>0:M3=min(M3,B/beta)
 cu=((n*n+3*FF+M3)-8*n)/(n*(n-2)**3)
 mu={l:(1+sum(r**l for r in rs)+(n-4)*(-q)**l)/n for l in range(2,8)}
 h={l:[sum((z-2)**(l-1-j)*AF(-2)**j for j in range(l))for z in ls]for l in range(2,6)}
 di={l:[AF(F(1,n))+F(n-1,n)*(-q)**l+v/((n-2)**l)for v in h[l]]for l in range(2,6)}
 ds={l:sum(lam*v**2/n for lam,v in zip(ls,di[l])) for l in range(2,6)}
 def cap(g,o):
  return q if g==1 else (off if o else qq) if g==2 else AF(F(1,n))+rho**(g-2)*(qq-F(1,n))
 @lru_cache(8)
 def diag(l,g,s):
  A=amax(0,ds[l]-mu[l]**2);B=amax(0,ds[g]-mu[g]**2)
  ub=bestupper(mu[l]*cap(g,False),mu[g]*cap(l,False),mu[l]*mu[g]+rho**s*asqrt(A*B))
  if s==0 and all(((di[l][i]-di[l][j])*(di[g][i]-di[g][j])).lo>=0 for i,j in combinations(range(3),2)):
   ub=bestupper(ub,sum(lam*a*b/n for lam,a,b in zip(ls,di[l],di[g])))
  return ub
 def wt(h,k):
  aa=[1/max(F(1,10**6),l)for l in lamhi]
  H=max(F(0),max((a*b).upper for a in h for b in k));best=H*M3
  if best<=0:return best
  W0=[(h[i]*k[i]).upper for i in range(3)]
  W2={(i,j):(h[j]*k[j]+h[i]*k[j]+h[j]*k[i]).upper for i in range(3)for j in range(3)if i!=j}
  W3=sum(h[i]*k[j]for i in range(3)for j in range(3)if i!=j).upper
  for w,B in bb:
   C0=[w[i]*aa[i]for i in range(3)]
   C2={(i,j):w[j]*aa[i]+w[i]*aa[j]+w[j]*aa[j]for i in range(3)for j in range(3)if i!=j}
   C3=sum(w[j]*aa[i]for i in range(3)for j in range(3)if i!=j)
   if B<=0:continue
   def good(b):
    if b*C3<W3:return False
    for i in range(3):
     j,k=[x for x in range(3)if x!=i];d=b*C0[i]-W0[i]
     M=d+b*C2[i,j]-W2[i,j];N=d+b*C2[i,k]-W2[i,k]
     if min(M,N)<0 or M*N<d*d:return False
    return True
   U=best/B
   if not good(U):continue
   L=F(0)
   for _ in range(18):
    p=(L+U)/2
    if good(p):U=p
    else:L=p
   best=min(best,U*B)
  return best
 @lru_cache(8)
 def two_one(g):
  A=sum(l**2*v for l,v in zip(ls,h[g]));B=sum(l*v for l,v in zip(ls,h[g]))
  return ((1-(-q)**g)/n*(n*n+FF-4*n)/((n-2)**2)+(2*A+wt([AF(1)]*3,h[g])-4*B)/((n-2)**(g+2)))/n
 @lru_cache(8)
 def one_ab(a,b):
  A=(1-(-q)**a)*(n-2)**a/n;B=(1-(-q)**b)*(n-2)**b/n
  ma=sum(l*v/n for l,v in zip(ls,h[a]));mb=sum(l*v/n for l,v in zip(ls,h[b]))
  va=amax(0,sum(l*v**2/n for l,v in zip(ls,h[a]))-ma**2);vb=amax(0,sum(l*v**2/n for l,v in zip(ls,h[b]))-mb**2)
  sa=sum(l**2*v for l,v in zip(ls,h[a]));sb=sum(l**2*v for l,v in zip(ls,h[b]));sc=sum(l**2*v*w for l,v,w in zip(ls,h[a],h[b]))
  lower=(A+ma)**2 if a==b else (A+ma)*(B+mb)-asqrt(va*vb)
  return (A*B*n*n+A*sb+B*sa+sc+wt(h[a],h[b])-2*n*lower)/(n*(n-2)**(1+a+b))
 def oldpair(i,j):
  a,b=events[i];x,y=events[j];ss=sorted({a,b,x,y});l,g,cross=geometry_cache[i,j]
  if not cross:
   sep=x-b if b<x else a-y if y<a else 0
   return diag(l,g,sep)
  lens=sorted(ss[k+1]-ss[k]for k in range(3));a,b,c=lens
  if c==1:return cu
  tot=a+b+c;u=bestupper(*(mu[tot-j]*cap(j,a==1)for j in lens))
  if a==b==1:u=bestupper(u,two_one(c))
  elif a==1:u=bestupper(u,one_ab(b,c))
  return u
 rm=amax(0,(n-4-amax(ls[0]-4,4-ls[-1]))/((n-2)**2)).lower
 return oldpair,rm,mu
