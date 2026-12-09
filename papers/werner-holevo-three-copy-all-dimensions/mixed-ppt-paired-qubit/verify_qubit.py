import sympy as S
from math import comb
from itertools import product
z,x,t=S.symbols('z x t',real=True)
K=list(product(range(2),range(2),range(3)))
def L(v,i,j):
 return S.expand(sum(comb(i,k)*comb(2-i,j-k)*(1+v)**k*(v-1)**(j-k)
     for k in range(max(0,i+j-2),min(i,j)+1))/comb(2,j))
M=S.Matrix([[(1 if u else (-3 if o else 5))*(1 if not h else z+2*s-1)*L(x,i,j)
     for u,s,i in K] for o,h,j in K])
W=S.Matrix([(1+z*(2*s-1))*(1-x)**(2-i)*(1+x)**i for u,s,i in K])
def matinv(A):
 from sympy.polys.matrices import DomainMatrix
 n,d=DomainMatrix.from_Matrix(A).inv_den(method='rref')
 H=(n.to_Matrix()/n.domain.to_sympy(d)).applyfunc(S.cancel)
 assert (A*H).applyfunc(S.cancel)==S.eye(len(A.tolist()))
 for v in H:
  c=S.Poly(S.denom(v),x,z).coeffs()
  assert c and (min(c)>0 or max(c)<0)
 return H
def basis(C,I):
 H=matinv(M[I,C])
 p=(-H*M[I,[0]]).applyfunc(S.cancel)
 l=(H.T*W[C,0]).applyfunc(S.cancel)
 return p,l,(M[:,C]*p+M[:,0]).applyfunc(S.cancel),(W-M[I,:].T*l).applyfunc(S.cancel)
Cs=[[3,4,5,9,10,11],[4,5,9,10,11],[5,9,10,11],[5,10,11]]
Is=[[1,3,5,6,8,10],[1,3,6,8,10],[1,3,6,8],[1,3,6]]
def positive(f):
 p=S.Poly(S.expand(f),t)
 if p.is_zero:return True
 i=min(i for (i,),c in p.terms())
 p=S.Poly(S.expand(p.as_expr()/t**i),t)
 n=p.degree()
 return all(sum(c*S.Rational(comb(i,k),comb(n,k)) for (k,),c in p.terms()if k<=i)>=0
            for i in range(n+1))
def audit(f,e,cap):
 a,b=S.fraction(S.cancel(f.subs(z,e)))
 a,b=(S.Poly(p.subs(x,t*cap),t) for p in (a,b))
 if b.eval(0)<0:a,b=-a,-b
 assert b.eval(0)>0 and min(b.coeffs())>0,b
 assert positive(a.as_expr()),(f,e,cap)
def verify():
 bounds=[0,x*x/4,x/4,x*(5*x+2)/(8*x+5),x]
 D=(x-1)**2*(16*x*x+16*x+5-2*z)
 slopes=[16*x*x,16*x*(x+1)*(1-2*x),4*x*x*(8*x+5)]
 for j,(C,I) in enumerate(zip(Cs,Is)):
  p,l,s,r=basis(C,I)
  assert all(v==0 for v in s[I,0]) and all(v==0 for v in r[C,0])
  assert S.cancel(D+sum(a*(z-e)for a,e in zip(slopes[:j],bounds[1:j+1]))-r[0])==0
  cap=S.Rational(1,2 if j==0 else 6)
  for e in (bounds[j],bounds[j+1]):
   for v in [*p,*l,*s,*list(r)[1:],bounds[j+1]-bounds[j]]:
    if S.degree(S.denom(v),z)>0:v=S.cancel((1+z)*v)
    a,b=S.fraction(v)
    assert S.degree(a,z)<=1 and S.degree(b,z)<=0
    audit(v,e,cap)
  print('Certified qubit chamber',j+1,flush=True)
if __name__=='__main__':
 assert __debug__
 verify()
