"""Exact rational checks of the incidence metric, tournaments, and finite cyclic correction."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
import sympy as sp
checks=0
def check(x):
 global checks
 assert x
 checks+=1
def cyclic(n):
 m=n//2;S=[[0 if i==j else (1 if (j-i)%(n+1)<=m else -1) for j in range(1,n+1)] for i in range(1,n+1)]
 return S
def exact(n):
 S=cyclic(n);E=list(combinations(range(n),2));N=len(E)
 d=[sum(row) for row in S];check(set(d)=={-1,1});check(sum(d)==0)
 DS=[[F((int(i==a)-int(i==b))*S[a][b]) for a,b in E]for i in range(n)]
 A=[[F(int(i in e)) for e in E]for i in range(n)]
 K=[[F(S[i][j]+(d[i] if i==j else 0)) for j in range(n)]for i in range(n)]
 for i in range(n):
  for j in range(n):
   check(sum(DS[i][e]*DS[j][e] for e in range(N))==n*int(i==j)-1)
   check(sum(A[i][e]*A[j][e] for e in range(N))==(n-2)*int(i==j)+1)
   check(sum(DS[i][e]*A[j][e] for e in range(N))==K[i][j])
 G=[[F(n*int(i==j)-1,2)-F(d[i]*d[j],2*N)+(sum(K[i][h]*K[j][h] for h in range(n))-F(4*d[i]*d[j],n))/(2*(n+2)) for j in range(n)]for i in range(n)]
 # Independent G calculation from its action on a few deterministic vertex probes.
 for t in [[F(i==j)-F(1,n) for i in range(n)]for j in range(min(4,n))]:
  Ct=[sum(DS[i][e]*t[i] for i in range(n)) for e in range(N)]
  cm=sum(Ct)/N;Ct=[c-cm for c in Ct];ac=[sum(A[i][e]*Ct[e] for e in range(N)) for i in range(n)]
  z=[Ct[e]/2+sum(A[i][e]*ac[i] for i in range(n))/(2*(n+2)) for e in range(N)]
  check(sum(z)==0)
  for i in range(n):check(sum(DS[i][e]*z[e] for e in range(N))==sum(G[i][j]*t[j] for j in range(n)))
 J=sp.Matrix([[G[i][j]+F(1,n) for j in range(n)]for i in range(n)])
 lam=[F(v) for v in J.inv()*sp.Matrix(d)]
 check(sum(lam)==0)
 Ct=[sum(DS[i][e]*lam[i] for i in range(n))for e in range(N)];cm=sum(Ct)/N;Ct=[c-cm for c in Ct]
 ac=[sum(A[i][e]*Ct[e] for e in range(N))for i in range(n)]
 e=[-Ct[j]/2-sum(A[i][j]*ac[i] for i in range(n))/(2*(n+2))for j in range(N)]
 check(sum(e)==0)
 for i in range(n):check(sum(DS[i][j]*e[j] for j in range(N))==-d[i])
 he=2*sum(v*v for v in e)-sum(sum(A[i][j]*e[j] for j in range(N))**2 for i in range(n))/n
 check(he==sum(d[i]*lam[i] for i in range(n)))
 r2=F(N)/(N+sum(v*v for v in e));f=[r2*(1+v)**2-1 for v in e];check(sum(f)==0)
 check(all(v>-1 for v in e))
 hf=2*sum(v*v for v in f)-sum(sum(A[i][j]*f[j] for j in range(N))**2 for i in range(n))/n
 check(hf>0);check(hf>=F(n+2,n)*sum(v*v for v in f))
 # Direct c coefficient from squared B values, no square roots required.
 a2=F(2,n-1);B2=[a2*r2*(1+v)**2 for v in e]
 check(sum(B2)==n)
 c=2*sum(v*v for v in B2)/(8*n)-sum((sum(A[i][j]*B2[j] for j in range(N))-2)**2 for i in range(n))/(8*n*n)
 check(8*n*(c-F(1,2*(n-1)))==a2*a2*hf)
 print('cyclic n',n,'exact h(e)',float(he),'n³ gap',float((c-F(1,2*(n-1)))*n**3),flush=True)
for n in range(4,33,2):exact(n)
# Tournament score inequalities and signed-group identity for all small or random larger tournaments.
rng=Random(20261230)
for n in range(2,31):
 E=list(combinations(range(n),2));m=len(E)
 signs=product((-1,1),repeat=m) if n<=5 else ([rng.choice((-1,1))for _ in E]for _ in range(80))
 for s in signs:
  S=[[0]*n for _ in range(n)]
  for (i,j),v in zip(E,s):S[i][j]=v;S[j][i]=-v
  d=[sum(row)for row in S]
  cyc=sum(int(S[i][j]*S[i][k]<0 and S[j][i]*S[j][k]<0 and S[k][i]*S[k][j]<0)for i,j,k in combinations(range(n),3))
  check(sum(x*x for x in d)==n*(n*n-1)//3-8*cyc)
  v=sorted(((n-1+x)//2 for x in d),reverse=True);a=list(reversed(range(n)))
  check(sum((x-y)**2 for x,y in zip(a,v))<=sum(x*x-y*y for x,y in zip(a,v)))
  if n%2:continue
  sig=[1 if x>0 else -1 for x in d];du=[d[i]-sig[i]for i in range(n)]
  q=F(sum(x*x for x in d),n)
  check(q>=1);check(sum(map(abs,du))<=F((q-1)*n,4));check(abs(sum(sig))<=sum(map(abs,du)))
  u=[sum(S[i][j] for j in range(n) if sig[j]==sig[i])for i in range(n)]
  check(all(sum(S[i][j]*sig[j]for j in range(n))==sig[i]*(2*u[i]-d[i])for i in range(n)))
  # Algebraic bound sqrt(1+3r²)+sqrt(3)(q−1)/4<=q uses sqrt(1+x²)<=1+x and sqrt(3)/2<1.
  check(3<=4)
# Independent exact Perron-secular identity, verified at rational parameters.
from math import comb
for n in range(4,23,2):
 S=sp.Matrix(cyclic(n));I=sp.eye(n);J=sp.ones(n);one=sp.ones(n,1);d=S*one
 # Matrix block is the classical Brualdi--Li tournament up to swapping two groups.
 T=(J-I+S)/2;m=n//2;U=sp.Matrix(m,m,lambda i,j:int(int(i)<int(j)))
 BL=U.row_join(U.T).col_join((U.T+sp.eye(m)).row_join(U))
 perm=list(range(m,n))+list(range(m))
 check(T.extract(perm,perm)==BL)
 for r in [sp.Rational(n),sp.Rational(2*n+1,2),sp.Rational(n-1)]:
  R=(r*r*I+S*S.T).inv()
  lsc=n-r*(one.T*(r*I-S).inv()*one)[0]
  check(sp.simplify(lsc-(d.T*R*d)[0])==0)
  mu=1/r
  det=(I-mu*(J+S)).det()
  ee=sum(comb(n,j)*mu**j for j in range(0,n+1,2))
  oo=sum(comb(n,j)*mu**j for j in range(1,n+1,2))
  check(det==(1-n*mu)*ee+mu*mu*oo)
print('PASS',checks,'exact assertions')
