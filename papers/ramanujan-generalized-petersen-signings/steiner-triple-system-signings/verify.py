#!/usr/bin/env python3
"""Exact signing certificates for all unsigned Ramanujan STS block graphs.
Usage: python verify.py /path/to/sts15.txt
The catalogue is not redistributed; see README for its source and hash.
Requires Python standard library only for the main theorem.
"""
from itertools import combinations,product
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import hashlib, sys
CAT_SHA="dbd3d50d381b4d18ffdfc61e67af9f7c755d7d4baee3135fdcdb0e0e5a5c8122"
def normalize(T):return tuple(sorted(tuple(sorted(t)) for t in T))
def pg2():return normalize({tuple(sorted((x,y,x^y))) for x,y in combinations(range(1,8),2)})
def ag2():
 V=list(product(range(3),repeat=2));D={v:i for i,v in enumerate(V)}
 return normalize({tuple(sorted((D[a],D[b],D[tuple((-x-y)%3 for x,y in zip(a,b))]))) for a,b in combinations(V,2)})
def bose(m):
 assert m%2==1
 f=lambda x,i:x*3+i
 B=[(f(x,0),f(x,1),f(x,2)) for x in range(m)]
 for x,y in combinations(range(m),2):
  z=((x+y)*pow(2,-1,m))%m
  for i in range(3):B.append((f(x,i),f(y,i),f(z,(i+1)%3)))
 return normalize(B)
def validate(T,v=None):
 P=sorted({x for t in T for x in t});v0=len(P);assert v is None or v==v0
 T=normalize(T); assert len(T)==len(set(T))==v0*(v0-1)//6
 prs=[tuple(sorted(p)) for t in T for p in combinations(t,2)]
 assert sorted(prs)==list(combinations(P,2))
 cl=[[i for i,t in enumerate(T) if x in t] for x in P]
 assert all(len(c)==(v0-1)//2 for c in cl)
 return T,P,cl
def graph(T,v=None):
 T,P,cl=validate(T,v); n=len(T); A=[[0]*n for _ in range(n)]
 for c in cl:
  for i,j in combinations(c,2):
   assert A[i][j]==0
   A[i][j]=A[j][i]=1
 d=3*((len(P)-1)//2-1)
 for i in range(n):
  assert sum(A[i])==d
  assert all(A[i][j]==int(i!=j and bool(set(T[i])&set(T[j]))) for j in range(n))
 return T,P,cl,A,d
def pd(M):
 n=len(M);A=[list(map(int,row)) for row in M];assert A==list(map(list,zip(*A)))
 old=1
 for k in range(n):
  p=A[k][k]
  if p<=0:return False
  for i in range(k+1,n):
   for j in range(i,n):
    a,b=divmod(p*A[i][j]-A[i][k]*A[k][j],old)
    assert b==0
    A[i][j]=A[j][i]=a
  old=p
 return True
def two_sided(A,u):
 n=len(A);num,den=u.numerator,u.denominator
 return all(pd([[num*(i==j)+sign*den*A[i][j] for j in range(n)] for i in range(n)]) for sign in (1,-1))
def paley(q):
 if q in (5,13,17):
  V=list(range(q));qr={x*x%q for x in range(1,q)}
  chi=lambda x,y:1 if (x-y)%q in qr else -1
 elif q in (9,25):
  p={9:3,25:5}[q];d=2;assert pow(d,(p-1)//2,p)==p-1
  V=list(product(range(p),repeat=2));qr={((x*x+d*y*y)%p,2*x*y%p) for x,y in V if (x,y)!=(0,0)}
  chi=lambda x,y:1 if ((x[0]-y[0])%p,(x[1]-y[1])%p) in qr else -1
 else:raise ValueError(q)
 C=[[0 if x==y else chi(x,y) for y in V]+[1] for x in V]+[[1]*q+[0]]
 assert C==list(map(list,zip(*C)))
 assert all(sum(a*b for a,b in zip(C[i],C[j]))==q*(i==j) for i in range(q+1) for j in range(q+1))
 return C
def candidate(A0,cl,C,seed):
 n=len(A0);r=len(cl[0]);A=[[0]*n for _ in range(n)]
 for k,c in enumerate(cl):
  def H(t,i):return hashlib.sha256(f"STS:{seed}:{k}:{t}:{i}".encode()).digest()
  p=sorted(range(len(C)),key=lambda i:(H(0,i),i))[:r]
  d=[1 if H(1,i)[0]&1 else -1 for i in range(r)]
  for a,b in combinations(range(r),2):
   i,j=c[a],c[b];assert not A[i][j]
   A[i][j]=A[j][i]=d[a]*d[b]*C[p[a]][p[b]]
 assert all(abs(A[i][j])==A0[i][j] for i in range(n) for j in range(n))
 return A
def test(T,mu):
 T,P,cl,A0,d=graph(T);v=len(P);q=5 if v<=9 else 9
 assert mu*mu<4*(d-1)
 C=paley(q)
 for k in range(100):
  A=candidate(A0,cl,C,k)
  if two_sided(A,mu):
   digest=hashlib.sha256(bytes(x+1 for row in A for x in row)).hexdigest()
   return k,digest
 raise RuntimeError("no exact certificate")
def load15(path):
 b=Path(path).read_bytes();assert hashlib.sha256(b).hexdigest()==CAT_SHA
 lines=b.decode("ascii").splitlines()
 assert len(lines)==len(set(lines))==80 and all(len(t)==105 for t in lines)
 out=[]
 for line in lines:
  T=[tuple(ord(c)-97 for c in line[i:i+3]) for i in range(0,105,3)]
  assert set(x for t in T for x in t)==set(range(15));T,*_=validate(T,15)
  out.append(T)
 return out
def prior_orders():
 # Point degree h, block-graph degree d=3(h-1). A local signing at each
 # point of norm sqrt(q) gives global norm <=3 sqrt(q).
 for h,q in zip((6,9,10,12,13,15,16,18),(5,9,9,13,13,17,17,17)):
  assert q+1>=h and 9*q<12*h-16;paley(q)
 print("Eight universal local conference-matrix regimes PASS")
 # The exact Ramanujan window (h integer, h>=3) follows from h^2-20h+32<=0.
 ram=[2*h+1 for h in range(3,22) if h%3 in (0,1) and max(abs(h-4),3)**2<=4*(3*h-4)]
 assert ram==[7,9,13,15,19,21,25,27,31,33,37]
 assert all((h-3)**2>4*(3*h-4) for h in range(17,100))
 print("Unsigned spectrum window and trace obstruction arithmetic PASS")
def gram_star(h,ps):
 n=2*h+1;S=[[int(i!=j) for j in range(n)] for i in range(n)]
 G=[(2*k+1,2*k+2) for k in range(h)]
 E=[(i,j) for a,b in combinations(G,2) for i in a for j in b]
 for x,(i,j) in zip((v for p in ps for v in p),E):S[i][j]=S[j][i]=x
 return S
def lt3(S):return pd([[3*(i==j)-S[i][j] for j in range(len(S))] for i in range(len(S))])
def gram_obstruction():
 P=[t for t in product((-1,1),repeat=4) if lt3(gram_star(2,[t]))]
 assert len(P)==6
 assert P==[(-1,-1,-1,1),(-1,-1,1,-1),(-1,1,-1,-1),(-1,1,1,-1),(1,-1,-1,-1),(1,-1,-1,1)]
 cnt=0
 for ps in product(P,repeat=6):
  cnt+=1;assert not lt3(gram_star(4,ps))
 assert cnt==46656
 print("Gram star: 16 pair patterns -> 6; all 46,656 four-pair patterns fail strict upper 3")
 assert all(h*h>4*(3*h-4) for h in range(11,100))
def extra39():
 T,P,cl,A0,d=graph(bose(13),39)
 assert d==54 and len(T)==247
 A=candidate(A0,cl,paley(25),0);assert two_sided(A,F(13))
 digest=hashlib.sha256(bytes(x+1 for row in A for x in row)).hexdigest()
 assert digest=="c4be606a5cac857ce3a7ac81ad2cb7c3445a966f23473e3160b7448dae758b8f"
 print("Non-Ramanujan Bose STS(39): exact 247-vertex norm <13 PASS; signing SHA256",digest)
def main(path):
 prior_orders();gram_obstruction()
 out=[]
 for T,mu in [(pg2(),F(4)),(ag2(),F(11,2))]:
  seed,h=test(T,mu);v=len({x for t in T for x in t});out.append(f"v={v} seed={seed} sha256={h}")
  print(f"v={v} unique system exact two-sided PASS")
 for i,T in enumerate(load15(path)):
  seed,h=test(T,F(41,5));out.append(f"v=15 class={i+1} seed={seed} sha256={h}")
 print("All 80 order-15 isomorphism representatives verified with mu=41/5 < sqrt(68)")
 print("Total 82 exact certificates PASS; manifest SHA256",hashlib.sha256(("\n".join(out)+"\n").encode()).hexdigest())
 print("max seed",max(int(x.split("seed=")[1].split()[0]) for x in out))
 if "--manifest" in sys.argv:print("\n".join(out))
 assert not pd([[1,1,-1],[1,2,1],[-1,1,5]]) and not pd([[1,1,-1],[1,2,1],[-1,1,4]]) and pd([[4,2,1],[2,5,2],[1,2,6]])
 print("Exact Bareiss regression checks PASS")
 extra39();print("ALL CHECKS PASSED")
if __name__=="__main__":main(sys.argv[1])
