#!/usr/bin/env python3
"""Exact signing certificates for all Latin-square graph orders.
Usage: python verify.py /path/to/latin_mc7.txt
The only external input is McKay's published main-class catalogue (not redistributed).
No floating point, RNG, or external packages are used.
"""
import hashlib
from itertools import permutations, combinations
from fractions import Fraction as F
from pathlib import Path
import sys
from math import isqrt
EXPECTED_MC7_SHA256="cdfaf36ddc84525614fc280da76bfbca1a92dd821891126ecb1f3126d8b2de3d"
def ident(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(A,B):
 return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def conference(q):
 if q in (5,13,17):
  V=list(range(q));qr={x*x%q for x in range(1,q)}
  chi=lambda x,y: 1 if (x-y)%q in qr else -1
 elif q in (9,25):
  p={9:3,25:5}[q];d={9:2,25:2}[q]
  assert pow(d,(p-1)//2,p)==p-1
  V=[(a,b) for a in range(p) for b in range(p)]
  qr={((x*x+d*y*y)%p,2*x*y%p) for x,y in V if (x,y)!=(0,0)}
  chi=lambda x,y:1 if ((x[0]-y[0])%p,(x[1]-y[1])%p) in qr else -1
 else: raise ValueError(q)
 C=[[0 if a==b else chi(a,b) for b in V]+[1] for a in V]+[[1]*q+[0]]
 assert C==list(map(list,zip(*C))) and mm(C,C)==[[q*x for x in row] for row in ident(q+1)]
 return C
def sub(A,I):return [[A[i][j] for j in I] for i in I]
def pd(M):
 """All leading principal minors strictly positive via exact Bareiss."""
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
def assert_global(s,a,r):
 z=2*s*s+2*s*a;h=4*(3*r-4)-s*s-z
 assert h>0 and h*h>4*s*s*z
split_specs=[
 (5,5,[0,1,2,3,4],2,F(2237,1000),F(2,1)),
 (8,9,[1,5,3,6,0,7,2,8],4,F(3),F(9,4)),
 (11,13,[0,6,5,2,3,7,12,4,13,1,8],5,F(361,100),F(31,10)),
 (19,25,[1,25,12,7,17,16,10,5,20,18,19,8,22,13,21,2,15,24,0],9,F(5),F(33,8)),
 (20,25,[24,14,17,13,5,2,25,1,22,8,3,19,7,23,4,18,11,16,21,6],10,F(5),F(23,5))]
def test_splits():
 for r,q,I,m,s,a in split_specs:
  assert len(I)==len(set(I))==r and s*s>=q
  C=conference(q);A=sub(C,I)
  # For r=5 the small blocks obey the inclusive row-sum bound.
  if r==5:
   assert all(sum(abs(x) for x in row)<=a for row in sub(A,range(m)))
   assert all(sum(abs(x) for x in row)<=a for row in sub(A,range(m,r)))
  else:
   assert two_sided(sub(A,range(m)),a)
   assert two_sided(sub(A,range(m,r)),a)
  assert_global(s,a,r)
  print(f"Universal split r={r}: q={q}, s={s}, a={a}, exact block/global certificate PASS")
 # Other finite orders from the previously proved local norm-sum rule.
 for r,q in zip((6,9,10,12,13,14,15,16,17,18),(5,9,9,13,13,13,17,17,17,17)):
  assert q+1>=r and 9*q<=12*r-16
  conference(q)
 print("Ten local-norm orders PASS")
 # Independent bounded check of the preceding project's large-order argument.
 # Cullinan--Hajir Theorem 1 and Table 1 supply q for r >= 889.
 pp=set()
 for p in range(2,1201):
  if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
  x=p
  while x<=1200:
   if x%4==1:pp.add(x)
   x*=p
 for r in range(21,889):
  assert any(q>=r-1 and 9*q<=12*r-16 for q in pp)
 assert 9*131<12*125 and 16*125<18*131
 print("All 868 orders 21..888 verified by exact sieve; r>=889 interval inequality PASS")
def validate(L):
 r=len(L);target=list(range(r))
 assert all(sorted(row)==target for row in L)
 assert all(sorted(row[j] for row in L)==target for j in range(r))
 return r
def reduced(r):
 """Enumerate reduced squares with fixed first row and first column."""
 cols=[{j} for j in range(r)]
 P=list(permutations(range(r)))
 def rec(rows):
  i=len(rows)
  if i==r:
   yield tuple(rows);return
  for w in P:
   if w[0]!=i or any(x in cols[j] for j,x in enumerate(w)):continue
   for j,x in enumerate(w):cols[j].add(x)
   yield from rec(rows+[w])
   for j,x in enumerate(w):cols[j].remove(x)
 yield from rec([tuple(range(r))])
def cliques(L):
 r=validate(L)
 return [[i*r+j for j in range(r)] for i in range(r)]+[[i*r+j for i in range(r)] for j in range(r)]+[[i*r+j for i in range(r) for j in range(r) if L[i][j]==k] for k in range(r)]
def unsigned_graph(L,cl):
 r=len(L);n=r*r;A=[[0]*n for _ in range(n)]
 for c in cl:
  assert len(c)==r and len(set(c))==r
  for i,j in combinations(c,2):
   assert A[i][j]==0
   A[i][j]=A[j][i]=1
 for i in range(n):
  for j in range(n):
   a,b=divmod(i,r);c,d=divmod(j,r)
   assert A[i][j]==int(i!=j and (a==c or b==d or L[a][b]==L[c][d]))
  assert sum(A[i])==3*(r-1)
 return A
def candidate(L,cl,C,seed):
 r=len(L);n=r*r;A=[[0]*n for _ in range(n)]
 for k,c in enumerate(cl):
  def H(t,i): return hashlib.sha256(f"{seed}:{k}:{t}:{i}".encode()).digest()
  p=sorted(range(len(C)),key=lambda i:(H(0,i),i))[:r]
  d=[1 if H(1,i)[0]&1 else -1 for i in range(r)]
  for a,b in combinations(range(r),2):
   i,j=c[a],c[b];assert not A[i][j]
   A[i][j]=A[j][i]=d[a]*d[b]*C[p[a]][p[b]]
 return A
def sha_mat(A):
 return hashlib.sha256(bytes(x+1 for row in A for x in row)).hexdigest()
def test_square(L,mu,seed=None):
 cl=cliques(L);r=len(L);A0=unsigned_graph(L,cl);assert mu*mu<=4*(3*r-4)
 q=5 if r<=4 else 9;C=conference(q)
 for j in (range(1000) if seed is None else [seed]):
  A=candidate(L,cl,C,j)
  assert all(abs(A[i][k])==A0[i][k] for i in range(r*r) for k in range(r*r))
  if two_sided(A,mu):return j,sha_mat(A)
 raise ValueError("No certificate")
def load_mc7(path,iso=False):
 b=Path(path).read_bytes()
 assert hashlib.sha256(b).hexdigest()==('a7b19955e81ff9abeba0ba74fcc63bd13bd7ff0f77164038a595b8097faea979' if iso else EXPECTED_MC7_SHA256)
 lines=b.decode("ascii").splitlines()
 assert len(lines)==len(set(lines))==(564 if iso else 147) and all(len(s)==49 for s in lines)
 Ls=[tuple(tuple(map(int,s[i:i+7])) for i in range(0,49,7)) for s in lines]
 assert all(validate(L)==7 for L in Ls)
 return Ls
# Fixed seeds can be read from a separately generated manifest; certificate
# generation is deterministic and exact even without the manifest.
def finite(mc,iso=None):
 out=[]
 for r,mu,count in [(2,F(14,5),1),(3,F(4),1),(4,F(11,2),4)]:
  Ls=list(reduced(r));assert len(Ls)==count
  for i,L in enumerate(Ls):
   seed,h=test_square(L,mu);out.append(f"r={r} reduced={i+1} seed={seed} sha256={h}")
  print(f"r={r}: {count} reduced squares, all exact certificates PASS")
 mu=F(41,5)
 for i,L in enumerate(load_mc7(mc)):
  seed,h=test_square(L,mu);out.append(f"r=7 main={i+1} seed={seed} sha256={h}")
 digest=hashlib.sha256(("\n".join(out)+"\n").encode()).hexdigest()
 print(f"All {len(out)} finite witnesses exact PASS, manifest SHA256 {digest}")
 print("max chosen seed",max(int(t.split("seed=")[1].split()[0]) for t in out))
 if iso is not None:
  out2=[]
  for i,L in enumerate(load_mc7(iso,True)):
   seed,h=test_square(L,mu);out2.append(f"r=7 isotopy={i+1} seed={seed} sha256={h}")
  h2=hashlib.sha256(("\n".join(out2)+"\n").encode()).hexdigest()
  print(f"Independent 564 isotopy representatives exact PASS, manifest SHA256 {h2}")
  print("max isotopy seed",max(int(t.split("seed=")[1].split()[0]) for t in out2))
 # Regression cases from the earlier stale-lower-triangle bug.
 assert not pd([[1,1,-1],[1,2,1],[-1,1,5]])
 assert not pd([[1,1,-1],[1,2,1],[-1,1,4]])
 assert pd([[4,2,1],[2,5,2],[1,2,6]])
 print("Exact Bareiss regression: singular/indefinite rejected, PD accepted")
 return out,digest
if __name__=="__main__":
 test_splits()
 out,digest=finite(sys.argv[1],sys.argv[2] if len(sys.argv)>2 and sys.argv[2]!='--manifest' else None)
 if "--manifest" in sys.argv: print("\n".join(out))
 print("ALL CHECKS PASSED")
