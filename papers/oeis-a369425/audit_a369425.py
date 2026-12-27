from math import comb,isqrt
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit('Usage: python audit_a369425.py b369425.txt')
N=300
def u(k):return (isqrt(8*k+1)-1)//2
def coeff(m,r):
 if r<0:return 0
 if m==0:return int(r==0)
 return sum(comb(m,j)*comb(r-j+m-1,m-1) for j in range(min(m,r)+1))
# Exact source formula T(n,k)=sum_{i=0}^{n-1} choose(n-1,i)choose(k+i,n).
from functools import lru_cache
@lru_cache(None)
def T(n,k):
 return sum(comb(n-1,i)*comb(k+i,n) for i in range(max(0,n-k),n))
# Independent generating function for the existing OEIS sequence.
def a(n):
 return sum(coeff(m,n-m*(m+1)//2) for m in range(1,u(n)+1))
@lru_cache(None)
def b(n):
 return sum(T(n-k+1,u(k)) for k in range(1,n+1))
coeff=lru_cache(None)(coeff)
data=dict(tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l and not l.startswith('#'))
for n in range(1,N+1):
 assert a(n)==data[n],(n,a(n),data[n])
 assert a(n)==b(n)-b(n-2),(n,a(n),b(n)-b(n-2))
print('A369425 first',N,'terms and threshold differences match')
