#!/usr/bin/env python3
"""Reproduce existing OEIS A380179 triangle rows 0..44 exactly, without network."""
from math import factorial,comb
from itertools import chain
from pathlib import Path
import sys
N=44
F=[factorial(i) for i in range(N+3)]
# Independent literal OEIS double sum; use integer common denominator (n+1)!^2.
def literal(n,k):
    den=F[n+1]**2
    total=sum((i+1)**(n-i+j)*(-1)**(k-i)*(den//(F[j]*F[k-i]))
              for i in range(k+1) for j in range(i+2))
    assert total%den==0
    return total//den-comb(n+1,k)
rows1=[[literal(n,k)for k in range(n+1)]for n in range(N+1)]
# r-Stirling decomposition from manuscript, independent of the factorial sums.
tables=[]
for r in range(N+2):
    tab=[[1]]
    for a in range(1,N+2-r):
        old=tab[-1]
        tab.append([(r+b)*(old[b] if b<len(old) else 0)+(old[b-1] if b else 0)
                    for b in range(a+1)])
    tables.append(tab)
rows2=[[-comb(n+1,k)+sum(tables[r][n+1-r][k+1-r] for r in range(k+2))
        for k in range(n+1)]for n in range(N+1)]
assert rows1==rows2
assert all(a[0]==a[-1]==1 and min(a)>=1 for a in rows1)
v=list(chain.from_iterable(rows1))
assert len(v)==1035
def read(f):
    return [tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()
            if l.strip() and not l.startswith('#')]
if len(sys.argv)>1:
    prev=read(sys.argv[1]); assert all(0<=i<len(v) and v[i]==a for i,a in prev)
    print('Official A380179 terms matched:',len(prev))
if len(sys.argv)>2:
    prev=read(sys.argv[2]);test=0
    for n,a in prev:
        if 0<=n<=N+1:
            s=2**n+(sum(rows1[n-1][1:]) if n else 0)
            assert s==a,(n,a,s);test+=1
    print('Official A347420 row-sum identity matches:',test)
out=Path(__file__).with_name('a380179_data.txt')
data=''.join(f'{i} {a}\n'for i,a in enumerate(v))
if out.exists():assert out.read_text()==data
else:out.write_text(data)
print('1035 rows-major terms; direct formula and r-Stirling decomposition agree; positive boundaries pass')
