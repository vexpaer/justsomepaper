#!/usr/bin/env python3
"""Reproduce an extension of OEIS A395452. No network, no submission.
Pass optional official b395452.txt and b084262.txt snapshots to compare.
"""
from itertools import chain
from math import comb, factorial
from pathlib import Path
import sys
N=44

def at(a,k):
    return a[k] if 0<=k<len(a) else 0

# Source definition: second-order Eulerian triangle and binomial transform.
E=[[1]]
for n in range(1,N+1):
    a=E[-1]
    E.append([(k+1)*at(a,k)+(2*n-1-k)*at(a,k-1) for k in range(n+1)])
rows1=[[sum(comb(n,j)*at(E[j],n-k) for j in range(n+1)) for k in range(n+1)]
       for n in range(N+1)]

# Independent recurrence via the lambda=+1 theorem in oeis_a395454_paper.tex.
# P_0=1, P_1=2t; coefficient recurrence from the differential identity.
rows2=[[1],[0,2]]
for n in range(2,N+1):
    a,b=rows2[-1],rows2[-2]
    rows2.append([(n-1+k)*at(a,k)+(n+2-k)*at(a,k-1)-2*(n-1)*at(b,k-1)
                  for k in range(n+1)])
assert rows1==rows2
for n,a in enumerate(rows1):
    assert len(a)==n+1 and min(a)>=0 and a[-1]==2**n
    if n>=2: assert a[0]==0 and a[1]==factorial(n)
v=list(chain.from_iterable(rows1))
assert len(v)==1035

def read(f):
    return [tuple(map(int,l.split())) for l in Path(f).read_text().splitlines()
            if l.strip() and not l.lstrip().startswith('#')]

if len(sys.argv)>=2:
    prev=read(sys.argv[1])
    assert all(0<=i<len(v) and v[i]==a for i,a in prev)
    print(f'Official A395452: {len(prev)} matching terms')
if len(sys.argv)>=3:
    s=read(sys.argv[2])
    assert all(0<=i<=N and sum(rows1[i])==a for i,a in s)
    print(f'Official row sums A084262: {len(s)} matches')

target=Path(__file__).with_name('a395452_data.txt')
new=''.join(f'{i} {a}\n' for i,a in enumerate(v))
if target.exists():
    assert target.read_text()==new
else:
    target.write_text(new)
print(f'{len(v)} terms, rows 0..{N}; two exact constructions agree; boundaries verified')
