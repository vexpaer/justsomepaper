#!/usr/bin/env python3
"""Exact data extension for existing A375948 and A375949; no network or submission."""
from math import comb
from pathlib import Path
import sys
N=100

def coupled(r):
    a=[1];b=[1]
    for n in range(1,N+1):
        a.append(b[-1]+r*sum(comb(n,j)*a[j] for j in range(n)))
        b.append(b[-1]+sum(comb(n-1,j)*a[j+1] for j in range(n)))
    return a,b

def transform(r):
    s=[[1]]
    for n in range(1,N+2):
        old=s[-1]
        s.append([k*(old[k] if k<n else 0)+(old[k-1] if k else 0) for k in range(n+1)])
    p=[1]
    for k in range(N+2):p.append((r*k+1)*p[-1])
    return ([sum(a*p[k+1] for k,a in enumerate(row))for row in s[:-1]],
            [sum(a*p[k] for k,a in enumerate(row))for row in s])

def read(f):
    return [tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()
            if l.strip() and not l.startswith('#')]

for r,seq,index in [(2,'a375948',1),(3,'a375949',2)]:
    a,b=coupled(r); c,d=transform(r)
    assert a==c and b==d[1:]
    assert all(x>0 for x in a)
    for n,x in enumerate(a):
        assert (r+1)*x==d[n]+r*d[n+1]
    if len(sys.argv)>index:
        prior=read(sys.argv[index]);assert all(0<=i<=N and a[i]==x for i,x in prior)
        print(seq,'official terms matched',len(prior))
    if r==2 and len(sys.argv)>3:
        prior=read(sys.argv[3]);q=[(i,x)for i,x in prior if 0<=i<=N+1]
        assert all(d[i]==x for i,x in q)
        print('A305404 companion matches',len(q))
    path=Path(__file__).with_name(seq+'_data.txt')
    s=''.join(f'{i} {x}\n'for i,x in enumerate(a))
    if path.exists():assert path.read_text()==s
    else:path.write_text(s)
    print(seq,len(a),'terms, independently identical')
