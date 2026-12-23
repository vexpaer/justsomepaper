"""Independent exact audit of A380179 and its two related sequences.
Usage: python verify_a380179_data.py A380179.html b347420.txt b108087.txt
The script compares three public data sets and does not replace the Lean proof.
"""
from fractions import Fraction
from math import comb,factorial
from pathlib import Path
from sys import argv
import re,html

def terms(p):
    return {int(s[0]):int(s[1]) for l in Path(p).read_text().splitlines()
            if len(s:=l.split())>=2 and not l.startswith('#')}

def literal(n,k):
    return -comb(n+1,k)+sum(Fraction((i+1)**(n-i+j)*(-1)**(k-i),factorial(j)*factorial(k-i))
        for i in range(k+1) for j in range(i+2))

def shifted_tables(N):
    tables=[]
    for r in range(N+1):
        tab=[[1]]
        for a in range(1,N-r+1):
            old=tab[-1]
            tab.append([(r+b)*(old[b] if b<len(old) else 0)+(old[b-1] if b else 0)
                        for b in range(a+1)])
        tables.append(tab)
    return tables

if __name__=='__main__':
    text=Path(argv[1]).read_text(); row=re.search(r'<div class=seqdata>([^<]+)</div>',text)
    assert row
    public=[int(x.strip()) for x in html.unescape(row[1]).split(',')]
    b347420=terms(argv[2]); b108087=terms(argv[3])
    N=81;t=shifted_tables(N)
    def T(n,k):
        return -comb(n+1,k)+sum(t[r][n+1-r][k+1-r] for r in range(k+2))
    def B(n,r):return sum(t[r][n-r])
    a=[T(n,k) for n in range(N) for k in range(n+1)]
    assert a[:len(public)]==public
    for n in range(31):
        for k in range(n+1):assert literal(n,k)==T(n,k)
    c=0;d=0
    for n in range(N+1):
        for r in range(n+1):
            i=n*(n+1)//2+r
            if i in b108087:assert B(n,r)==b108087[i];c+=1
        v=sum(B(n,r) for r in range(n+1))
        if n in b347420:assert v==b347420[n];d+=1
        assert 2**n+sum(T(n-1,k) for k in range(1,n))==v
    # Enumerate actual restricted-growth strings separately (up to n=10).
    # A partition with initial distinct marked blocks contributes k+1
    # for the length k of its maximal initial sequence 0,1,...,k-1.
    def rgs(n):
        def go(pref,nb):
            if len(pref)==n:
                yield tuple(pref);return
            for b in range(nb+1):
                yield from go(pref+[b],max(nb,b+1))
        yield from go([],0)
    counted=0
    for n in range(11):
        total=0
        for seq in rgs(n):
            k=0
            while k<n and seq[k]==k:k+=1
            total+=k+1;counted+=1
        assert total==sum(B(n,r) for r in range(n+1))
    print(f'{counted} enumerated set partitions, n=0..10, separate marked-prefix definition PASS')
    for n in range(N):
        assert T(n,0)==T(n,n)==1
        for k in range(n+1):assert T(n,k)>=t[0][n+1][k+1]>=1
    print(f'A380179 {len(public)} published entries; 496 independently evaluated rational double sums; {c} r-Bell terms; {d} row-sum sequence terms; 82 exact row-sum identities; 3321 positive and boundary entries PASS')
