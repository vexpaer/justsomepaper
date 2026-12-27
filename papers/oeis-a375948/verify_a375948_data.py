"""Independent integer EGF/recursive checks of A375948 and companions.
Usage: python verify_a375948_data.py b375948.txt b305404.txt b375949.txt
Finite exact checks complement but do not replace unbounded Lean evidence.
"""
from math import comb
from pathlib import Path
from sys import argv

def bfile(path):
    return {int(a[0]):int(a[1]) for row in Path(path).read_text().splitlines()
            if len(a:=row.split())>=2 and not row.startswith('#')}

def coupled(r,N):
    # Solve the two original recurrences successively, not via Stirling transforms.
    a=[1];b=[1]
    for n in range(1,N+1):
        a.append(b[-1]+r*sum(comb(n,j)*a[j] for j in range(n)))
        b.append(b[-1]+sum(comb(n-1,j)*a[j+1] for j in range(n)))
    return a,b

def egf_product(a,b,N):
    return [sum(comb(n,k)*a[k]*b[n-k] for k in range(n+1)) for n in range(N+1)]

def egf_power(a,k,N):
    ans=[1]+[0]*N
    for _ in range(k):ans=egf_product(ans,a,N)
    return ans

if __name__=='__main__':
    data,comp,data3=map(bfile,argv[1:4]);N=80
    S=[[1]]
    for n in range(1,N+2):
        S.append([k*(S[-1][k] if k<n else 0)+(S[-1][k-1] if k else 0) for k in range(n+1)])
    checked=0;public=0;egf=0
    for r in range(13):
        rf=[1]
        for k in range(N+2):rf.append((r*k+1)*rf[-1])
        c=[sum(v*rf[k] for k,v in enumerate(s)) for s in S]
        a=[sum(v*rf[k+1] for k,v in enumerate(s)) for s in S[:-1]]
        aa,bb=coupled(r,N)
        assert aa==a and bb==c[1:]
        for n in range(N+1):
            assert c[n+1]==sum(comb(n,j)*a[j] for j in range(n+1))
            assert (r+1)*a[n]==c[n]+r*c[n+1]
            checked+=1
        if r:
            L=16;D=[1]+[-r]*L
            assert egf_product(D,egf_power(c,r,L),L)==[1]+[0]*L
            assert egf_product(egf_power(D,r+1,L),egf_power(a,r,L),L)==[1]+[0]*L
            egf+=2*(L+1)
        if r==2:
            for n,x in data.items():
                if n<=N:assert a[n]==x;public+=1
            for n,x in comp.items():
                if n<=N:assert c[n]==x;public+=1
        if r==3:
            for n,x in data3.items():
                if n<=N:assert a[n]==x;public+=1
    print(f'{checked} parameter/index pairs, {egf} exact algebraic EGF coefficients, {public} published terms, coupled recurrences and master identities PASS')
