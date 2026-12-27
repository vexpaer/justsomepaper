"""Exact tests of binary-row conjugation and corrected first identity."""
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import sys

def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def B(n,j):
    if j<0:return 0
    if j==0:return 1
    if n==0:return 0
    s=B(n//2,j)+B(n//2,j-1)
    return s if n%2 else ((n//2).bit_count()-j+1)*s

@lru_cache(None)
def R(n):
    if n==0:return (0,)
    p=R(n//2)
    if n%2:return (0,)+p
    w=(n//2).bit_count()
    return (0,)+tuple(j*p[j]+w*comb(w,j-1) for j in range(1,w+1))

def Q(n):
    w=n.bit_count()
    return tuple(sum(B(n,l)*(-1)**(j-l)*comb(w-l,j-l) for l in range(j+1))
                 for j in range(w+1))

@lru_cache(None)
def stir(n,k):
    if k<0 or k>n:return 0
    if n==0:return int(k==0)
    return k*stir(n-1,k)+stir(n-1,k-1)

def top(n):
    return B(n,n.bit_count())

def first_update(k,m,j):
    w=k.bit_count();W=w+1
    return B((2**m)*((2**W)-1),j)+sum(
        (-1)**(w-i)*R(k)[i]*(i+1)**m*choose(i,j-W+i)
        for i in range(1,w+1))

def read_bfile(path):
    return [tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()
            if l.strip() and not l.startswith('#')]

if __name__=='__main__':
    # Independently generate the original recurrences; no use of corrected
    # formula in the input rows.
    qchecks=0
    for k in range(4096):
        w=k.bit_count();q=Q(k);r=R(k)
        assert q[0]==1 and len(r)==w+1 and r[0]==0
        assert B(k,w+1)==0
        for j in range(1,w+1):
            assert q[j]==(-1)**(j+1)*r[w+1-j];qchecks+=1
        for j in range(w+1):
            assert B(k,j)==sum(q[l]*choose(w-l,j-l) for l in range(j+1))
    allrows=topchecks=0
    for k in range(512):
        w=k.bit_count()
        for m in range(17):
            n=(2**m)*(2*k+1)
            for j in range(w+2):
                assert B(n,j)==first_update(k,m,j)
                allrows+=1
            assert top(n)==top((2**m)*(2**(w+1)-1))+sum(
                (-1)**(w-i)*R(k)[i]*(i+1)**m for i in range(1,w+1))
            topchecks+=1
    baselines=0
    for n in range(13):
        for m in range(31):
            c=sum(stir(n+1+i,n+1) for i in range(max(0,m-n)))
            assert top(2**m*(2**n-1))==(n+1)**m-n*factorial(n)*c
            baselines+=1
    for m in range(1,31):
        assert top(2**m)==m+1 and top(0)==1
    print('Conjugation:',qchecks,'exact nonconstant coefficients; 4096 direct binary rows')
    print('Corrected formula:',topchecks,'top entries;',allrows,'full row entries')
    print('All-ones identity:',baselines,'exact entries; 30 literal counterexamples k=0')
    if len(sys.argv)==3:
        a=read_bfile(sys.argv[1]);r=read_bfile(sys.argv[2]);flat=[]
        for n in range(1,4096):
            row=R(n)
            if any(row):flat.extend(row[1:])
            if len(flat)>r[-1][0]:break
        assert all(top(n)==v for n,v in a)
        assert all(flat[n]==v for n,v in r)
        print('Live OEIS data:',len(a),'A380944 and',len(r),'A380971 terms match')
    print('PASS')
