"""Independent exact verification of support-size refinements. Python 3 stdlib."""
from collections import Counter
from itertools import permutations
from math import comb
import sys

def support(n):
    # Enumerate each single n-cycle once in cycle notation beginning at 1.
    words=set()
    for tail in permutations(range(2,n+1)):
        cyc=(1,)+tail
        p=[0]*n
        for a,b in zip(cyc,cyc[1:]+(1,)): p[a-1]=b
        R=set();minimum=n+1
        for value in reversed(p):
            if value<minimum: R.add(value);minimum=value
        E={v for i,v in enumerate(p,1) if v>i}
        assert R.isdisjoint(E) and 1 in R and n in E
        words.add(tuple(0 if v in R else 1 if v in E else 2 for v in range(2,n)))
    return words

def closed(m):
    D=Counter({(m,0,0):1})
    for r in range(m):
        ell=m-r
        for k in range(1,ell+1):
            z=ell-k
            D[r,k,z]=comb(m,r)*comb(ell-1,z)
    return D

def automaton(m):
    # Prepending any letter to an admissible word with a non-R letter
    # preserves admissibility. Appending R preserves it; an E reset makes
    # any prefix admissible. Track last-non-R in the ordinary three-letter language.
    allR=Counter({(0,0,0):1});E=Counter();N=Counter()
    for _ in range(m):
        A=Counter();B=Counter();C=Counter()
        for D in [allR,E,N]:
            for (r,k,z),v in D.items():
                (A if D is allR else B if D is E else C)[r+1,k,z]+=v
                B[r,k+1,z]+=v;C[r,k,z+1]+=v
        allR,E,N=A,B,C
    return allR+E

def stirling_at_most3(i):
    a=[1,0,0,0]
    for _ in range(i):
        a=[0]+[k*a[k]+a[k-1] for k in range(1,4)]
    return sum(a)

def main():
    checked=0;cycles=0
    for n in range(2,11):
        W=support(n);D=Counter((w.count(0),w.count(1),w.count(2)) for w in W)
        assert D==closed(n-2)
        from math import factorial
        cycles+=factorial(n-1);checked+=len(W)
        assert all(all(x==0 for x in w) or next(x for x in reversed(w) if x!=0)==1 for w in W)
    # Independent prefix DP, not using the binomial formula.
    for m in range(0,41):
        D=closed(m);assert D==automaton(m)
        a=(3**m+1)//2
        assert sum(D.values())==a==stirling_at_most3(m+1)
        assert sum(v for (r,k,z),v in D.items() if k and not z)==2**m-1
        assert sum(v for (r,k,z),v in D.items() if z)==a-2**m
        if m:
            R=sum(r*v for (r,k,z),v in D.items())
            E=sum(k*v for (r,k,z),v in D.items())
            N=sum(z*v for (r,k,z),v in D.items())
            assert 2*R==m*(3**(m-1)+1)
            assert E-N==a-1 and E+N==m*3**(m-1)
    print('cycles',cycles,'distinct support words',checked,'41 exact multivariate DP rows PASS')
    if len(sys.argv)>1:
        b=[]
        for line in open(sys.argv[1]):
            if line.strip() and not line.startswith('#'):
                i,x=map(int,line.split());b.append((i,x))
        # Process all historical b-file rows, including its exceptional index zero.
        a=[1,0,0,0];last=0
        for i,x in b:
            while last<i:
                a=[0]+[k*a[k]+a[k-1] for k in range(1,4)];last+=1
            assert sum(a)==x==(1 if i==0 else (3**(i-1)+1)//2),(i,x)
        print('OEIS live b-file rows independently checked',len(b),'PASS; support size at cycle length n equals a(n-1)')
if __name__=='__main__':main()
