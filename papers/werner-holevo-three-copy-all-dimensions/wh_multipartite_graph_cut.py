"""Exact alternating cut-rank sum for complete multipartite qudit graph states."""
from collections import defaultdict
from fractions import Fraction

def rank_quotient(b, left, right, p):
    if not (left or b) or not (right or b):
        return 0
    if left and right:
        return b+1
    if left or right:
        return b
    return b-((b-1)%p==0)

def signed_sum(parts,p):
    q={(0,False,False):1}
    for a in parts:
        t=defaultdict(int)
        for (b,l,r),x in q.items():
            t[b,True,r]+=x*(-1)**a
            t[b,l,True]+=x
            t[b+1,l,r]-=x*(1+(-1)**a)
        q={k:v for k,v in t.items() if v}
    return sum(Fraction(v,p**rank_quotient(*k,p)) for k,v in q.items())

def closed(parts,p):
    e=sum(a%2==0 for a in parts);o=len(parts)-e
    if o%2:return Fraction(0)
    b=2*(1-Fraction(1,p));r=1-Fraction(2,p)
    z=b*r**e
    if o:return z
    return z+b**e/p+(-Fraction(2,p))**e*(p**((e-1)%p==0)-2+Fraction(1,p))

def gauss(M,p):
    if not M:return 0
    i=0
    for j in range(len(M[0])):
        z=next((u for u in range(i,len(M)) if M[u][j]),None)
        if z is None:continue
        M[i],M[z]=M[z],M[i]
        inv=pow(M[i][j],-1,p)
        for u in range(i+1,len(M)):
            a=(M[u][j]*inv)%p
            M[u]=[(x-a*y)%p for x,y in zip(M[u],M[i])]
        i+=1
    return i

def raw(parts,p):
    a=[i for i,n in enumerate(parts) for _ in range(n)];N=len(a)
    v=Fraction(0)
    for s in range(1<<N):
        x=[i for i in range(N) if s>>i&1];y=[i for i in range(N) if not (s>>i&1)]
        R=gauss([[int(a[i]!=a[j]) for j in y] for i in x],p)
        v+=Fraction((-1)**len(x),p**R)
    return v

def parts(n,m=1):
    if not n:
        yield ()
    for a in range(m,n+1):
        for p in parts(n-a,a):yield (a,)+p

if __name__=='__main__':
    k=0;t=0
    for p in (2,3,5,7,11):
        M=0
        for n in range(2,11):
            for a in parts(n):
                x=signed_sum(a,p)
                assert x==closed(a,p)==raw(a,p),(a,p,x,raw(a,p))
                k+=1
        for n in range(2,62,2):
            # Depends only on the number e of even parts and o of odd
            # parts, so minimal sizes 2 and 1 already give the strongest bound.
            for e in range(n//2+1):
                o=n-2*e
                a=(1,)*o+(2,)*e
                x=signed_sum(a,p)
                bound=(2-2*Fraction(1,p))**(n//2)
                assert x==closed(a,p) and 0<=x<=bound,(a,p,x,bound)
                M=max(M,x/bound)
                t+=1
        print(p,M,flush=True)
    print(k,'exact small cut checks,',t,'even/odd profiles')
