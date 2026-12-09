"""Exact rational/integer cover of fifteen-factor nonqubit profiles."""
from itertools import combinations, combinations_with_replacement
from math import prod, comb
from fractions import Fraction as F
from functools import cache

def beta(d):
    return F(d-1, 2*d) if d else F(1,2)

def equal_cap(k,d):
    if k<=10 or k==12 or d==3:
        return beta(d)**(k//2)/2**(k%2)
    assert k in (11,13,14,15,16)
    result=min(F(1,2**((k+1)//2)), beta(d)**5*(2*beta(d))**(k-10))
    if k>=12:
        result=min(result,beta(d)**6*(2*beta(d))**(k-12))
    if k>=14:
        result=min(result,F(1,128)*(2*beta(d))**(k-14))
    return result

def combined(H,A,B):
    # H is a cap before appending the last antisymmetric site;
    # A and B cap its two same-block contributions.
    A=min(A,H)
    B=min(B,H)
    if A==B==H:
        return H
    return max(H/2,H-(H-A)*(H-B)/(2*H-A-B))

def decreasing(t):
    return tuple(sorted(t,reverse=True))

@cache
def block_cap(t):
    n=len(t)
    if not t:
        return F(1)
    if t[-1]==1:
        return F(0)
    if t[-1]==2:
        return block_cap(t[:-1])/2
    if t[0]==t[-1]:
        return equal_cap(n,t[0])
    if n==2:
        return beta(t[1])
    if n==3:
        return beta(t[1])/2
    if n==4:
        return beta(t[1])*beta(t[3])
    if n in (5,6) and t[3]<=6:
        return beta(t[1])*beta(t[3])*(F(1,2) if n==5 else beta(t[5]))
    best=equal_cap(n,t[0])
    if n>=6:
        for keep in set(combinations(t,6)):
            if keep[3]>6:
                continue
            dropped=list(t)
            for d in keep:
                dropped.remove(d)
            best=min(best,block_cap(keep)*prod(F(d-1,d) for d in dropped))
    for i,d in enumerate(t):
        if i and t[i-1]==d:
            continue
        rm=t[:i]+t[i+1:]
        H=block_cap(rm)
        best=min(best,H*F(d-1,d))
        for r in range(2,d):
            alpha=F((r+1)*(d-1),(r-1)*(d+1))
            B=min(H,block_cap(decreasing(rm+(r,))))
            best=min(best,alpha*B/(1+(alpha-1)*B/(2*H)))
        for b in range(1,d//2+1):
            A=block_cap(decreasing(rm+(b,)))
            B=block_cap(decreasing(rm+(d-b,)))
            best=min(best,combined(H,A,B))
    return best

@cache
def tail_cap(k,f):
    if k==0:
        return block_cap(f)
    H=tail_cap(k-1,f)
    best=H
    for r in range(3,8):
        A=min(H,tail_cap(k-1,decreasing(f+(r,))))
        alpha=F(r+1,r-1)
        best=min(best,alpha*A/(1+(alpha-1)*A/(2*H)))
    return best

def verify(n,M=14):
    caps={}
    for k in range(1,n+1):
        for d in range(3,M+1):
            h=equal_cap(k,0 if d==M else d)
            caps[k,d]=h.numerator,h.denominator
    strict=0
    tail=0
    remain=[]
    for a in combinations_with_replacement(range(3,M+1),n):
        g=a[::-1]
        odds_lower=prod(g)
        odds_upper=prod(d+2 for d in g)
        q,p=27*(odds_lower+odds_upper),25*odds_lower
        h,j=1,1
        for i,d in enumerate(g):
            u,v=caps[n-i,d]
            if p*j*v>q*h*u:
                strict+=1;break
            if d<M:
                h*=d-1;j*=d
        else:
            for i in range(3,n-2):
                if g[i]>6:
                    continue
                u,v=h,j*8
                for idx in (0,2,i+1):
                    d=g[idx]
                    if d<M:
                        u*=d;v*=d-1
                if p*v>q*u:
                    strict+=1;break
            else:
                remain.append(g)
    min_ratio=None
    for g in remain:
        f=tuple(d for d in g if d<M)
        t=n-len(f)
        if t:
            K=prod(1+F(2,d) for d in f)
            assert K*(1-F(4,M))>1
            tail+=1
        S=block_cap(f)*F(M-1,M)**t
        ratio=F(prod(g),prod(g)+prod(d+2 for d in g))/S
        if ratio<=F(27,25):
            assert t
            ratio=F(prod(g),prod(g)+prod(d+2 for d in g))/tail_cap(t,f)
            print("Compressed tail",g,ratio,flush=True)
        assert ratio>F(27,25),(n,g,ratio)
        min_ratio=ratio if min_ratio is None else min(min_ratio,ratio)
    assert strict+len(remain)==comb(n+M-3,M-3)
    return strict,len(remain),tail,min_ratio

if __name__=='__main__':
    for n in (15,):
        a,b,c,d=verify(n)
        print(f'n={n}: {a} direct boxes, {b} split-bound boxes of which {c} have a tail; minimum split-bound pair {d}',flush=True)
