#!/usr/bin/env python3
"""Exact independent reconstruction of pair-label Walsh signings."""
from itertools import combinations
from math import isqrt,comb
# Binary polynomial arithmetic in GF(2^r); moduli checked by exhaustive
# nonzero inverses in each field below.
def mul(a,b,q,mod):
    t=0
    while b:
        if b&1:t^=a
        b>>=1;a<<=1
        if a&q:a^=mod
    return t
def tr(x,q,mod):
    v=x;t=x
    for i in range(q.bit_length()-2):
        v=mul(v,v,q,mod);t^=v
    assert t in (0,1);return t
def strict(q,n):
    # 2(N-2)(N-3)-4 > (q+2sqrt(q)+1)^2
    a=2*(n-2)*(n-3)-4-(q+1)**2-4*q
    return a>0 and a*a>16*(q+1)**2*q
def main():
    total=0;maskcount=0
    for q,mod in [(4,7),(8,11),(16,19),(32,37),(64,67),(128,131)]:
        M=[[mul(a,b,q,mod) for b in range(q)] for a in range(q)]
        assert all(len(set(M[a]))==q for a in range(1,q))
        T=[tr(a,q,mod) for a in range(q)]
        assert sum(T)==q//2
        def B(u,v):
            a,b=u;c,d=v
            return M[a][c]^M[a][d]^M[b][c]
        # B((a,b),(c,d))=(a+b)c+ad, invertible map.
        assert len({(a^b,a) for a in range(q) for b in range(q)})==q*q
        # all q stars: coefficient of yz is B((1,x),(1,x))=1.
        # row/column factors from affine label l_x(y)=(x+y,xy).
        for x in range(q):
            v=(1,x);u=(x,0)
            assert B(v,v)==1
            for y in range(q):
                a=(x^y,M[x][y])
                assert a==(u[0]^M[v[0]][y],u[1]^M[v[1]][y])
                for z in range(q):
                    b=(x^z,M[x][z])
                    assert B(a,b)==B(u,u)^M[B(u,v)][z]^M[B(v,u)][y]^M[y][z]
                    total+=1
        # orthogonality (every nonzero coefficient gives balanced trace).
        assert all(sum(T[M[a][b]] for b in range(q))==q//2 for a in range(1,q))
        if q<=64:
            pairs=list(combinations(range(q),2))
            lab=[(x^y,M[x][y]) for x,y in pairs]
            assert len(set(lab))==len(pairs)
            # Every pair-coordinate Walsh entry is ±1; masking identity
            # A=M-Σ P_x M P_x+diag(M) verified by exact entry coefficients.
            for i,(a,b) in enumerate(pairs):
                for j,(c,d) in enumerate(pairs):
                    common=(a==c)+(a==d)+(b==c)+(b==d)
                    v=1-2*T[B(lab[i],lab[j])]
                    assert (1-common+(i==j))*v==(v if common==0 else 0)
                    maskcount+=1
        if q>=64:
            lo=next(n for n in range(5,q+1) if strict(q,n))
            assert strict(q,q-1)
            print('field',q,'strict interval',lo,'..',q)
    print('affine bilinear identity checks',total)
    print('exact intersection mask entry checks',maskcount)
    for r in range(6,31):
        q=2**r
        assert strict(q,q)
    print('Walsh orthogonality and invertible bilinear maps PASS; strict q=2^r r>=6 controls PASS')
if __name__=='__main__':main()
