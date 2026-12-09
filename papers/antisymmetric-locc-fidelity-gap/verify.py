"""Exact arithmetic sanity checks for the explicit instruments and constants."""
from fractions import Fraction as Q
from itertools import combinations, permutations

def sep(d, r):
    w = min(1/(r*r+1), 1/(2*(d-1)*r))
    diag = [[Q(0) for _ in range(d)] for __ in range(d)]
    amp = Q(0)
    for i,j in permutations(range(d), 2):
        for a, ma in ((i,r),(j,Q(1))):
            for b, nb in ((i,Q(1)),(j,r)):
                diag[a][b] += w*ma*nb
        amp += w*(r*r+1)/(d*(d-1))
    c = 2*r/(1+r*r)
    assert all(0 <= x <= 1 for row in diag for x in row)
    assert all(diag[i][j] == (2*w*(d-1)*r if i == j else w*(1+r*r))
               for i in range(d) for j in range(d))
    assert amp == min(1, 1/((d-1)*c))

def interactive(d,s,r):
    assert 1 < r < s*s and r >= s*s/(d-1)
    a, b = s*s/((d-1)*r), Q(1,d-1)
    good = Q(0)
    for i in range(d):
        first = [((r if m == i else 1)/(r+d-1)) for m in range(d)]
        others = [m for m in range(d) if m != i]
        counts = [Q(0)]*d
        for j in others:
            counts[i] += b
            counts[j] += a
            f, g = first[i]*a, first[j]*b
            assert f/g == s*s
            good += (f+g)/(d*(d-1))
        for j,k in combinations(others,2):
            residual = (1-a)/(d-2)
            counts[j] += residual
            counts[k] += residual
            good += (first[j]+first[k])*residual/(d*(d-1))
        assert all(x == 1 for x in counts)
    assert good == (1+(r-1)*a+b)/(r+d-1) > b
    return good

for d in range(3,15):
    for s in (Q(1),Q(11,10),Q(5,4),Q(2),Q(d-1),Q(9),Q(19,2)):
        sep(d,s)
        if s > 1:
            r = (max(Q(1),s*s/(d-1))+s*s)/2
            interactive(d,s,r)
    r = Q(d-1)
    assert interactive(d,r,r) == (1+r*r)/(2*r*r)
print("Checked diagonal separable instruments and the two-way advantage.")
# Exact d=3, target amplitudes 4:1; pure separable success is certain.
ell, mu = Q(1,17), Q(1,3)
eta = min(ell/2,Q(1,4))
c0sq = 4*eta*(1-eta)
L = 1+12/c0sq
assert L == Q(1167,11)
assert Q(8,17) < Q(1,2) and ell > eta and mu > 0
print("Checked rational parameters for a strict SEP versus closure(LOCC) example.")

# Independent rational evaluation of the twirled effects (no numerical LP).
from math import comb

def transform(n,d):
    return [[sum(Q(comb(i,l)*comb(n-i,j-l)*(1-d)**l*(1+d)**(i-l),2**n)
                 for l in range(max(0,j-(n-i)),min(j,i)+1))
             for j in range(n+1)] for i in range(n+1)]

def mul(matrix,vector):
    return [sum(a*b for a,b in zip(row,vector)) for row in matrix]

def valid(n,d,k,m,u,v):
    assert all(0<=vj<=k*uj<=k for uj,vj in zip(u,v))
    mat=transform(n,d)
    assert all(abs(vj)<=uj<=1 for uj,vj in zip(mul(mat,u),mul(mat,v)))
    assert v[-1]==m*u[-1]

def saturation(n,d,k,m):
    T=Q(d+2,d)**n
    g=[Q(d+2,d)**j * Q(d-2,d)**(n-j) for j in range(n+1)]
    A=Q((d-2)*(d+1),d*(d-1))**n
    K=(T-A)/(1-A)
    assert 1<m<=min(k,K)
    if m<=T:
        u=[Q(1)]*(n+1)
        v=[m*g_j/T for g_j in g]
    else:
        e=(m-T)/(m-1)
        h=[Q(d-1,d+1)**(n-j) for j in range(n+1)]
        u=[1-e*h_j for h_j in h]
        v=[g_j-e*h_j for g_j,h_j in zip(g,h)]
    valid(n,d,k,m,u,v)
    assert u[-1]==min(1,(T-1)/(m-1))

for d in range(2,15):
    for n in range(1,10):
        T=Q(d+2,d)**n; A=Q((d-2)*(d+1),d*(d-1))**n; K=(T-A)/(1-A)
        for m in (T,(T+K)/2,K):
            k=-(-m.numerator//m.denominator)
            for actual_k in (k,k+7):
                saturation(n,d,actual_k,m)
print("Checked 702 rational saturation constructions for PPT instruments.")

for d in range(3,31):
    K=d+1+Q(1,d*d-d-1)
    for m in (K,K+Q(1,100),Q(d+2),Q(3*d),Q(100*d)):
        k=-(-m.numerator//m.denominator)
        S=(d+1)*m-2*d
        u=[4*d*(m-1)/((d+1)*S), 2*m/S, 4*d/((d-1)*S)]
        v=[Q(0),2*((d*d-2*d-1)*m+2*d)/((d*d-1)*S),m*u[-1]]
        valid(2,d,k,m,u,v)
        assert u[-1] <= min(1,4*Q(d+1,d*d)/(m-1))
print("Checked 140 rational points on the optimal two-copy tail.")
