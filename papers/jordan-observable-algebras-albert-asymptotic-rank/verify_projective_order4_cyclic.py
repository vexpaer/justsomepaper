"""Exact endpoint Gram and angular route checks for the order-four link."""
from fractions import Fraction as F

n = 21
D = {0, 1, 4, 14, 16}
assert sorted((a-b) % n for a in D for b in D if a != b) == list(range(1,n))
assert all({(a*i+b)%n for i in D}==D for a,b in [(4,0),(2,14)])
hi = {0:(12,-20,-20,12,12,-20,12,-20,-20,-20),
      1:(3,-29,21,-29,-11,3,-11,21,-11,-29)}
assert {0, 2*0+14} == {0,14} and {pow(4,j,n) for j in range(3)} == {1,4,16}
def idx(i):
    return min(i % n,-i % n)
def minors(a):
    a=[r[:20] for r in a[:20]]
    p=1
    for k in range(20):
        d=a[k][k]
        assert d>0
        for i in range(k+1,20):
            for j in range(k+1,20):
                v=a[i][j]*d-a[i][k]*a[k][j]
                assert v%p==0
                a[i][j]=v//p
        p=d
checks=0
for s in D:
    K={(i-s)%n for i in D}
    rep=0 if s in {0,14} else 1
    multiplier=next(a for a,b in [(1,0),(2,14),(4,0),(16,0)] if (a*rep+b)%n==s)
    shift=[144]+[hi[rep][idx(pow(multiplier,-1,n)*i)-1] for i in range(1,n)]
    for r,den,matching,fwd in [(shift,144,F(2,3),F(1,3)),([20]+[-1]*20,20,F(2,5),F(2,5))]:
        assert sum(r)==0
        A=[[r[(j-i)%n] for j in range(n)] for i in range(n)]
        minors(A)
        for i in range(n):
            for j in range(n):
                assert A[i][j]==A[j][i] and A[i][j]>=-den//2
                step=(j-i)%n
                C=F(sum(r[(step-k)%n] for k in K),2*den)
                assert C==matching if step==0 else C==fwd if step in K else C>-F(1,2)
                checks+=1
        if den==144:
            assert min(F(r[i],den) for i in K if i)>0
            assert min(F(r[i],den) for i in K if i)>=F(1,48)
    # Each route between interiors of distinct edges is a distance
    # between their chosen endpoints plus two affine displacements.
    # Thus inequalities on its length need only be checked at both
    # ends of the displacement interval. Units are pi/3.
    for j in range(1,n):
        endpoint_dist=[[2, 1 if j in K else 3],
                       [1 if (-j)%n in K else 3,2]]
        for a in range(2):
            for b in range(2):
                for theta in [F(0),F(1,2)]:
                    route=lambda i,k:endpoint_dist[i][k]+(theta if i==a else 1-theta)+(theta if k==b else 1-theta)
                    bound=1+2*theta if endpoint_dist[a][b]==1 else 2
                    assert min(route(i,k) for i in range(2) for k in range(2))>=bound
                    if endpoint_dist[a][b]==1:
                        assert route(a,b)==bound
                    checks+=1
print(f'5 cyclic matchings, {checks} exact Gram and route checks, 200 positive principal minors')
