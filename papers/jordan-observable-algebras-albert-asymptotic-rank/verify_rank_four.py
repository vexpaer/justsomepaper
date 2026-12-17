#!/usr/bin/env python3
"""Exact coefficient-determining checks of three rank-four normal forms."""
from itertools import combinations
from fractions import Fraction


def determinant3(x):
    a, b, c = x
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def cross(u):
    a, b, c = u
    return [[0,c,-b],[-c,0,a],[b,-a,0]]


def skewblock(y, v, w):
    a, b = cross(v), cross([-x for x in w])
    return [a[i]+y[i] for i in range(3)]+[
        [-y[j][i] for j in range(3)]+b[i] for i in range(3)]


def pfaffian(x):
    if not x:
        return 1
    return sum((-1)**(j+1)*x[0][j]*pfaffian(
        [[x[k][l] for l in range(1,len(x)) if l!=j]
         for k in range(1,len(x)) if k!=j]) for j in range(1,len(x)))


Z = (0,0,0,0)


def conj(a):
    return (a[0],-a[1],-a[2],-a[3])


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def scale(a,n):
    return tuple(n*x for x in a)


def qmul(a,b):
    w,x,y,z=a
    s,t,u,v=b
    return (w*s-x*t-y*u-z*v, w*t+x*s+y*v-z*u,
            w*u-x*v+y*s+z*t, w*v+x*u-y*t+z*s)


def omuls(a,b):
    # Split doubling. Replacing the second component by i times itself
    # identifies it with the ordinary complexified Cayley doubling.
    x,y=a
    z,w=b
    return add(qmul(x,z),qmul(conj(w),y)),add(qmul(w,x),qmul(y,conj(z)))


def norm(q):
    return sum(a*a for a in q)


def scalar_trace_cube(x, mul, real=lambda x:x):
    return sum(real(mul(mul(x[i][j],x[j][k]),x[k][i]))
               for i in range(4) for j in range(4) for k in range(4))


def real_identity(c):
    d=c[:3]
    a=sum(d)
    y=[[0]*3 for _ in d]
    for i in range(3):
        y[i][i]=2*d[i]
    for i,j,k in ((1,2,3),(2,0,4),(0,1,5)):
        y[i][j]=y[j][i]=c[k]
    u=c[6:]
    x=[[a]+u]+[[u[i]]+[y[i][j]-(a if i==j else 0) for j in range(3)]
               for i in range(3)]
    sk=cross(u)
    return scalar_trace_cube(x,lambda a,b:a*b)==3*determinant3(
        [[y[i][j]+sk[i][j] for j in range(3)] for i in range(3)])


def complex_identity(c):
    y=[c[3*i:3*i+3] for i in range(3)]
    for i in range(3):
        y[i][i]*=2
    a=sum(y[i][i] for i in range(3))//2
    v,w=c[9:12],c[12:15]
    x=[[a]+v]+[[w[i]]+[y[i][j]-(a if i==j else 0) for j in range(3)]
               for i in range(3)]
    return scalar_trace_cube(x,lambda a,b:a*b)==-3*pfaffian(skewblock(y,v,w))


def quaternion_identity(c):
    d=c[:3]
    a=sum(d)
    y=[[Z]*3 for _ in d]
    for i in range(3):
        y[i][i]=(2*d[i],0,0,0)
    xs=[tuple(c[3+4*j:7+4*j]) for j in range(3)]
    u=[tuple(c[15+4*j:19+4*j]) for j in range(3)]
    for i,j,q in zip((1,2,0),(2,0,1),xs):
        y[i][j]=q
        y[j][i]=conj(q)
    x=[[(a,0,0,0)]+[conj(q) for q in u]]+[
        [u[i]]+[minus(y[i][j],(a if i==j else 0,0,0,0)) for j in range(3)]
        for i in range(3)]
    z=[(xs[i],conj(u[i])) for i in range(3)]
    cartan=8*d[0]*d[1]*d[2]-sum(2*d[i]*(norm(z[i][0])-norm(z[i][1])) for i in range(3))
    cartan+=2*omuls(omuls(z[0],z[1]),z[2])[0][0]
    return scalar_trace_cube(x,qmul,lambda q:q[0])==3*cartan


def cubic_grid(n):
    # Basis points recover pure cubes; plus/minus pairs recover both mixed
    # square-linear monomials; triples of ones recover all remaining terms.
    for k in (1,2,3):
        for inds in combinations(range(n),k):
            x=[0]*n
            for i in inds:
                x[i]=1
            yield x
            if k==2:
                x=x[:]
                x[inds[1]]=-1
                yield x


def tight_support_checks():
    from itertools import permutations, product
    from collections import Counter
    row,col=(-4,-1,5),(-30,0,30)
    words=[tuple((i,p[i]) for i in range(3)) for p in permutations(range(3))]
    assert len({a+b for a,b in product(row,col)})==9
    assert all(sum(row[i]+col[j] for i,j in w)==0 for w in words)
    assert set(Counter(x for w in words for x in w).values())=={2}

    edges=list(combinations(range(6),2))
    wt=[6*(1<<i)-63 for i in range(6)]
    matching=[w for w in combinations(edges,3) if len({i for e in w for i in e})==6]
    assert len(matching)==15 and len({wt[i]+wt[j] for i,j in edges})==15
    assert all(sum(wt[i]+wt[j] for i,j in w)==0 for w in matching)
    assert set(Counter(e for w in matching for e in w).values())=={3}

    def matmul(a,b):
        return [[sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)]
                for i in range(3)]
    def unit(i,j):return [[int((r,s)==(i,j)) for s in range(3)] for r in range(3)]
    def madd(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
    X={-2:unit(2,0),-1:madd(unit(1,0),unit(2,1)),
       0:[[1,0,0],[0,-2,0],[0,0,1]],1:madd(unit(0,1),unit(1,2)),2:unit(0,2)}
    weights={(-2,0,2):3,(0,0,0):1,(-2,1,1):3,(-1,-1,2):3}
    counts=Counter()
    for w,q in weights.items():
        assert sum(w)==0
        Y=matmul(matmul(X[w[0]],X[w[1]]),X[w[2]])
        A=matmul(matmul(X[w[1]],X[w[0]]),X[w[2]])
        assert sum(Y[i][i]+A[i][i] for i in range(3))!=0
        for i in w:counts[i]+=q
    assert counts==Counter({i:6 for i in X})
    print("integer tight labels and uniform marginals: dimensions 5, 9 and 15")


def main():
    for n,fn in ((9,real_identity),(15,complex_identity),(27,quaternion_identity)):
        count=0
        for x in cubic_grid(n):
            assert fn(x), (n,x)
            count+=1
        assert count==n*(n+1)*(n+2)//6
        print(f"dimension {n}: {count} exact coefficient-determining evaluations")
    tight_support_checks()
    assert 2*9**6>10**6
    assert 3**3*2**2*15**30>Fraction(1753,100)**30>16**30


if __name__=="__main__":
    main()

