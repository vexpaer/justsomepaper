"""Exact certificate for the flat-six global-fidelity construction."""
from rankseven_verify import Iv,Q,comb,factorial
from itertools import combinations
import math

# Each vector is (distance-one count, distance-three count, distance-four count).
# The fifth-coordinate special seed is handled separately.
seeds={(7,2,0):(0,4,8,10,12,14),(5,4,2):(0,7,8,12,14,15),(4,5,2):(0,7,8,11,12,15),
       (4,4,3):(0,6,7,8,9,15),(2,7,0):(0,7,10,11,12,13)}
for s in combinations(range(1,16),5):
 s=(0,)+s
 d=[(i^j).bit_count() for i,j in combinations(s,2)]
 if (d.count(1),d.count(3),d.count(4))==(4,4,1):
  seeds[(4,4,1)]=s
  break
special=(0,14,15,16,30,31)
speciald=[(i^j).bit_count() for i,j in combinations(special,2)]
assert [speciald.count(j) for j in range(1,6)]==[5,2,2,4,2]
# At j=n use an antipodal translate of the triangle, giving three
# top and six second-level cross edges using exactly n coordinates.
for n in range(6,11):
    A=(0,3,5);B=tuple(i^(2**n-1) for i in A)
    x=[(i^j).bit_count() for i in A for j in B]
    assert x.count(n)==3 and x.count(n-2)==6
    A=(0,3,5);B=tuple(i^((2**(n-2)-1)<<3) for i in A)
    x=[(i^j).bit_count() for i in A for j in B]
    assert x.count(n)==6 and x.count(n-2)==3
    assert max(A+B)<2**(n+1)
for (u,v,w),s in seeds.items():
 d=[(i^j).bit_count() for i,j in combinations(s,2)]
 assert (d.count(1),d.count(3),d.count(4))==(u,v,w)

def inverse(A):
    n=len(A)
    A=[list(map(Q,row))+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for k in range(n):
        j=next(i for i in range(k,n) if A[i][k])
        A[k],A[j]=A[j],A[k]
        A[k]=[x/A[k][k] for x in A[k]]
        for i in range(n):
            if i!=k:
                z=A[i][k]
                A[i]=[x-z*y for x,y in zip(A[i],A[k])]
    return [row[n:] for row in A]
simplexes=[[(7,2,0),(5,4,2),(4,5,2),(4,4,3)],
           [(7,2,0),(4,5,2),(4,4,3),(2,7,0)],
           [(7,2,0),(4,4,1),(4,5,2),(2,7,0)]]
invs=[inverse([list(row) for row in zip(*[(*p,1) for p in s])]) for s in simplexes]

N=4000
J=16
tlo,thi=Q(1791759,1000000),Q(17922,10000)
assert (1+thi/N)**N>6
assert sum(tlo**j/factorial(j) for j in range(31))+tlo**31/factorial(31)/(1-tlo/32)<6
tt=Q(11,5)
assert (1+tt/5)**5>6
assert tt*tt/42<1

def check(n):
    if n is None:
       V=[Iv(3*comb(N,j)*(tlo/N)**j,3*thi**j/factorial(j)) for j in range(1,J+3)]
    else:
       d0=2**34;k=math.floor(math.expm1(math.log(6)/n)*d0)
       lo,hi=Q(k-2,d0),Q(k+3,d0)
       assert (1+lo)**n<6<(1+hi)**n
       V=[Iv(3*comb(n,j)*lo**j,3*comb(n,j)*hi**j) if j<=n else Iv(0) for j in range(1,J+3)]
    b=[Iv(0)]*(J+3)
    for j in range(J+1,J+3):b[j]=Iv(0,V[j-1].hi/(3 if n==j else 6))
    tail=tt**(J+1)/factorial(J+1)/(1-tt/(J+2)) if n is None or n>J else 0
    W=Iv(1-tail,1)
    for j in range(J,5,-1):
        if n is not None and j>n:continue
        m=V[j-1]-(6 if n==j+2 else 3)*b[j+2]
        d=3 if n==j else 6
        b[j]=Iv(max(0,m.lo/d),m.hi/d)
        W=W-b[j]
    p=(V[4]-(6 if n==7 else 3)*b[7])/2
    assert p.lo>0
    rest=[V[0]-5*p,V[2]-2*p,V[3]-4*p-(6 if n==6 else 3)*b[6],W-p]
    hi=-1
    for i,inv in enumerate(invs):
        if n is None and i!=2:continue
        got=[sum(q*x for q,x in zip(row,rest)) for row in inv]
        if min(v.lo for v in got)>0:hi=i
    assert hi>=0,n
    return hi
print("uniform n>=4000 simplex",check(None))
used={0:0,1:0,2:0}
for n in range(5,N):used[check(n)]+=1
print("All exact finite flat-six mixtures pass:",used)

