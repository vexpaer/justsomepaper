"""Rational checks for the five-sparse decomposition, no external dependencies."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial

def eo(n, r):
    plus, minus = (1+r)**n, (1-r)**n
    return (plus+minus)/2-1, (plus-minus)/2

def after(n,r):
    e,o=eo(n,r)
    return e>=Q(3,2) and o*o>24*(2-e)*(e-1)

# Closed-form estimates for n>=200 (see proof).
# 5^(1/200) < 1+1.62/200.
assert (1+Q(162,20000))**200>5
# exp(1.609) < 5-2/200^2 by a Taylor sum plus geometric tail.
x=Q(1609,1000)
exp_upper=sum(x**j/factorial(j) for j in range(25))
exp_upper+=x**25/factorial(25)/(1-x/26)
assert exp_upper<5-Q(2,200**2)
assert Q(162,100)**2/Q(49,10)<Q(543,1000)
assert Q(11,2)*Q(543,1000)**2<2
assert Q(12,5)+Q(543,200000)<Q(2403,1000)
# A lower bound on X-1-2Y.
assert Q(1609,1000)**3/6 * Q(199,200)*Q(198,200)*(6/Q(2403,1000)-Q(5,2)*Q(162,100)/4)>1
# An upper bound on X+2Y and lower bound on remaining total weight.
x=Q(162,100)
tail=x**5/factorial(5)/(1-x/6)
assert x**3/6/Q(2,5) + 2*x**4/factorial(4)/Q(4,5)<5*(1-3*tail)

# Descending replay positivity for all n,j>=4.
assert (1+Q(1,5))**9>5
assert (1+Q(1,2))**4>5
assert Q(49,40)**2 > Q(3,2)
assert 2*Q(49,40)*Q(9,5)/5+Q(9,5)**2/30<1
assert 2*Q(49,40)/5+Q(1,30)<1

# Check base five-word seed profiles explicitly (letters ordered even-even-odd-odd-odd).
pairs=list(combinations(range(5),2))
seeds=[(0,3,1,2,4),(0,3,4,13,14),(0,15,1,2,13)]
for s in seeds:
    assert len(set(s))==5 and all(v.bit_count()%2==int(i>=2) for i,v in enumerate(s))
profiles=[]
for s in seeds:
    odd3=even4a=even4b=0
    for i,j in pairs:
        h=(s[i]^s[j]).bit_count()
        if h==3: odd3+=1
        elif h==4 and j<2: even4a+=1
        elif h==4 and i>=2: even4b+=1
    profiles.append((odd3,even4a,even4b))
print("seed profiles", profiles)
assert profiles==[(1,0,0),(5,0,0),(3,1,1)]
for n in range(4,200):
    lo,hi=Q(0),Q(1)
    for i in range(38):
        mid=(lo+hi)/2
        if after(n,mid):
            hi=mid
        else:
            lo=mid
    e_lo,o_lo=eo(n,lo)
    e_hi,o_hi=eo(n,hi)
    assert e_lo>=Q(3,2) and e_hi<=Q(8,5)
    c_lo,c_hi=o_lo/6,o_hi/6
    s_lo,s_hi=(4-e_hi)/3,(4-e_lo)/3
    m3_lo,m3_hi=comb(n,3)*lo**3,comb(n,3)*hi**3
    m4_hi=comb(n,4)*hi**4
    assert m3_lo/c_hi>1+2*m4_hi/s_lo,n
    # bound tail by 3 times its total distance mass
    tail=(1+hi)**n-sum(comb(n,j)*hi**j for j in range(5))
    assert m3_hi/c_lo+2*m4_hi/s_lo < 5*(1-3*tail),n
print("All 196 exact finite rank-five parity checks pass.")

# n=3 is not governed by the parity-only witness. An algebraic
# distance-weighted witness and matching five-word seed suffice.
from itertools import permutations, product
C=tuple(map(Q, ("0.53699914865759259490","0.41983750739384425444",
    "0.48661358380807239339","0.34973142433177550562","0.69820500892996280076",
    "-0.24082081425271910320","0.74703342585651150121","1.9966880065280159533")))
eps=Q(1,10**15)
I=tuple((x-eps,x+eps) for x in C)
a,b,c,d,r,v,w,l=range(8)
F = [
 [(1,(a,a)),(2,(b,b)),(1,(c,c)),(1,(d,d)),(-1,())],
 [(4,(a,b)),(4,(b,c)),(2,(a,d)),(-3,(r,))],
 [(2,(a,c)),(2,(b,b)),(4,(b,d)),(-3,(r,r))],
 [(2,(c,d)),(-1,(r,r,r))],
 [(2,(b,)),(1,(v,c)),(1,(d,)),(-1,(l,a))],
 [(1,(a,)),(1,(v,b)),(1,(c,)),(1,(v,d)),(-1,(l,b))],
 [(1,(v,a)),(2,(b,)),(1,(w,d)),(-1,(l,c))],
 [(1,(a,)),(2,(v,b)),(1,(w,c)),(-1,(l,d))]]
J=[[[ (co,ix[:k]+ix[k+1:]) for co,ix in poly for k,x in enumerate(ix) if x==j]
    for j in range(8)] for poly in F]
def value(poly,x):
    z=Q(0)
    for co,ix in poly:
        y=Q(co)
        for j in ix:y*=x[j]
        z+=y
    return z

def inverse(A):
    A=[list(row)+[Q(i==j) for j in range(len(A))] for i,row in enumerate(A)]
    m=len(A)
    for k in range(m):
        j=next(i for i in range(k,m) if A[i][k])
        A[k],A[j]=A[j],A[k]
        A[k]=[x/A[k][k] for x in A[k]]
        for i in range(m):
            if i!=k:
                z=A[i][k]
                A[i]=[x-z*y for x,y in zip(A[i],A[k])]
    return [row[m:] for row in A]

def enclosure(poly):
    lo=hi=Q(0)
    for co,ix in poly:
        a=b=Q(co)
        for j in ix:
            tmp=[x*y for x,y in product((a,b),I[j])]
            a,b=min(tmp),max(tmp)
        lo+=a;hi+=b
    return lo,hi

Ji=inverse([[value(poly,C) for poly in row] for row in J])
vals=[value(poly,C) for poly in F]
assert max(abs(sum(x*y for x,y in zip(row,vals))) for row in Ji)<eps/2
for i in range(8):
    s=Q(0)
    for j in range(8):
        poly=[(Q(i==j),())]+[(-Ji[i][k]*co,ix) for k in range(8) for co,ix in J[k][j]]
        s+=max(map(abs,enclosure(poly)))
    assert s<Q(1,2)

def canonical(s):
    return min(tuple(sorted(sum(((i^j)>>b&1)<<c for b,c in enumerate(p)) for i in s))
               for j in range(8) for p in permutations(range(3)))

def inertia(A):
    A=list(map(list,A))
    kneg=0
    for k in range(len(A)):
        z=A[k][k]
        assert z!=0
        kneg+=z<0
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                A[i][j]-=A[i][k]*A[k][j]/z
    return kneg

H=(Q(0),Q(1),C[v],C[w])
for s in combinations(range(8),5):
    for shift in (Q(39,20)-Q(1,10**10), Q(39,20)+Q(1,10**10)):
        assert inertia([[(shift if i==j else -H[(i^j).bit_count()]) for j in s] for i in s])==int(canonical(s)==(0,1,2,3,4))
assert C[l]-eps>Q(39,20) and 4*eps<Q(1,10**10)
assert C[v]-eps>-Q(1,3) and C[w]-eps>0
assert all(I[j][0]>0 for j in (a,b,c,d))
assert 0<I[r][0]<I[r][1]<1
print("Exact n=3 contraction and all 56 support inertia checks pass.")

# Reproducible rank-three and rank-five quantum necessary bounds,
# independent of the diagonal exactness certificates.
def test_quantum(k,f,alpha,M):
    p=[comb(3,j)*f**(3-j)*(1-f)**j for j in range(4)]
    rhs=sum(x/y for x,y in zip(p,alpha))
    z=M/8 if k==3 else 1-Q(9,8)/M
    assert z*rhs < p[0]
t=Q("0.83573681")
h,d=Q("0.97999461"),Q("0.03774221")
x=1-t
slope=3+(4*x*x-8*x**3/9)/(2*t)
intercept=8+3*t*t-4*x**3/3+2*x**4/9-slope*t*t
test_quantum(3,Q("0.72094760766"),(1,h+d,h,h-slope*d),(9+15*h+d*intercept)/8)
# For rank five, use the compact corner projection as the exposed
# moment maximizer for 0 <= ratio <= 3.
h,d,q=Q("0.23897734"),Q("0.05947744"),Q("0.1")
assert 0 <= (h-q)/d <= 3
test_quantum(5,Q("0.851159224"),(1,h+d,h,q),(9+11*(h+d)+3*h+q)/8)
print("Rational quantum upper-bound cases pass.")

from fractions import Fraction as Q
from math import isqrt
from itertools import product
SCALE=10**25
def I(q): return Q(q),Q(q)
def plus(A,B):return A[0]+B[0],A[1]+B[1]
def minus(A,B):return A[0]-B[1],A[1]-B[0]
def mul(A,B):
 z=[a*b for a,b in product(A,B)];return min(z),max(z)
def inv(A):
 assert not A[0]<=0<=A[1]
 return 1/A[1],1/A[0]
def powi(A,n):
 r=I(1)
 for j in range(n):r=mul(r,A)
 return r
def sqrt(A):
 def floor(x):
  w=x*SCALE**2;return Q(isqrt(w.numerator//w.denominator),SCALE)
 return floor(A[0]),floor(A[1])+Q(1,SCALE)
def f(F):
 T=sqrt(mul(I(8),powi(F,3)))
 a=mul(I(Q(1,3)),plus(T,sqrt(minus(I(6),mul(I(2),powi(T,2))))))
 b=mul(I(Q(1,2)),minus(T,a))
 h=sqrt(mul(I(8),powi(minus(I(1),F),3)))
 t=mul(plus(a,h),inv(mul(I(2),b)))
 E=minus(plus(powi(plus(mul(I(2),a),h),2),mul(I(2),powi(a,2))),
         mul(I(24),mul(powi(F,2),minus(I(1),F))))
 return t,E
lo,hi=Q('0.72056262021287'),Q('0.72056262021288')
assert f(I(lo))[1][0]>0>f(I(hi))[1][1]
t=f((lo,hi))[0]
assert 0<t[0]<=t[1]<1
print('Exact rank-three quantum lower-bound radical brackets pass.')


