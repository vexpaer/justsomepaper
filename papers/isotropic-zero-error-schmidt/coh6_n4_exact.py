from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb
N=5
a,b,h,l,r=range(N)
F=[[(2,(a,a)),(4,(b,b)),(-1,())],
[(1,(h,a)),(2,(h,b)),(2,(l,b)),(-1,(a,))],
[(1,(h,a)),(1,(h,b)),(1,(l,a)),(2,(l,b)),(-1,(b,))],
[(2,(a,a)),(8,(a,b)),(4,(b,b)),(-4,(r,)),(-1,(r,)*4)],
[(4,(a,a)),(16,(a,b)),(16,(b,b)),(-1,()),(-4,(r,)),(-6,(r,r)),(-4,(r,)*3),(-1,(r,)*4)]]
def val(poly,x):
 z=0
 for k,ix in poly:
  q=k
  for i in ix:q*=x[i]
  z+=q
 return z
C=tuple(map(Q,("0.426295231277739434562842","0.398918773555380974434871",
    "0.242311766376751659828511","0.162531151781878607197324","0.564693438593324825624128")))
eps=Q(1,10**15)
I=tuple((x-eps,x+eps) for x in C)
J=[[[ (co,ix[:k]+ix[k+1:]) for co,ix in poly for k,x in enumerate(ix) if x==j]
    for j in range(N)] for poly in F]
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
for i in range(N):
    s=Q(0)
    for j in range(N):
        poly=[(Q(i==j),())]+[(-Ji[i][k]*co,ix) for k in range(N) for co,ix in J[k][j]]
        s+=max(map(abs,enclosure(poly)))
    assert s<Q(1,2)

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

S=[(0,1,2,3,4,5),(0,1,2,3,12,13),(0,1,2,13,14,15)]
U=set(combinations(range(16),6)); orbit=[]
P=[[sum(((i>>b)&1)<<c for b,c in enumerate(p)) for i in range(16)] for p in permutations(range(4))]
while U:
 s=min(U);orbit.append(s)
 for pi in P:
  for h0 in range(16):U.discard(tuple(sorted(pi[i]^h0 for i in s)))
assert len(orbit)==50 and all(s in orbit for s in S)
H=(Q(0),C[h],C[l],C[l],C[h])
for s in orbit:
 for shift in (Q(99995,100000)-Q(1,10**10),Q(99995,100000)+Q(1,10**10)):
  assert inertia([[(shift if i==j else -H[(i^j).bit_count()]) for j in s] for i in s])==int(s in S)
assert 5*eps<Q(1,10**10)
assert all(x[0]>0 for x in I)
from rankseven_verify import Iv
x,y,_,_,z=(Iv(*q) for q in I)
orb=[]
for s in S:
 w=[x if sum((i^j).bit_count() in (1,4) for j in s)==3 else y for i in s]
 orb.append([Iv(1)]+[sum(2*w[i]*w[j] for i,j in combinations(range(6),2) if (s[i]^s[j]).bit_count()==q) for q in (3,4)])
def det(M):
 return sum(((-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2)))*M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in permutations(range(3)))
actual=[Iv(1),4*z*z*z,z*z*z*z]
den=det(orb)
weights=[det([actual if j==i else o for j,o in enumerate(orb)])/den for i in range(3)]
assert all(w.lo>0 for w in weights)
print("Exact n=4 coherence-number-six exceptional cutoff checked.",[float(x.lo) for x in weights])

