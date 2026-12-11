from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb

N=12
S=[(0,1,2,3,4,5,6),(0,1,2,3,4,8,12)]
A=[tuple(i.bit_count() for i in ss) for ss in S]
D=[[[ (x^y).bit_count() for y in ss ] for x in ss] for ss in S]
w0=6;r=10;p=11
F=[]
for k in range(2):
 offset=3*k
 F.append([(1,(a+offset,a+offset)) for a in A[k]]+[(-1,())])
 for a in range(3):
  i=A[k].index(a)
  F.append([(1,(w0+h-1,b+offset)) for h,b in zip(D[k][i],A[k]) if h]+[(-1,(a+offset,))])
for h in range(1,5):
 f=[]
 for k in range(2):
  offset=3*k
  for i,j in combinations(range(7),2):
   if D[k][i][j]!=h:continue
   t=(A[k][i]+offset,A[k][j]+offset)
   if k==0:f.append((2,t+(p,)))
   else:f.extend([(2,t),(-2,t+(p,))])
 f.append((-comb(4,h),(r,)*h))
 F.append(f)
def val(poly,x):
    z=0
    for co,ix in poly:
        y=co
        for j in ix:y*=x[j]
        z+=y
    return z
C=tuple(map(Q,("0.3810373958063506068047","0.413246909228915991589","0.3378813791038499486453",
    "0.4418221245978798430525","0.3447516519977420406356","0.4058191740141947784741",
    "0.3538956690699786227192","-0.05692478885607003675122","0.2554088597196476546093","0.02674176116831506203148",
    "0.6228152335739395785681","0.5431834965904984399555")))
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

U=set(combinations(range(16),7)); orbit=[]
P=[[sum(((i>>b)&1)<<c for b,c in enumerate(p)) for i in range(16)] for p in permutations(range(4))]
while U:
 s=min(U);orbit.append(s)
 for pi in P:
  for h in range(16):U.discard(tuple(sorted(pi[i]^h for i in s)))
assert len(orbit)==56 and all(s in orbit for s in S)
H=(Q(0),)+C[w0:w0+4]
for s in orbit:
 for shift in (Q(997,1000)-Q(1,10**10),Q(997,1000)+Q(1,10**10)):
  assert inertia([[(shift if i==j else -H[(i^j).bit_count()]) for j in s] for i in s])==int(s in S)
assert 6*eps<Q(1,10**10)
assert all(I[a][0]>0 for a in range(6))
assert 0<I[r][0]<I[r][1]<1 and 0<I[p][0]<I[p][1]<1
assert 4*I[w0][0]+12*I[w0+1][0]>0
assert I[w0+2][0]>0 and I[w0+3][0]>0
print("n=4, rank seven exact root contraction and all 56 orbit inertia checks pass.")

