"""Finite exact checks of the inertia formula and constructive witnesses.
The general proof is the projected-Segre slice, not exhaustive computation.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import prod
checks=0
def ck(a,b=True):
    global checks
    assert a==b,(a,b)
    checks+=1

def maxprod(d,r):
    val=[1]*len(d)
    for _ in range(min(r-1,sum(d)-len(d))):
        j=min((i for i in range(len(d)) if val[i]<d[i]),key=lambda i:val[i])
        val[j]+=1
    return prod(val),tuple(val)

def brute(d,r):
    return max(prod(v) for v in product(*(range(1,x+1) for x in d)) if sum(v)-len(v)<=r-1)
def qmax2(m,n,r):
    if r<=2*m-1:return (r-1)**2//4
    if r<=m+n-1:return (m-1)*(r-m)
    return m*n-r
def count2(m,n):
    J=(m-1)*(n-1)
    return m*(m-1)*(4*m-5)//6+(m-1)*(n-m)*(m+n-1)//2+J*(J-1)//2
for m in range(1,16):
    for n in range(m,16):
        count=0
        for r in range(1,m*n+1):
            b,_=maxprod((m,n),r)
            ck(b,brute((m,n),r))
            ck(b-r,qmax2(m,n,r))
            ck(b>=r)
            count+=b-r
        ck(count,count2(m,n))
        if m==2:ck(count,(n-1)**2)
print('bipartite exact formula assertions',checks)
for t,cap in [(3,5),(4,4),(5,3)]:
    for d in product(range(1,cap+1),repeat=t):
        for r in range(1,prod(d)+1):
            b,v=maxprod(d,r)
            ck(b,brute(d,r));ck(b>=r)
            ck(sum(v)-len(v)<=r-1)
print('all rectangle-budget assertions',checks)
# Known 13 qutrit-qutrit partial-transpose patterns (also all witness patterns).
known={(1,5-i,3+i) for i in range(6)}|{(2,3-i,4+i) for i in range(4)}|{(3,1,5),(3,0,6),(4,0,5)}
actual={(q,9-r-q,r) for r in range(1,10) for q in range(1,qmax2(3,3,r)+1)}
ck(actual,known)
ck(count2(2,4),9);ck((2,3,3) not in {(q,8-r-q,r) for r in range(1,9) for q in range(1,qmax2(2,4,r)+1)})
print('known 2x4 and 3x3 consistency checks',checks)
# Rational orthogonal Helmert vectors on each degree group.
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def proj(v,z):return F(dot(v,z)**2,dot(v,v))
def coords(d):
    allidx=list(product(*(range(x) for x in d)));D=len(allidx)
    by=defaultdict(list)
    for k,t in enumerate(allidx):by[sum(t)].append(k)
    pos=[];anti=[]
    for g in by.values():
        v=[0]*D
        for k in g:v[k]=1
        pos.append(v)
        for j in range(1,len(g)):
            v=[0]*D
            for k in g[:j]:v[k]=1
            v[g[j]]=-j
            anti.append(v)
    ck(len(pos),sum(d)-len(d)+1)
    ck(len(pos)+len(anti),D)
    for i,a in enumerate(pos+anti):
        ck(dot(a,a)>0)
        for b in (pos+anti)[:i]:ck(dot(a,b),0)
    return allidx,pos,anti
# Populate actual rational constructions for all allowed pairs on selected
# rectangles. Product-vector check uses several nonzero integer local vectors;
# the symbolic Mahler inequality gives the universal positivity proof.
for d in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4),(2,2,2),(2,2,3),(2,3,3),(2,2,2,2),(3,3,3)]:
    allidx,p0,ant=coords(d);D=len(allidx);r0=len(p0)
    e=F(1,2*D*4**(r0-1))
    localprofiles=[]
    for n in d:
        localprofiles.append([tuple(int(i==j) for i in range(n)) for j in range(n)]+[tuple((-1)**i for i in range(n)),tuple(i+1 for i in range(n))])
    samples=[]
    for v in product(*localprofiles):
        z=[prod(v[i][ind[i]] for i in range(len(d))) for ind in allidx]
        pp=[proj(a,z) for a in p0+ant]
        norm=dot(z,z)
        ck(sum(pp),norm)
        ck(sum(pp[:r0])>=2*e*norm)
        samples.append((pp,norm))
    # selected rectangle supports every r≥r0 and q with r+q≤D.
    for r in range(r0,D+1):
        for q in range(1,D-r+1):
            # orthogonal group eigenvalue pattern is exactly r +, q -, rest 0.
            eigen=[F(1)]*r+[-e]*q+[F(0)]*(D-r-q)
            ck(sum(x>0 for x in eigen),r);ck(sum(x<0 for x in eigen),q)
            for pp,norm in samples:
                ck(sum(pp[:r])-e*sum(pp[r:r+q])>=e*norm)
print('PASS',checks,'exact assertions, no numerical optimization')
