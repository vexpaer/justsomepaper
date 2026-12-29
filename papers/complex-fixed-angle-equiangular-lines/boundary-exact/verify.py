"""Exact rational supporting checks, not a proof of the eventual theorem."""
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(20261229)
counts={}
def check(key,condition):
    assert condition,key
    counts[key]=counts.get(key,0)+1
# Projection polynomial and residual trace difference.
for W3 in range(90,701):
    W=F(W3,3)
    for j in range(-5,6):
        x=F(j,10)/W
        L=W-x
        p=L**3-(W+1)**2*L+2*W*(W+1)
        check("projection polynomial",p==W+(-2*W*W+2*W+1)*x+3*W*x*x-x**3)
        diff=(2*W-L)**2-W*(W*(W+1)-L*L)
        check("residual difference",diff==(L-W)*((W+1)*(L+W)-4*W))
# Cross-edge inequality exactly factors as a square.
for x,y in product(range(-40,41),repeat=2):
    x,y=F(x,13),F(y,17)
    check("cross-edge coercivity",(x-y)**2-x*x/10+y*y/9==F(9,10)*(x-F(10,9)*y)**2)
# Cauchy lower bound for the two strong neighbours: use rational unit-circle
# coordinates, so all inner product comparisons are exact. Real examples can
# hit the worst possible sign alignment; complex phases cannot do worse by CS.
samples=[]
for q in range(1,1001):
    t=F(q,10000)
    a=(1-t*t)/(1+t*t); b=2*t/(1+t*t)
    if a*a>F(949,1000): samples.append((a,b))
for _ in range(10000):
    a,b=rng.choice(samples); c,d=rng.choice(samples)
    val=a*c-b*d
    check("strong-edge closure",val>0 and val*val>F(4,5))
# Weighted graphs including saturated finite components, deficient components,
# and sparse couplings between B and near-triangle blocks.
def add(C,i,j,w):
    C[i][j]+=w; C[j][i]+=w
def quad(C,h):
    return sum(h[i]*h[i]-sum(C[i][j]*h[i]*h[j] for j in range(len(h))) for i in range(len(h)))
def lform(C,B,x):
    return sum(C[i][j]*(x[i]-x[j])**2 for i in B for j in B if i<j)+sum((1-sum(C[i][j] for j in B))*x[i]**2/10 for i in B)
for case in range(300):
    # B contains a saturated 4-cycle, a deficient weighted path and an isolated vertex.
    b=8; m=rng.randrange(1,9); n=b+3*m
    C=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in [(0,1),(1,2),(2,3),(3,0)]:add(C,i,j,F(1,2))
    add(C,4,5,F(3,10));add(C,5,6,F(1,4))
    for t in range(m):
        a=b+3*t
        for i,j in [(a,a+1),(a+1,a+2),(a,a+2)]:add(C,i,j,F(9,20))
    for _ in range(10*m):
        i=rng.randrange(4,b);j=rng.randrange(b,n)
        w=min(F(1,100),1-sum(C[i]),1-sum(C[j]))
        if w>0:add(C,i,j,w)
    check("graph admissibility",all(sum(row)<=1 and max(row)<=F(1,2) for row in C))
    deleted={0}|{b+3*t for t in range(m)}
    for _ in range(15):
        h=[F(0) if i in deleted else F(rng.randrange(-20,21),7) for i in range(n)]
        x=h[:b]; y=h[b:]
        lhs=quad(C,h)
        rhs=lform(C,range(b),x)+(F(2,5)-F(1,9))*sum(t*t for t in y)
        check("Dirichlet comparison",lhs>=rhs)
    check("survivor count",3*(n-len(deleted))>=2*n)
# Exact Eisenstein integer representation a+b*omega for the lower construction.
def norm(z):a,b=z;return a*a-a*b+b*b
def mul(x,y):
    a,b=x;c,d=y;return a*c-b*d,a*d+b*c-b*d
def conj(x):a,b=x;return a-b,-b
roots=[(1,0),(0,1),(-1,-1)]
for d in range(1,101):
    for i,j in product(range(3*d),repeat=2):
        if i==j:continue
        corr=mul(conj(roots[i%3]),roots[j%3]) if i//3==j//3 else (0,0)
        check("trine lower Gram",norm((1+corr[0],corr[1]))==1)
print(counts)
print("Total exact supporting checks:",sum(counts.values()))
