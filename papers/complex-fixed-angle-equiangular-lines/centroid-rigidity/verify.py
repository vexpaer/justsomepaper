"""Exact supporting checks, not a replacement for the analytic proof."""
from fractions import Fraction as Q
from itertools import product
import random
from math import isqrt
rng=random.Random(202612291508)
count=0

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def norm(x): return dot(x,x)
# Rational circle/sphere points, clustered to test the weighted-bin inequality.
for rep in range(1500):
    d=rng.choice([16,64,100,256,400])
    m=rng.randrange(2,24); tau=Q(1,25)
    g=[];z=[];r=[]
    for i in range(m):
        t=Q(rng.randrange(-10,11),100)
        g.append(((1-t*t)/(1+t*t),2*t/(1+t*t)))
        z.append(Q(rng.randrange(0,31),40*isqrt(d)))
        r.append(tuple(Q(rng.randrange(-5,6),100*isqrt(d)) for _ in range(3)))
    s=[tuple(z[i]*v for v in g[i])+r[i] for i in range(m)]
    for i in range(m):
        assert norm(g[i])==1;count+=1
        for j in range(i):
            # use a bin diameter-dependent delta = 2/25 (valid on t in [-.1,.1])
            assert dot(g[i],g[j])>=1-2*tau;count+=1
            assert dot(s[i],s[j])<=Q(1,d);count+=1
    Y=sum(t*t for t in z);L=sum(z)
    lhs=(1-2*tau)*(Y*Y-sum(t**4 for t in z))
    rhs=(L*L-Y)/d+sum(z[i]*z[i]*norm(r[i]) for i in range(m))
    assert lhs<=rhs;count+=1
    full_r=norm(tuple(sum(z[i]*r[i][k] for i in range(m)) for k in range(3)))
    assert full_r==sum(z[i]*z[j]*dot(r[i],r[j]) for i,j in product(range(m),repeat=2));count+=1
    assert L*L<=m*Y;count+=1
print('Weighted-bin rational geometry and Gram/Cauchy checks:',count)

# Exact squared-overlap identities for signed pairs (generic rational complex scalars).
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def scl(z,s):return (s*z[0],s*z[1])
def abssq(z):return norm(z)
base=count
for _ in range(4000):
    A,B,E,F=[tuple(Q(rng.randrange(-20,21),17) for k in range(2)) for j in range(4)]
    mod=[abssq(add(add(A,scl(B,t)),add(scl(E,s),scl(F,s*t)))) for s,t in product([-1,1],repeat=2)]
    assert sum(mod)==4*sum(map(abssq,(A,B,E,F)));count+=1
    # Walsh sign coefficients for cross terms (conjugate real dot).
    assert sum(s*t*v for (s,t),v in zip(product([-1,1],repeat=2),mod))==8*(dot(A,F)+dot(B,E));count+=1
    assert sum(t*v for (s,t),v in zip(product([-1,1],repeat=2),mod))==8*(dot(A,B)+dot(E,F));count+=1
    # Exact scalar expansion of |1-1/d + inner/d|^2.
    d=rng.randrange(4,600)
    G=(Q(rng.randrange(-10,11),10),Q(rng.randrange(-10,11),10))
    v=(1-Q(1,d)+G[0]/d,G[1]/d)
    assert abssq(v)==1-2*(1-G[0])/d+abssq((G[0]-1,G[1]))/(d*d);count+=1
print('Signed overlap / spherical imaginary kernel identities:',count-base)

# Full-star sign-distance and norm-three overlap relations.
base=count
for d in range(12,513):
    t=Q(d-6,d-2); c2=Q(2,d-2)
    assert t+d*c2==3 and t+2*c2==1;count+=2
    for H in range(d+1):
        v=t+c2*(d-2*H)
        assert v==3-Q(4*H,d-2);count+=1
        assert (v*v==1)==(2*H==d-2 or H==d-2);count+=1
print('Full-star exact overlap and Hamming-distance checks:',count-base)
base=count
# Sylvester Hadamard construction through order 256; every pair of row signs checked.
H=[[1]]
for h in [2**i for i in range(1,9)]:
    H=[r+r for r in H]+[r+[-v for v in r] for r in H]
    if h<16:continue
    d=h+2;R=[(1,1,*[s*v for v in row]) for row in H for s in (-1,1)]
    for i,ri in enumerate(R):
        for rj in R[:i]:
            dist=sum(a!=b for a,b in zip(ri,rj))
            assert dist in (h//2,h);count+=1
print('Full-star Sylvester extension checks:',count-base)
print('TOTAL EXACT SUPPORTING CHECKS:',count)
