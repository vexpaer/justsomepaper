"""Independent exact check using direct Pauli amplitudes and SymPy rational inversion."""
import json,pathlib,itertools
from math import comb
from sympy import Matrix,Rational as R
data=json.loads((pathlib.Path(__file__).parent/'factors.json').read_text())
N=16;n=4;f=R(data['fidelity']);r=2*f-1;rho=R(1,10**11)
columns=[];orbits=[]
for X in data['factors']:
    X=Matrix(X); assert X.rank()==5
    P=X*X.T;D=(P*P).trace();mass=[0]*N
    for x,z in itertools.product(range(N),repeat=2):
        v=sum((-1)**((i&z).bit_count()%2)*P[i,i^x] for i in range(N))
        mass[x|z]+=v*v
    assert sum(mass)==N*D
    w=tuple(sum((-1)**((s&t).bit_count()%2)*m for t,m in enumerate(mass))/(N*D) for s in range(N))
    orbit=sorted(set(tuple(w[sum(1<<p[i] for i in range(n) if s>>i&1)] for s in range(N)) for p in itertools.permutations(range(n))))
    orbits.append(orbit);columns.extend(orbit)
C=Matrix.hstack(*(Matrix(w) for w in columns))
rows=Matrix([[sum(v[s] for v in orbit for s in range(N) if s.bit_count()==j)/(len(orbit)*comb(n,j)) for orbit in orbits] for j in range(n+1)])
weights=rows.inv()*Matrix([r**j for j in range(n+1)])
split=Matrix([w/len(orbit) for w,orbit in zip(weights,orbits) for _ in orbit])
piv=[0,10,7,5,74,64,81,83,66,65,11,8,3,54,34,88]
U=C[:,piv].inv()
assert C*split==Matrix([r**s.bit_count() for s in range(N)])
def target(fs):return Matrix([__import__('functools').reduce(lambda a,i:a*(2*fs[i]-1),[i for i in range(n) if s>>i&1],R(1)) for s in range(N)])
base=target([f]*n)
for signs in itertools.product([-1,1],repeat=n):
    b=target([f+s*rho for s in signs]);a=split.copy();delta=U*(b-base)
    for j,v in zip(piv,delta):a[j]+=v
    assert min(a)>0 and C*a==b and sum(a)==1
print('Independent Pauli-only reconstruction: all 16 unequal box corners exact.')
