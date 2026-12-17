from fractions import Fraction as Q
from itertools import combinations
from math import comb
from rankseven_verify import Iv

def inv(A):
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
def K(d,j,n):
    return sum((-1)**i*comb(j,i)*comb(n-j,d-i) for i in range(max(0,d-(n-j)),min(d,j)+1))
t=Q(3,5)
A1=(1+2*t)**2+2;A3=(1-2*t)**2
p=(Q(9,24),A1/24,(15-A1-A3)/24,A3/24,Q(0))
R=[sum(K(d,j,4)*p[j] for j in range(5)) for d in range(1,5)]
assert tuple(R)==(Q(31,15),Q(118,75),Q(14,15),Q(32,75))
seeds=[(0,4,8,10,12,14),(0,8,10,12,14,15),(0,5,6,9,10,15)]
D=[]
for s in seeds:
    ds=[(i^j).bit_count() for i,j in combinations(s,2)]
    D.append([Q(ds.count(i),3) for i in range(1,5)])
D.append(R)
assert all(sum(x)==5 for x in D)
G=inv([list(row) for row in zip(*[[1,x[0],x[1],x[2]] for x in D])])
a,b=Q("0.565084580073287"),Q("0.565084580073288")
assert (1+a)**4<6<(1+b)**4
T=[Iv(1)]+[Iv(comb(4,j)*a**j,comb(4,j)*b**j) for j in range(1,4)]
P=[sum(k*x for k,x in zip(row,T)) for row in G]
assert all(v.lo>0 for v in P)
print("exact four-copy Schmidt-number-six global saturation verified",[float(v.lo) for v in P])

# Full mask profile of the entangled projector in the bit convention
# with identity at bit 3. Build it independently from Pauli words.
from itertools import product,permutations
from collections import defaultdict
sparse=defaultdict(Q)
sparse[0,0]=Q(1)
# (iY)^⊗3 conjugation takes basis index i to 7^i with sign (-1)^(3-wt(i)).
sparse[1,1]=Q(4,5);sparse[2,2]=Q(4,5)
sparse[5,5]=Q(1,5);sparse[6,6]=Q(1,5)
sparse[1,5]=sparse[5,1]=Q(2,5)
sparse[2,6]=sparse[6,2]=-Q(2,5)
Pmask=[Q(0)]*16
# Use iY rather than Y: the squared modulus is unchanged.
for paulis in product(range(4),repeat=3):
    mask=sum((x!=0)<<j for j,x in enumerate(paulis))
    trace=Q(0)
    for k in range(8):
        v=k;sign=1
        for j,p0 in enumerate(paulis):
            bit=k>>j&1
            if p0 in (1,2):v^=1<<j
            if p0==2 and not bit:sign=-sign
            if p0==3 and bit:sign=-sign
        trace+=sign*sparse[k,v]
    Pmask[mask]+=trace*trace/24
assert sum(Pmask)==1
Rmask=[sum((-1)**((t&m).bit_count())*q for t,q in enumerate(Pmask)) for m in range(16)]
assert [sum(Rmask[m] for m in range(16) if m.bit_count()==j) for j in range(1,5)]==R
print("Rmask",Rmask)
profiles=[[Q(1)]+[Q(sum((i^j)==m for i,j in combinations(s,2)),3) for m in range(1,16)] for s in seeds]+[Rmask]
def perm(m,x):return sum(((m>>i)&1)<<t for i,t in enumerate(x))
cols=[[v[perm(i,p)] for i in range(15)] for v in profiles for p in permutations(range(4))]
def select_basis(cols):
    pivots=[];selected=[]
    for i,co in enumerate(cols):
        x=list(co)
        for j,v in pivots:
            d=x[j];x=[a-d*b for a,b in zip(x,v)]
        pos=next((j for j,y in enumerate(x) if y),None)
        if pos is None:continue
        f=x[pos]
        pivots.append((pos,[y/f for y in x]))
        selected.append(i)
    return selected
basis=select_basis(cols)
assert len(basis)==15
Mi=inv([list(row) for row in zip(*(cols[i] for i in basis))])
rad=Q(1,10**7)
norm=max(sum(abs(x) for x in row) for row in Mi)
assert 4*rad*norm < min(x.lo for x in P)/24
print("exact mask completion: inverse row norm",norm,"basis",basis)

