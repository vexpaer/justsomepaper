"""Exact rational certificates for the asymmetric mixed trace lift."""
from fractions import Fraction as F
from pathlib import Path
import json,math
S=10**6
N=6400
X,Y=F(7,8),F(7,16)
assert 2*X+Y==F(35,16)
assert (2*X-1)**2==1-Y and 2*X+Y>=2
params=json.loads(Path(__file__).with_name('params.json').read_text())
B={};U={};checks=0
def Hden(p): 
    assert sum(p)==1 and min(p)>=0
    n=[int(N*x) for x in p]
    assert all(F(k,N)==x for k,x in zip(n,p))
    den=math.prod(k**k for k in n if k)
    return den
def hd(*p):return max(Hden(v) for v in p)
def power(b,e):
    assert e.denominator==1 and e>=0
    return b**int(e)
def floorcert(num,den,p,approx):
    global checks
    # Floating estimate only proposes a grid numerator; exact inequality alone certifies it.
    v=max(0, int(approx*S)-2)
    while v**p*den>num:v-=1
    assert v**p*den<=num
    checks+=1;return v
def logH(p):return -sum(float(x)*math.log2(float(x)) for x in p if x)
def lower(terms,ms,old):
    den=hd(*ms)
    num=N**N
    logv=min(map(logH,ms))
    # Each factor is (integer numerator, rational weight, integer scale)
    for n,e,scale in terms:
        num*=power(n,N*e)
        den*=power(scale,N*e)
        logv+=float(e)*math.log2(n/scale)
    num*=S**N
    return floorcert(num,den,N,2**logv)
B[2]=floorcert(2**7*S**8,1,8,2**float(X))
B[3]=floorcert(2*3**16*S**16,1,16,3*2**(1/16))
for j in range(4,35):
    d,e,pp,qq=params['BP'][str(j)];p,q=F(pp,200),F(qq,200);r=(1-p-q)/2
    assert d+e==j and 0<=r
    B[j]=lower([(B[d],p,S),(B[e],q,S),(d*e,(X+Y)*r,1)],[[p+r,q+r],[p,2*r,q]],None)
U[2]=S
U[3]=floorcert(3**7*S**4,1,4,3**(7/4))
for j in range(4,35):
    k,d,e,aa,bb=params['OP'][str(j)];a,b=F(aa,200),F(bb,200);z=1-a-b
    assert d+e==j and min(a,b,z)>=0
    Z=[(e,2*X*z,1),(d,Y*z,1)]
    if k=='zero':
        u=(a+b)/2
        U[j]=lower([(B[d],a,S),(B[e],b,S),(e,X*a,1),(d,X*b,1)]+Z,[[u,u,z],[a/2,b/2,1-u]],None)
    else:
        U[j]=lower([(U[e],a,S),(B[e],b,S),(d,X*b,1)]+Z,[[b/2,b/2,1-b],[a+b/2,1-a-b/2]],None)
for j in range(22,35):
    assert U[j]>j*j*S,(j,U[j])
print('exact comparisons',checks)
print('lower grid numerators', {j:U[j] for j in range(22,35)})
# Independent integer matrix multiplication of all six signs, off-diagonal 3x3 products span Mat3
import itertools
basis=[]
for i,j in itertools.combinations(range(3),2):
    basis.append((i,j))
for eps in (1,-1):
    mats=[]
    for i,j in basis:
        A=[[0]*3 for _ in range(3)]; A[i][j]=1;A[j][i]=eps;mats.append(A)
    rows=[]
    for A,C in itertools.product(mats,repeat=2):
        rows.append([sum(A[i][k]*C[k][j] for k in range(3)) for i,j in itertools.product(range(3),repeat=2)])
    piv=0
    for c in range(9):
        i=next((i for i in range(piv,9) if rows[i][c]),None)
        if i is None:continue
        rows[i],rows[piv]=rows[piv],rows[i]
        p=rows[piv][c];rows[piv]=[F(x,p) for x in rows[piv]]
        for i in range(piv+1,9):
            m=rows[i][c];rows[i]=[a-m*b for a,b in zip(rows[i],rows[piv])]
        piv+=1
    assert piv==9
print('rank-nine pair product basis, both signs: PASS')
