from fractions import Fraction as Q
from math import prod,comb,factorial
from pathlib import Path
import json
DATA=json.loads(Path(__file__).with_name("rank16-codes.json").read_text())

K=34
R=Q(13,4)
assert (1+R/9)**9>16
assert 3*R/13+3*R*R/(13*14)+R**3/(13*14*15)<1
tail=2*(K+4)**3*R**(K+1)/factorial(K+1)
assert Q(K+5,K+4)**3*R/(K+2)<Q(1,2)
N0=40
loglo=8*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(32))
loghi=loglo+Q(8,65*3**65)/Q(8,9)
assert loglo<loghi<Q(14,5)

def invert(M):
    n=len(M)
    A=[[Q(z) for z in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        pivot=next(j for j in range(i,n) if A[j][i])
        A[i],A[pivot]=A[pivot],A[i]
        a=A[i][i];A[i]=[z/a for z in A[i]]
        for j in range(n):
            if j==i:continue
            a=A[j][i]
            if a:A[j]=[x-a*y for x,y in zip(A[j],A[i])]
    return [row[n:] for row in A]
def load(key):
    codes=DATA[key]; k=len(codes)
    hist=[]
    for c in codes:
        assert len(c)==15 and all(isinstance(z,int) and z>=0 for z in c)
        w=[sum(c[j-1] for j in range(1,16) if (i&j).bit_count()%2) for i in range(1,16)]
        assert 0<min(w)<=max(w)<=k
        hist.append([w.count(j) for j in range(1,k+1)])
    H=list(zip(*hist))
    B=invert(H)
    coeff=[]
    def pp(l,j):return 0 if l<j else (-1)**(l-j)*comb(l-j+2,2)
    ss=[sum(pp(l,j) for j in range(12,l+1)) for l in range(K+1)]
    for a in B:
        out=[]
        error=tail*(sum(abs(a[j-1])*comb(3,j) for j in range(1,4))+8*sum(abs(a[j-1]) for j in range(9,k+1)))
        for l in range(K+1):
            z=a[l-1] if 1<=l<=k else Q(0)
            z-=sum(a[j-1]*comb(3,j) for j in range(1,4))*ss[l]
            z-=sum(a[j-1]*sum(comb(3,v)*pp(l,j+3-v) for v in range(4) if j+3-v>=12) for j in range(9,k+1))
            out.append(z)
        coeff.append((out,error))
    return codes,coeff

def witness(C,M):
    out=[]
    for a,err in C:
        lo=-err
        for z,(x,y) in zip(a,M):
            lo += z*x if z>=0 else z*y
        out.append(lo)
    return out

Bo=1<<52
fm=Q(1)
for n in range(9,N0):
    co,C=load(str(n))
    assert max(sum(c) for c in co)<=n
    lo,hi=0,Bo
    T=16*Bo**n
    while lo+1<hi:
        m=(lo+hi)//2
        if (Bo+m)**n<=T:lo=m
        else:hi=m
    r0,r1=Q(lo,Bo),Q(hi,Bo)
    M=[(comb(n,j)*r0**j,comb(n,j)*r1**j) for j in range(K+1)]
    v=witness(C,M)
    assert min(v)>0,(n,list(map(float,v)))
    fm=min(fm,min(v))
assert fm>0

def lamb(L,x):
    return sum(L**k*x**(k-1)/factorial(k) for k in range(1,13))
def intervals(a,b):
    Ll=lamb(loglo,a); Lu=lamb(loghi,b)+2*loghi**13*b**12/factorial(13)
    grid=1<<46
    Ll=Q((Ll*grid).__floor__(),grid)
    Lu=Q((Lu*grid).__ceil__(),grid)
    return [(Ll**j*prod(1-i*b for i in range(j))/factorial(j),
             Lu**j*prod(1-i*a for i in range(j))/factorial(j)) for j in range(K+1)]
codes,C=load('uniform')
assert max(sum(c) for c in codes)<=N0
stack=[(Q(0),Q(1,N0),0)]
count=0; global_min=Q(1); max_depth=0
while stack:
    a,b,d=stack.pop()
    lo=min(witness(C,intervals(a,b)))
    if lo<=0:
        assert d<14,(float(a),float(b),float(lo))
        m=(a+b)/2
        stack.extend([(a,m,d+1),(m,b,d+1)])
    else:
        count+=1;global_min=min(global_min,lo);max_depth=max(max_depth,d)
assert count==32 and max_depth==5 and global_min>0
print("Rank 16: 31 exact finite cases and 32 uniform rational intervals")
