from itertools import product

def coeff(f,n):
    a=list(f)
    for i in range(n):
        for S in range(1<<n):
            if S>>i&1: a[S]-=a[S^(1<<i)]
    return a

# F indexed by zero sets, convert back to x support first.
def admissible(F,n,s):
    if F[0]:return False
    a=coeff(F[::-1],n)
    return a[-1]>0 and all(v>=0 for S,v in enumerate(a) if S.bit_count()>s)

def enumerate4(s):
    return [f for vals in product((0,1),repeat=15)
        if admissible(f:=(0,)+vals,4,s)]

def grow(fs,n,s):
    # Every n-face is represented by its zero-set nodes.
    faces=[[S for S in range(1<<n) if not(S>>i&1)] for i in range(n)]
    partial=[(-1,)*(1<<n)]
    counts=[]
    for face in faces:
        new=[]
        # Every F on upper faces is fixed pointwise, so no duplication on union.
        for p in partial:
            for f in fs:
                if any(p[S]!=-1 and p[S]!=v for S,v in zip(face,f)):continue
                t=list(p)
                for S,v in zip(face,f):t[S]=v
                new.append(tuple(t))
        partial=new
        counts.append(len(partial))
        if not partial: break
    valid=[]
    for p in partial:
        assert all(v>=0 for v in p[:-1]) and p[-1]==-1
        for v in (0,1):
            F=p[:-1]+(v,)
            if admissible(F,n,s):valid.append(F)
    print("n",n,"face prefixes",counts,"admissible",len(valid),flush=True)
    assert len(set(valid))==len(valid)
    if n==5 and s==2:
        assert counts==[62,424,636,455,298] and not valid
    return valid
f4=enumerate4(2)
print("q4",len(f4))
assert len(f4)==62
fs=f4
for n in range(5,8):
    fs=grow(fs,n,2)
    if not fs:break
print("done")
from itertools import permutations
from collections import Counter
perms=list(permutations(range(4)))
def permute(f,p):
    return tuple(f[sum((S>>i&1)<<p[i] for i in range(4))] for S in range(16))
orbits={}
for f in f4:
    k=min(permute(f,p) for p in perms)
    orbits[k]=orbits.get(k,0)+1
print("orbits",len(orbits))
for f,m in sorted(orbits.items()):
    a=coeff(f[::-1],4)
    print(hex(sum(v<<i for i,v in enumerate(f))),m,sum(f),a[-1],tuple(sum(a[i]<0 for i in range(16) if i.bit_count()==j) for j in range(3)),tuple(a))
from math import comb
def parity_deficit(f,S):
    return int(f[S] != int(S.bit_count()>0 and S.bit_count()%2==0))
def check_deficit(f,n,s):
    a=coeff(f[::-1],n)
    c=a[-1]
    t=s+2
    assert t<=n
    M=2**s-1
    total=0
    for T in range(1<<n):
        if T.bit_count()!=t:continue
        subtotal=0
        U=T
        while U:
            j=U.bit_count()
            if j<=s:subtotal+=(s+1-j)*parity_deficit(f,U)
            U=(U-1)&T
        assert (s+1)*c+subtotal<=s*M
        total+=subtotal
    assert (s+1)*c*comb(n,t)+total<=s*M*comb(n,t)
    weighted=sum((s+1-j)*comb(n-j,t-j)*sum(parity_deficit(f,U) for U in range(1<<n) if U.bit_count()==j) for j in range(1,s+1))
    assert weighted==total

for f in f4:check_deficit(f,4,2)
# independently enumerate q=3,s=1 and q=4,s=2; q=5,s=3 via exhaustive low-dimensional facet glue would be huge.
# EKPS P7 and symmetric complements of parity (at all s), use exact truth values.
def p7(S):
    x=[int(S>>i&1) for i in range(7)]
    a=x[0]+x[1]-x[0]*x[1]; b=x[2]+x[3]-x[2]*x[3]; c=x[0]*x[1]*x[2]*x[3]
    return a*b-c+x[4]*x[5]*(1-a)+x[4]*x[6]*(1-b)-x[4]*x[5]*x[6]*(1-c)
p=tuple(p7(127-S) for S in range(128))
assert admissible(p,7,3)
check_deficit(p,7,3)
for n in range(2,5):
    for vals in product((0,1),repeat=(1<<n)-1):
        f=(0,)+vals
        a=coeff(f[::-1],n)
        if a[-1]<=0:continue
        s=max((x.bit_count() for x,v in enumerate(a) if v<0),default=0)
        if 0<s<=n-2: check_deficit(f,n,s)
# complete orbit classification with explicit expected representatives and sizes
expected={0x7240:12,0x7e40:12,0x6e60:12,0xeee0:3,0x7ee0:6,0x77e0:12,0x7ee8:1,0x7fe8:4}
assert {sum(v<<i for i,v in enumerate(f)):m for f,m in orbits.items()}==expected
assert sum(coeff(f[::-1],4)[-1]==2 for f in f4)==1
print("all local and global deficit inequalities PASS; 8 orbit classification PASS")
