"""Exact Gaussian-integer replay of the Hamming-one coherence inequality."""
from itertools import combinations
from fractions import Fraction as F
from random import Random

N=16
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def sub(a,b):return add(a,neg(b))
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return(a[0],-a[1])
def scale(a,k):return(a[0]*k,a[1]*k)
def norm(a):return a[0]**2+a[1]**2
def summ(it):
    s=(0,0)
    for a in it:s=add(s,a)
    return s
phase=((1,0),(0,1),(-1,0),(0,-1))
def weight(x,z):return (x|z).bit_count()
def pauli_trace(P,x,z):
    a=summ(scale(P[y][y^x],(-1)**((z&y).bit_count()&1)) for y in range(N))
    return mul(phase[(x&z).bit_count()%4],a)
def diagonal_profile(I):
    A=[0]*5
    for z in range(N):
        A[z.bit_count()]+=sum((-1)**((z&y).bit_count()&1) for y in I)**2
    return A
n=0
for I in combinations(range(N),5):
    A=diagonal_profile(I)
    assert A[0]==25 and sum(A)==80 and A[1]<=36 and A[3]>=4 and A[4]>=1
    assert A[1]-A[3]-10*A[4]<=22
    n+=1
print('All rank-five diagonal subsets:',n)

# Pauli parity sign changes, one count for each unordered pair at Hamming distance j.
cnt=0
for x,y in combinations(range(N),2):
    j=(x^y).bit_count()
    counts=[sum(((z&(x^y)).bit_count()&1) for z in range(N) if z.bit_count()==k) for k in range(5)]
    assert counts[1]==j and counts[3]==(j if j%2==0 else 4-j) and counts[4]==j%2
    assert 4*(-counts[1]+counts[3]+10*counts[4])==[0,48,0,32,0][j]
    cnt+=1
print('Exact diagonal variance sign-change checks:',cnt)

# Generate exact complex projectors by rational Givens rotations in C^16.
# P matrix numerator / d, where d=25^rotations; no floating-point arithmetic.
rng=Random(91399)
def projector(I,rotations):
    P=[[(int(x==y and x in I),0) for y in range(N)] for x in range(N)]
    d=1
    for a,b,c,s,p in rotations:
        v=scale(phase[p],s)
        T=[[scale(P[x][y],5) for y in range(N)] for x in range(N)]
        for y in range(N):
            T[a][y]=add(scale(P[a][y],c),mul(v,P[b][y]))
            T[b][y]=sub(scale(P[b][y],c),mul(conj(v),P[a][y]))
        Q=[[scale(T[x][y],5) for y in range(N)] for x in range(N)]
        for x in range(N):
            Q[x][a]=add(scale(T[x][a],c),mul(conj(v),T[x][b]))
            Q[x][b]=sub(scale(T[x][b],c),mul(v,T[x][a]))
        assert c*c+s*s==25
        P=Q;d*=25
    return P,d
checks=0
for k in range(192):
    I=set(rng.sample(range(N),5))
    rot=[]
    for i in range(1+k%11):
        a,b=rng.sample(range(N),2)
        c,s=rng.choice([(3,4),(4,3),(-3,4),(3,-4)])
        rot.append((a,b,c,s,rng.randrange(4)))
    P,d=projector(I,rot); ds=d*d
    for i in range(N):
        for j in range(N):
            assert summ(mul(P[i][k],P[k][j]) for k in range(N))==scale(P[i][j],d)
            checks+=1
    A=[0]*5; diag=[0]*5; S=[0]*N; sector=[[0]*5 for _ in range(5)]
    for x,z in ((x,z) for x in range(N) for z in range(N)):
        t=pauli_trace(P,x,z)
        assert t[1]==0
        A[weight(x,z)]+=norm(t)
        S[x]+=norm(t)
        sector[weight(x,z)][x.bit_count()]+=norm(t)
        if x==0:diag[weight(x,z)]+=norm(t)
        checks+=1
    assert A[0]==25*ds and sum(A)==80*ds
    E=[0]*5
    for x,y in combinations(range(N),2):
        assert P[x][y]==conj(P[y][x])
        E[(x^y).bit_count()]+=norm(P[x][y])
        checks+=1
    for x in range(1,N):
        assert S[x]==16*sum(norm(P[y][y^x]) for y in range(N))
        checks+=1
    assert sum(S[1:])==32*sum(E)
    B=A[1]-diag[1]
    assert 0<=B<=32*E[1]
    # DPP first and second moments expressed as exact variance sums.
    var=[0]*5
    for x,y in combinations(range(N),2):
        j=(x^y).bit_count(); e=norm(P[x][y])
        var[1]+=4*j*e
        var[3]+=4*(j if j%2==0 else 4-j)*e
        var[4]+=4*(j%2)*e
    q=A[1]-A[3]-10*A[4]
    assert diag[1]+var[1]<=36*ds
    assert diag[3]+var[3]>=4*ds
    assert diag[4]+var[4]>=ds
    assert diag[1]-diag[3]-10*diag[4]+var[1]-var[3]-10*var[4]<=22*ds
    extra=sector[3][1]+sector[3][2]+10*(sector[4][1]+sector[4][2])+9*sector[4][3]+320*E[4]
    assert q<=22*ds+B+48*E[1]-extra
    assert q<=22*ds+80*E[1]-extra
    checks+=7
print('192 exact complex rank-five projectors:',checks,'checks')

# Algebraic endpoint and finite-gap rational certificates.
xl,xh=F(337480,10**6),F(337481,10**6)
assert (1+xl)**4 < F(16,5) < (1+xh)**4
assert F(74,100)**4<F(5,16)
L=100*xl-100*xh**3-250*xh**4
assert L>F('26.66138')
assert (L-22)/80>F('.05826')
assert (L-22)/48>F('.09711')
assert (L-22)/40>F('.11653')
for t,s,eta,aligned in [('0.000001','0.002326','.03263','.05439'),('0.000005','0.0052','.00084','.0014')]:
    delta,u=F(t),F(s)
    assert 4*delta/F('.74')<u*u
    margin=L-3520*delta-22-880*u
    assert margin>0 and margin/80>F(eta) and margin/48>F(aligned)
    if delta==F('.000001'):assert margin/40>F('.06527')
    print('delta',t,'margin >',float(margin),'general E1 >',eta,'aligned E1 >',aligned)
print('ALL EXACT CHECKS PASSED')
