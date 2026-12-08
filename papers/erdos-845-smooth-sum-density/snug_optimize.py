"""Exact bounded spread and optimal ratio, using sparse mixed-radix carries."""
from snug_general import data,minimum,up
from fractions import Fraction as F
from bisect import bisect_left,bisect_right
from random import Random

def smooth(p,q,n):
    a=1;out=[]
    while a<=n:
        b=a
        while b<=n:
            out.append(b);b*=q
        a*=p
    return sorted(out)

def interval_solve(p,q,n,a,b,core=None):
    if core is None: core=minimum(p,q,a,n)
    m,S,L,C,R=core; S,L,C,R=map(list,(S,L,C,R))
    a0=p**(len(S)-1)
    while a0*p<=b:
        a0*=p;S.append(1);L.append(a0);C.append(0);R.append(1)
    if m>n:return None
    z=(n-m)//S[0]
    B=[up(q,b//w+1)-1 for w in L]
    # n itself and the total possible sum yield two separate safe pruning bounds.
    if sum(d*w for d,w in zip(B,L))<n:return None
    E=[None]*(len(L)+1);E[-1]=[0]
    for j in range(len(L)-1,0,-1):
        cap=n//(p*L[j-1])
        marks=[];off=0
        for e in E[j+1]:
            lo=(p*e-C[j]+R[j]-1)//R[j]
            hi=min(cap,(p*e+B[j]-C[j])//R[j])
            if lo<=hi:
                if marks and lo<=marks[-1][1]+1:
                    marks[-1]=(marks[-1][0],max(marks[-1][1],hi))
                else:marks.append((lo,hi))
        if not marks:return None
        E[j]=[v for lo,hi in marks for v in range(lo,hi+1)]
    lo=max(0,(z-B[0]+p-1)//p);hi=z//p
    vv=bisect_left(E[1],lo)
    if vv==len(E[1]) or E[1][vv]>hi:return None
    e=E[1][vv];d=[z-p*e]
    for j in range(1,len(S)):
        x=C[j]+R[j]*e
        lo=max(0,(x-B[j]+p-1)//p);hi=x//p
        k=bisect_left(E[j+1],lo)
        assert k<len(E[j+1]) and E[j+1][k]<=hi
        e=E[j+1][k];d.append(x-p*e)
    out=[]
    for w,x in zip(L,d):
        while x:
            out.extend([w]*(x%q));x//=q;w*=q
    assert sum(out)==n and min(out)>=a and max(out)<=b
    return sorted(out)

def bounded(p,q,n,C,A=None):
    if A is None:A=smooth(p,q,n)
    for a in reversed(A[:bisect_right(A,n)]):
        b=min(n,(C.numerator*a)//C.denominator)
        ans=interval_solve(p,q,n,a,b)
        if ans:return ans
    return None

def solve(p,q,n,A=None):
    if A is None:A=smooth(p,q,n)
    C=F(up(q,p));best=None
    for i in range(bisect_right(A,n)-1,-1,-1):
        a=A[i]; b=min(n,(C.numerator*a)//C.denominator)
        core=minimum(p,q,a,n)
        ans=interval_solve(p,q,n,a,b,core)
        if not ans:continue
        hi=bisect_left(A,ans[-1]);lo=i-1
        while hi-lo>1:
            j=(hi+lo)//2
            v=interval_solve(p,q,n,a,A[j],core)
            if v:
                ans=v;hi=min(j,bisect_left(A,v[-1]))
            else:lo=j
        v=F(ans[-1],ans[0])
        if v<C:C,best=v,ans
    assert best
    return C,best

def exact_test():
    for p,q in [(3,2),(5,2),(3,4),(4,3),(7,3)]:
        for n in range(1,120):
            C,x=solve(p,q,n)
            A=smooth(p,q,n); opt=None
            for j,a in enumerate(A):
                u=1
                for b in A[j:]:
                    for _ in range(q-1):u|=u<<b
                    if (u>>n)&1:
                        v=F(b,a);opt=v if opt is None else min(opt,v)
                        break
            assert C==opt,(p,q,n,C,opt)
    n=353515
    print('EXACT documented witness',n,solve(3,2,n),flush=True)
    R=Random(845)
    for B in [28,36,44,64,100,160,256,512]:
        nset=[(1<<B)+R.getrandbits(B) for _ in range(10)]
        for v in nset:
            s=bounded(3,2,v,F(59049,16384))
            if s is None:
                print('COUNTEREXAMPLE',v,solve(3,2,v),flush=True);return
        print('PASS unrestricted candidate, 10 random targets of',B+1,'bits',flush=True)
if __name__=='__main__':exact_test()
