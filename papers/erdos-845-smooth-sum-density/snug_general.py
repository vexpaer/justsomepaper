"""Independent integer replay of the general q-radix, multiplicity <= q-1 theorem."""
from random import Random
from math import gcd

def up(q,v):
    s=1
    while s<v:s*=q
    return s
def data(p,q,x):
    a,L,S=1,[],[]
    while True:
        s=up(q,(x+a-1)//a); S.append(s); L.append(a*s)
        if s==1:return S,L
        a*=p
def minimum(p,q,x,n):
    S,L=data(p,q,x); m=0
    C=[0]*len(L); R=[1]*len(L)
    for j in range(len(L)-1,0,-1):
        r=R[j]=S[j-1]//S[j]
        C[j]=((n-m)//S[j]*pow(p,-j,r))%r
        m+=C[j]*L[j]
    return m,S,L,C,R
def pay(p,q,x,n):
    P=up(q,p)
    m,S,L,C,R=minimum(p,q,x,n)
    if m>n:return None
    if len(data(p,q,x+1)[0])>len(S):
        S.append(1);L.append(p*L[-1]);C.append(0);R.append(1)
    u=(n-m)//S[0]
    D=[up(q,(P*x-1)//w+1)-1 for w in L]
    M=[0]*(len(L)+1)
    for j in range(len(L)-1,0,-1):
        M[j]=(p*M[j+1]+D[j]-C[j])//R[j]
    if u>p*M[1]+D[0]:return None
    e=0;ans=[]
    for j,w in enumerate(L):
        v=u if j==0 else C[j]+R[j]*e
        e=max(0,(v-D[j]+p-1)//p)
        v-=p*e
        assert 0<=v<=D[j] and e<=M[j+1]
        while v:
            ans += [w]*(v%q)
            v//=q;w*=q
    return sorted(ans)
def best(p,q,n):
    low,hi=1,n+1
    while low+1<hi:
        mid=(low+hi)//2
        if minimum(p,q,mid,n)[0]<=n:low=mid
        else:hi=mid
    v=pay(p,q,low,n)
    assert v and v[0]==low and sum(v)==n and v[-1]<up(q,p)*low
    return v
def tests():
    count=0;r=Random(1308)
    for q in range(2,10):
        for p in range(2,18):
            if gcd(p,q)>1:continue
            for n in range(1,301):
                best(p,q,n);count+=1
            for _ in range(70):
                best(p,q,r.getrandbits(100)+1);count+=1
            for k in range(1,41):
                a=p**k;s=up(q,a)
                n=a+up(q,p)//q*s
                assert minimum(p,q,a,n)[0]==a
                assert minimum(p,q,a+1,n)[0]>n
                assert best(p,q,n)[-1]>=up(q,p)//q*s
    print('constructive',count,'sharp sequence certificate checks:',40*count//370)
if __name__=='__main__':tests()
