"""Independent exact checks for the residue, local coupling, and supercritical gap identities."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from random import Random
from snug_general import data, minimum, up

def powers(p,q,upper):
    a=1;W=[]
    while a<=upper:
        b=a
        while b<=upper:
            W.append(b);b*=q
        a*=p
    return sorted(W)

def catalogued(p,q,x,top,strict=True):
    return [w for w in powers(p,q,top) if w>=x and (w<top or not strict)]

def subset_bits(W,q):
    b=1
    for w in W:
        for _ in range(q-1): b|=b<<w
    return b

def qval(w,q):
    i=0
    while w%q==0:i+=1;w//=q
    return i

def low_weights(p,q,x,k):
    L=[]
    for i in range(k):
        d=q**i
        while d<x:d*=p
        assert x<=d<p*x;L.append(d)
    return L

def decode(L,q,n):
    out=[]
    for i,w in enumerate(L):
        d=(n//q**i*pow(w//q**i,-1,q))%q
        out.append(d);n-=d*w
    return out

def check_critical(p,q,N):
    K=qval(up(q,N),q);W=low_weights(p,q,N,K)
    m=[0]*(q**K)
    all_sums=[]
    for ds in product(range(q), repeat=K):
        s=sum(d*w for d,w in zip(ds,W))
        m[s%q**K]=s;all_sums.append(s)
    assert len(set(all_sums))==q**K
    base=subset_bits(powers(p,q,max(all_sums)+N),q) if N==1 else None
    # Independent truncated minima from subset enumeration with all terms up
    # to max(old canonical); bigger terms cannot improve a tested minimum.
    if base is None: base=subset_bits([w for w in powers(p,q,max(all_sums)) if w>=N],q)
    found=[None]*len(m);c=0
    for s in range(max(all_sums)+1):
        if base>>s&1 and found[s%q**K] is None:
            found[s%q**K]=s;c+=1
            if c==len(m):break
    assert m==found
    for r in range(len(m)):
        rr=decode(W,q,r)
        assert sum(d*w for d,w in zip(rr,W))==m[r]
        for ell in range(K):
            assert sum(d*w for d,w in zip(rr[:ell],W[:ell]))==min(m[t] for t in range(r%q**ell,len(m),q**ell)) if len(m)<400 else True
    return len(m)

def check_coupling(p,q,k,j,cap=25000):
    # Unique a in the open q-adic shell at the chosen p-exponent.
    lo,hi=q**(k-1),q**k;a=p**j
    while a<=lo:a*=q
    if a>=hi:return 0
    i=qval(a,q)
    W=low_weights(p,q,a,k)
    assert W[i]==a
    V=low_weights(p,q,a+1,k)
    assert all(w==v if t!=i else v==p*w for t,(w,v) in enumerate(zip(W,V)))
    count=0
    for alpha in range(q):
        scenarios=[(alpha,(p*alpha-(p*alpha%q))*a)]
        scenarios += [(None,(d+p*e-(d+p*e)%q)*a) for d,e in product(range(1,q),repeat=2) if (d+p*e)%q==alpha]
        for _,D0 in scenarios:
            D={D0:1}
            for t in range(i+1,k):
                nxt={}
                for d,m in D.items():
                    assert d>=0 and d%q**t==0 and d%W[t]==0
                    s=(-d//q**t*pow(W[t]//q**t,-1,q))%q
                    opts=[(d, q)] if s==0 else [(d+s*W[t],q-s),(d+(s-q)*W[t],s)]
                    assert sum(n for _,n in opts)==q
                    assert sum(dd*n for dd,n in opts)==q*d
                    assert all(dd>=0 and dd%q**(t+1)==0 for dd,_ in opts)
                    assert sum((dd-d)**2*n for dd,n in opts)==q*s*(q-s)*W[t]**2
                    for dd,n in opts:nxt[dd]=nxt.get(dd,0)+n*m
                    count+=1
                D=nxt
                if count>cap:return count
    return count

def gapstep(p,r,c,b,E):
    F=lambda u:(p*u-c+r-1)//r
    d=[F(u) for u in E]
    nxt=sorted({t for z in d for t in range(z,z+b)})
    actual=[(x,y) for x,y in zip(nxt,nxt[1:]) if y-x>=2]
    parents=[(x+b-1,y) for x,y in zip(d,d[1:]) if y-x-b+1>=2]
    assert actual==parents
    for u,v in zip(E,E[1:]):
        delta=F(v)-F(u)
        assert abs(delta*r-p*(v-u))<r
        if r<80: assert sum((p*v-h+r-1)//r-(p*u-h+r-1)//r for h in range(r))==p*(v-u)
    return nxt

def check_super(p,q,x,C,rlist,brute=True):
    S,L=data(p,q,x);Q0=S[0]
    rr=[1]+[S[j-1]//S[j] for j in range(1,len(L))]
    W=catalogued(p,q,x,C*x)
    caps=[q**sum((w//q**qval(w,q))==p**j for w in W)-1 for j in range(len(L))]
    # Independent coefficient construction by interval boundaries.
    expect=[]
    for w in L:
        d=0;v=w
        while v*C.denominator<C.numerator*x:d+=1;v*=q
        expect.append(q**d-1)
    assert expect==caps
    check=0;span=0
    brute_1=[w for w in W if w%p==0 and w//q**qval(w,q)<=p**(len(L)-1)]
    bmask=subset_bits(brute_1,q) if brute else 0
    totals=sum(caps[j]*L[j] for j in range(1,len(L)))
    if brute: assert totals==(q-1)*sum(brute_1)
    for r in rlist:
        m,ss,ll,c,rs=minimum(p,q,x,r); assert ll==L and ss==S
        E=[0]
        for j in range(len(L)-1,0,-1):
            assert caps[j]>=rr[j]-1
            bj=(caps[j]+1)//rr[j]
            assert (bj>1)==(p*L[j-1]<C*x)
            E=gapstep(p,rr[j],c[j],bj,E)
        values=[m+p*L[0]*e for e in E]
        if brute:assert values==[n for n in range(r,totals+1,Q0) if bmask>>n&1]
        dual=minimum(p,q,x,(totals-r)%Q0)[0]
        assert values[-1]==totals-dual
        span+=values[-1]-values[0];check+=1
    if check==Q0:assert span==Q0*sum((caps[j]-rr[j]+1)*L[j] for j in range(1,len(L)))
    return check

if __name__=='__main__':
    rng=Random(845);c=d=e=0
    for p,q in [(3,2),(5,2),(9,2),(2,3),(4,3),(5,3),(3,4),(5,4),(7,6),(2,5)]:
        for x in list(range(2,17))+[19,24,31,37]:
            c+=check_critical(p,q,x)
            for C in [Q(100*p+1,100),Q(4*p+1,4),Q(p+1),Q(p*q+1)]:
                s=up(q,x)
                e+=check_super(p,q,x,C,range(s))
        for k in range(7,50,3):
            for j in range(1,1+(k*2)//3):d+=check_coupling(p,q,k,j)
        for _ in range(15):
            x=rng.getrandbits(65)+3;s=up(q,x)
            e+=check_super(p,q,x,Q(100*p+1,100),[rng.randrange(s) for _ in range(20)],False)
    print(f'Exact truncated/full prefixes checked: {c}')
    print(f'Exact martingale transition states checked: {d}')
    print(f'Exact residue-fiber, gap and complement replays: {e}')
