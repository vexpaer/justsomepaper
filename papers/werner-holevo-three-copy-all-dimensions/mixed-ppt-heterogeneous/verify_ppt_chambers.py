"""Independent exact witness checks for finite unequal Werner PPT chambers.

All computations in this script use integer/Fraction arithmetic.
No optimizer is required. This is a regression of the algebraic
certificate; the uniform proof is in the companion manuscript.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

def entries(ds):
    signs = list(product((1, -1), repeat=len(ds)))
    masks = list(product((False, True), repeat=len(ds)))
    x = tuple(F(1,d) for d in ds)
    ratio = {s:prod(1+v*t for v,t in zip(s,x)) for s in signs}
    return signs,masks,x,ratio

def raw_moment(s,T,x):
    return prod(v+t for v,t,k in zip(s,x,T) if k)

def replay(ds,expect_exact=False):
    signs,masks,inv,norm=entries(ds); z,*x=inv
    k=len(x); S=set(range(k))
    if k%2: S.remove(max(S,key=lambda j:x[j]))
    p=prod(x); beta=prod(1+2*t for t in x)
    eta=2**k*prod(t if j in S else 1-t for j,t in enumerate(x))
    ecc=prod(1-2*t for t in x)+1-2*z>=eta
    sec=(bool(S) and p<z<=p/max(x[j] for j in S) and ecc)
    first=z<=p
    if expect_exact: assert first or sec, ds
    # First chamber upper bound follows from choosing a nonnegative
    # multiplier for exactly one of each pair of PPT rows.
    c={T:prod(xi if f else 1-xi*xi for xi,f in zip(x,T))
       for T in product((0,1),repeat=k)}
    N=tuple(-1 for _ in ds); raw_target=norm[N]
    special=tuple(j in S for j in range(k))
    rhs=norm[N]*(beta+1-2*z)/(1-z)
    if sec:
        rhs+=eta*(z-p)
    multip={}
    for T,w in c.items():
        J=sum(T)
        I0=(False,*T) if J%2 else (True,*T)
        factor=(1+z) if J%2 else 1
        multip[I0]=factor*w
        if sec:
            a=F((-1)**J,2**k)*prod(1+t for t,f in zip(x,T) if not f)
            multip[I0]-=F(eta)*a*factor
    assert all(y>=0 for y in multip.values()), ds
    # Normalization equals a nonnegative combination of PPT rows,
    # an extra nonnegative p_0(all false) if in phase II, and a
    # nonnegative residual vector. In particular the target term
    # has mass rhs at the all-minus point.
    for s in signs:
        actual=norm[s]-sum(y*raw_moment(s,T,inv) for T,y in multip.items())
        if sec and s==(1,*N[1:]):
            actual-=(1+z)*eta
        assert actual>=0, (ds,s,actual)
        if s==N: assert actual==rhs,(ds,s,actual,rhs)
    if first or sec:
        q={s:F(int(s==N)) if s[0]==-1 else
           (prod(t if u==-1 else 1-t for u,t in zip(s[1:],x))
            -z*int(s[1:]==N[1:]))/(1+z) for s in signs}
        if sec:
            for s in signs:
                if s[0]==1:
                    q[s]+= (z-p)/(1+z)*prod(s[j+1] if j in S
                             else (1-x[j]*s[j+1])/(1+x[j]) for j in range(k))
        assert all(v>=0 for v in q.values()), ds
        assert all(sum(v*raw_moment(s,T,inv) for s,v in q.items())>=0
                   for T in masks), ds
        assert sum(qs*norm[s] for s,qs in q.items()) == rhs, ds
    # A separate nonnegative q for the universal parity lower bound.
    q={s:prod(t if u==-1 else 1-t for u,t in zip(s,inv))+int(s==N)
       for s in signs}
    assert all(sum(v*raw_moment(s,T,inv) for s,v in q.items())>=0
               for T in masks), ds
    Q=prod(1+2*t for t in inv)
    assert q[N]*norm[N]/sum(v*norm[s] for s,v in q.items())==(1+prod(inv))/(1+Q)
    h_bound=norm[N]/rhs
    assert h_bound <= (1+2*z)/(1+Q)
    return first,sec,h_bound

def replay_third(ds):
    signs,masks,inv,norm=entries(ds); z,*x=inv
    k=len(x); a,b,c=sorted(range(k),key=lambda j:-x[j])[:3]
    assert k>=4 and k%2==0 and max(inv)<=F(1,3)
    P=prod(x)
    assert P/x[a]<=z<=P/x[c]
    g=lambda j:(1-x[j])/(1+x[j])
    R=lambda j:(1-x[j])/x[j]
    K0=2**k*P; K1=K0*R(a)*R(b)
    w1=(z-P/x[a])/(1+g(a)); w0=z-P-w1
    assert w0>=0 and w1>=0
    ka=(K1-K0)/(1+g(a)); k0=K0+ka
    N=tuple(-1 for _ in ds); A=list(N); A[a+1]=1; A=tuple(A)
    q={}
    for s in signs:
        if s[0]<0:
            q[s]=F(int(s==N))
        else:
            v=s[1:]
            h=prod(t if w<0 else 1-t for t,w in zip(x,v))-z*int(v==N[1:])
            h+=w0*prod(v)+w1*prod(v[j] for j in range(k) if j not in (a,b))*prod((1-x[j]*v[j])/(1+x[j]) for j in (a,b))
            q[s]=h/(1+z)
    rhs=norm[N]*(prod(1+2*t for t in x)+1-2*z)/(1-z)+K0*w0+K1*w1
    assert sum(v*norm[s] for s,v in q.items())==rhs,ds
    assert all(v>=0 for v in q.values()),ds
    assert all(sum(v*raw_moment(s,T,inv) for s,v in q.items())>=0 for T in masks),ds
    multip={}
    for T in product((0,1),repeat=k):
        parity=sum(T)%2
        base=prod(t if h else 1-t*t for t,h in zip(x,T))
        a0=F((-1)**parity,2**k)*prod(1+t for t,h in zip(x,T) if not h)
        aa=a0*(-1 if T[a] else g(a))
        mult=(base-k0*a0-ka*aa)*((1+z) if parity else 1)
        assert mult>=0,(ds,T,mult)
        multip[(not parity,*T)]=mult
    for s in signs:
        err=norm[s]-sum(v*raw_moment(s,T,inv) for T,v in multip.items())
        if s==(1,*N[1:]):err-=(1+z)*k0
        if s==(1,*A[1:]):err-=(1+z)*ka
        assert err>=0,(ds,s,err)
        if s==N: assert err==rhs
    return norm[N]/rhs

def replay_negative_strip(ds):
    signs,masks,inv,norm=entries(ds); z,*x=inv
    P=prod(x); Q=prod(1+2*t for t in x)
    assert 0<z<=P
    Den=Q+1-2*z
    N=tuple(-1 for _ in ds)
    maxe=2**len(x)*(P-z)
    a0=F(1,2**len(x))*prod(1+t for t in x)
    emax=(P-z)/((1+z)*a0)
    for eps in (F(0),emax/2,emax):
        q={}
        for s in signs:
            if s[0]<0:q[s]=F(int(s==N))
            else:
                r=prod(t if v==-1 else 1-t for v,t in zip(s[1:],x))
                a=F(1,2**len(x))*prod(1-v*t for v,t in zip(s[1:],x))
                q[s]=(r-z*int(s[1:]==N[1:]))/(1+z)-eps*a
        assert min(q.values())>=0
        weight=sum(v*norm[s] for s,v in q.items())
        signed_mass={}
        for T in masks:
            c=prod(t if h else 1-t*t for t,h in zip(inv,T))
            signed_mass[T]=c*sum(v*raw_moment(s,T,inv) for s,v in q.items())
        assert sum(signed_mass.values())==weight
        assert all((T[0] and not any(T[1:])) or m>=0 for T,m in signed_mass.items())
        nu=-sum(min(v,0) for v in signed_mass.values())/weight
        if eps==emax: assert nu==z*maxe/(Den-maxe)
        assert q[N]*norm[N]/weight==(1-z)*(1+nu/z)/Den

def main():
    case1=case2=0
    for n in range(2,7):
        from itertools import combinations_with_replacement
        for core in combinations_with_replacement((2,3,4,7),n-1):
            if n>5 and len(set(core))>2: continue
            c=prod(core)
            d1=max(core)
            test={d1,c,max(c-1,d1),c+1}
            for b in test:
                a,h,_=replay((b,*core))
                case1+=a;case2+=h
    for ds,v in [((4,3,3),F(9,41)),((81,3,3,3,3),F(81-1,81*(1+F(5,3)**4)-2)),
                 ((6,2,3,3),F(0)),((100,3,3,5,5,5),F(0))]:
        _,_,h=replay(ds,expect_exact=bool(v))
        if v: assert h==v
    from itertools import combinations_with_replacement
    case3=0
    for size in (4,6):
        for core in combinations_with_replacement((3,4,5,7),size):
            if size==6 and len(set(core))>2: continue
            p=prod(core)
            lo,hi=p//core[2],p//core[0]
            for a in {lo,hi,(lo+hi)//2}:
                replay_third((a,*core));case3+=1
    assert replay_third((36,4,4,3,3))>F(13,100)
    for ds in ((2,), (7,3,2), (50,7,3), (109,3,3,3,3), (10000,5,3,7,6,4)):
        replay_negative_strip(ds)
    print(f'all exact witness checks passed ({case1} exact phase-I, {case2} exact phase-II, {case3} exact phase-III boxes)')
if __name__=='__main__': main()
