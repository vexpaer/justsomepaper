"""Replay sign fibers, cotangent L values, and Gauss corrections at finite examples."""
from collections import Counter
from math import gcd
import mpmath as mp


def signed(x, q):
    x %= q
    return min(x, q-x)


def phi(p, a):
    return (p-1)*p**(a-1)


def reps(p, a):
    q=p**a
    return [x for x in range(1,(q+1)//2) if x%p]


def group_checks():
    total=0
    for p in (3,5,7,11,13,17,19):
        n=sum(1 for _ in reps(p,1))
        for a in range(2,5):
            q=p**a
            m=q//p
            fibers=Counter(signed(x,m) for x in reps(p,a))
            assert fibers=={x:p for x in reps(p,a-1)}
            n+=sum(v-1 for v in fibers.values())
            assert n==phi(p,a)//2
            for r in fibers:
                orbit={signed(r*(1+k*m),q) for k in range(p)}
                assert len(orbit)==p and all(signed(x,m)==r for x in orbit)
                assert (r,q-r)==(signed(r,q),q-signed(r,q))
                total += len(orbit)
    return total


def primitive_root(q, order):
    for g in range(2,q):
        if gcd(g,q)==1 and len({pow(g,k,q) for k in range(order)})==order:
            return g
    raise AssertionError(q)


def mapping(g, q, size):
    return {pow(g,k,q):k for k in range(size)}


def numeric_checks():
    mp.mp.dps=55
    max_cot=max_gauss=max_h=mp.mpf(0)
    nc=ng=nh=0
    for p,a in ((3,1),(3,2),(3,3),(3,4),(5,1),(5,2),(7,1),(7,2),(11,2)):
        q=p**a
        n=phi(p,a)
        g=primitive_root(q,n)
        logs=mapping(g,q,n)
        R=sorted(logs.keys())
        X={r:mp.mpf(r)/q for r in R}
        cot={r:mp.pi*mp.cot(mp.pi*X[r]) for r in R}
        psi={r:mp.digamma(X[r]) for r in R}
        tau=mp.mpc('0.31','0.73')
        z=mp.exp(mp.pi*1j*tau)
        T=z*z
        h={r:mp.pi*mp.jtheta(1,mp.pi*X[r],z,1)/mp.jtheta(1,mp.pi*X[r],z)-cot[r] for r in R}
        unit={r:mp.exp(2j*mp.pi*r/q) for r in range(q)}
        for j in range(1,n,2):
            f=q
            scale=1
            b=a
            while b>1 and j%(scale*p)==0:
                f//=p
                scale*=p
                b-=1
            nf=phi(p,b)
            f_logs=mapping(g%f,f,nf)
            eps=mp.exp(2j*mp.pi*j/n)
            chi={r:eps**logs[r] for r in R}
            chi0={r:eps**f_logs[r] for r in f_logs}
            L=-mp.fsum(chi[r]*psi[r] for r in R)/q
            y=mp.fsum(chi[r]*cot[r] for r in R)
            max_cot=max(max_cot,abs(y-2*q*L))
            nc+=1
            G=mp.fsum(chi0[r]*unit[r*scale % q] for r in chi0)
            assert abs(abs(G)-mp.sqrt(f))<mp.mpf('1e-47')
            def lifting(k):
                if k%scale or k//scale%p==0:
                    return 0
                return scale*mp.conj(chi0[(k//scale)%f])*G
            for k in (1,2,3,5,scale,2*scale,3*scale,5*scale):
                direct=mp.fsum(chi[r]*unit[(k*r)%q] for r in R)
                max_gauss=max(max_gauss,abs(direct-lifting(k)))
                ng+=1
            rhs=-4j*mp.pi*mp.fsum(T**k/(1-T**k)*lifting(k) for k in range(1,44))
            lhs=mp.fsum(chi[r]*h[r] for r in R)
            max_h=max(max_h,abs(lhs-rhs))
            nh+=1
    assert max(max_cot,max_gauss,max_h)<mp.mpf('1e-47')
    print(f"{nc} cotangent/digamma, {ng} additive Gauss lifting, {nh} theta/Fourier corrections")
    print("Largest discrepancies:",*[mp.nstr(x,8) for x in (max_cot,max_gauss,max_h)])


if __name__=="__main__":
    print(f"{group_checks()} signed parent-kernel orbit elements")
    numeric_checks()
