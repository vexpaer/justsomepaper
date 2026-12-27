"""Replay all-line sigma basis, lift counts and selected elliptic identities."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import mpmath as mp


def lines(p, a):
    q = p**a
    return [(x, 1) for x in range(q)] + [(1, p*y) for y in range(q//p)]


def parent(v, q, p):
    x,y=v
    if y % p:
        return x*pow(y,-1,q)%q,1
    return 1,y*pow(x,-1,q)%q


def data(v,q):
    x,y=v
    return ((F(1),F(0)),(F(x,q),F(1,q))) if y==1 else ((F(1,q),F(y,q)),(F(0),F(1)))


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def basis_rows(u,v):
    a,b=u;c,d=v
    return [(a*a,a*b,b*b),(2*a*c,a*d+b*c,2*b*d),(c*c,c*d,d*d)]


def finite_checks():
    total=0
    parents=0
    sym2=0
    rec=0
    for p in (3,5,7,11,13):
        for a in (1,2,3):
            q=p**a
            V=lines(p,a)
            assert len(V)==len(set(V))==q+q//p
            if a>1:
                cnt=Counter(parent(v,q//p,p) for v in V)
                assert cnt=={v:p for v in lines(p,a-1)}
                parents+=len(cnt)
            for v in V:
                u,w=data(v,q)
                assert det(u,w)==F(1,q)
                x=(w[1]*q,-u[1]*q)
                y=(-w[0]*q,u[0]*q)
                assert all(k.denominator==1 for k in x+y)
                assert {tuple(int(i)%2 for i in t) for t in (x,y,tuple(a+b for a,b in zip(x,y)))}=={(0,1),(1,0),(1,1)}
                R=basis_rows(u,w)
                S=basis_rows(x,y)
                assert [[sum(S[i][k]*R[k][j] for k in range(3)) for j in range(3)] for i in range(3)]==[[int(i==j) for j in range(3)] for i in range(3)]
                total+=1
                sym2+=9
        X,Y=F(3,17),F(-2,9)
        seq=[X,Y]
        for k in range(14):
            seq.append((p+1)*seq[-1]-p*seq[-2])
            assert seq[-1]==X+F(p**(k+2)-1,p-1)*(Y-X)
            rec+=1
    return total, parents, sym2, rec


def analytic_checks():
    mp.mp.dps=110
    tau=mp.mpc('.31','.73')
    pi=mp.pi
    def to_c(v):
        a,b=(mp.mpf(x.numerator)/x.denominator for x in v)
        return a+b*tau
    def ell(u,v):
        while True:
            vv=v-mp.nint(mp.re(v/u))*u
            if abs(vv/u)<1:
                u,v=vv,-u
            else:
                v=vv
                break
        return u,v
    def setup(u,v):
        u,v=ell(u,v)
        t=v/u
        T=mp.exp(2j*pi*t)
        nm=mp.exp(1j*pi*t)
        eta=(pi*pi/(3*u))*(1-24*mp.fsum(n*T**n/(1-T**n) for n in range(1,113)))
        g2=(4*pi**4/(3*u**4))*(1+240*mp.fsum(n**3*T**n/(1-T**n) for n in range(1,113)))
        etav=t*eta-2j*pi/u
        def w_eta(w):
            n=mp.nint(mp.im(w/u)/mp.im(t))
            m=mp.nint(mp.re(w/u-n*t))
            assert abs(w-m*u-n*v)<mp.mpf('1e-50')
            return m*eta+n*etav
        def wp(z):
            zz=pi*z/u
            A=mp.jtheta(1,zz,nm)
            B=mp.jtheta(1,zz,nm,1)
            C=mp.jtheta(1,zz,nm,2)
            return -(pi/u)**2*(C/A-(B/A)**2)-eta/u
        def sigma(z):
            return u/pi*mp.exp(eta*z*z/(2*u))*mp.jtheta(1,pi*z/u,nm)/mp.jtheta(1,0,nm,1)
        return w_eta,wp,sigma,g2

    eta,wp,_,_=setup(1,tau)
    @lru_cache(None)
    def kc(v,q):
        z=(v[0]+tau*v[1])/q
        return mp.fsum(wp(k*z) for k in range(1,q))
    err=[mp.mpf(0)]*5
    cnt=[0]*5
    for p,a in ((3,1),(3,2),(5,1),(5,2),(7,1)):
        q=p**a
        V=lines(p,a)
        err[3]=max(err[3],abs(mp.fsum(kc(v,q) for v in V)))
        cnt[3]+=1
        for v in V:
            weta,Cwp,sigma,g2=setup(*(to_c(u) for u in data(v,q)))
            x=weta(1)
            err[0]=max(err[0],abs(x-q*eta(1)-kc(v,q)))
            err[1]=max(err[1],abs(weta(tau)-tau*x+2j*pi*q))
            cnt[0]+=1
            cnt[1]+=1
            if v[0]<2 and v[1]<=p:
                for w in (1,tau,1+tau):
                    z=w/2
                    out=sigma(z)**4*(6*Cwp(z)**2-g2/2)*mp.exp(-w*weta(w)/2)
                    err[2]=max(err[2],abs(out-2))
                    cnt[2]+=1
        if a>1:
            groups={v:[] for v in lines(p,a-1)}
            for v in V: groups[parent(v,q//p,p)].append(v)
            for v,C in groups.items():
                assert len(C)==p
                low=kc(v,q//p)
                d=mp.fsum(kc(u,q) for u in C)-p*(p+1)*low
                err[4]=max(err[4],abs(d))
                cnt[4]+=1
    assert max(err)<mp.mpf('1e-48'),err
    return cnt,[mp.nstr(a,7) for a in err]


def coordinate_checks():
    """Replay local sign and averaging in a rational permutation model.
    
    The even block is a terminal row modulo its constant vector; the odd
    block has one free coordinate per signed primitive generator. These
    calculations do not certify the analytic or open-image theorems.
    """
    from random import Random
    rng = Random(12160118)
    sign_checks = averaging_checks = 0
    for sizes in ((4,), (6, 12), (12, 20, 30), (30, 42)):
        for _ in range(80):
            # Several coordinates of the ambient fixed algebraic basis,
            # including rational-valued logarithm coordinates.
            column_count = 1 + rng.randrange(8)
            for _ in range(column_count):
                base = F(rng.randrange(-8, 9), rng.randrange(1, 11))
                evens, odds = [], []
                for n in sizes:
                    row = [F(rng.randrange(-9, 10), rng.randrange(1, 8)) for _ in range(n)]
                    row[rng.randrange(n)] = F(0)  # omitted line
                    evens.append(row)
                    odds.append([F(rng.randrange(-5, 6), rng.randrange(1, 8)) for _ in range(n)])
                # Keep all unrelated primes and the rational right hand side fixed.
                data = {("base", 0, 0): base}
                for i, (row, odd) in enumerate(zip(evens, odds)):
                    for j, (k, b) in enumerate(zip(row, odd)):
                        data["even", i, j] = k
                        data["odd", i, j] = b
                for i, n in enumerate(sizes):
                    translated = {key: (-c if key[:2] == ("odd", i) else c)
                                  for key, c in data.items()}
                    for key, c in data.items():
                        assert (c-translated[key])/2 == (c if key[:2] == ("odd", i) else 0)
                        sign_checks += 1
                    # A transitive finite group average agrees with the cyclic shift
                    # average on one permutation row modulo its constant vector.
                    row = evens[i]
                    mean = sum(row)/n
                    for j in range(n):
                        projected = row[j] - sum(row[(j+k) % n] for k in range(n))/n
                        assert projected == row[j]-mean
                        averaging_checks += 1
                    recovered = [c - (row[j0]-mean) for c in (x-mean for x in row)
                                 for j0 in [row.index(0)]]
                    assert recovered == row
    return sign_checks, averaging_checks


if __name__=="__main__":
    print("All cyclic lines, parent fibers, Sym^2 identities, recurrence:",finite_checks())
    print("Eta trace, Legendre index, sigma duplication, row sums, parent trace:",analytic_checks())
    print("Baker-coordinate local sign and terminal averaging:", coordinate_checks())
