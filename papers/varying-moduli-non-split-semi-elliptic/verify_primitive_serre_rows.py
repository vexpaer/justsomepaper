"""Finite checks for the primitive Serre row argument; not an arithmetic proof."""
from math import gcd
from collections import Counter
import mpmath as mp
from verify_horizontal_serre_characters import primitive_root, mapping, phi


def signed(x, y, q):
    a = (x % q, y % q)
    b = (-x % q, -y % q)
    return min(a, b)


def valuation(x, p, a):
    if not x:
        return a
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


def finite_checks():
    fibers = intersections = tests = lines = 0
    for p in (3, 5, 7, 11):
        for a in (1, 2, 3):
            q = p**a
            vs = {signed(x, y, q) for x in range(q) for y in range(q)
                  if x % p or y % p}
            assert len(vs) == (q*q-(q//p)**2)//2
            if a > 1:
                cnt = Counter(signed(x, y, q//p) for x, y in vs)
                assert len(cnt) == ((q//p)**2-(q//p//p)**2)//2
                assert all(n == p*p for n in cnt.values())
                assert len(cnt) + sum(n-1 for n in cnt.values()) == len(vs)
                fibers += sum(cnt.values())
            if q > 125:
                continue
            units = [u for u in range(q) if gcd(u, q) == 1]
            assert len(units) == phi(p, a)
            full = {(1, y) for y in range(0, q, p)} | {(x, 1) for x in range(q)}
            assert len(full) == q + q//p
            for k in range(1, a):
                t = p**k
                ratio = set()
                orbit = set()
                for u in units:
                    ui = pow(u, -1, q)
                    for v in range(q):
                        for w in units:
                            h11 = (u+t*v) % q
                            h21 = (t*(w-u-t*v)) % q
                            orbit.add((1, w*t*pow(h11,-1,q)%q))
                            if h21 == 0:
                                ratio.add(h11*ui % q)
                                intersections += 1
                assert ratio == set(range(1, q, t))
                assert orbit == {(1,y) for y in range(q) if valuation(y,p,a)==k}
                lines += len(orbit)
                for b in range(1,a+1):
                    assert all(h % (p**b)==1 for h in ratio) == (k>=b)
                    tests += 1
    return fibers, intersections, lines, tests


def analytic_checks():
    mp.mp.dps = 60
    tau = mp.mpc('.31', '.73')
    nome = mp.exp(mp.pi*1j*tau)
    T = nome**2
    twopi = 2j*mp.pi
    def B(x, y):
        z = mp.pi*(x+y*tau)
        return mp.pi*mp.jtheta(1,z,nome,1)/mp.jtheta(1,z,nome)+twopi*y
    err = [mp.mpf(0)]*3
    counts = [0]*3
    for p, a in ((3,2),(3,3),(5,2),(7,2),(11,2)):
        q = p**a
        n = phi(p, a)
        root = primitive_root(q, n)
        logs = mapping(root, q, n)
        for j in range(1,n,2):
            b, f, d0 = a, q, 1
            while b>1 and j%(d0*p)==0:
                b, f, d0 = b-1, f//p, d0*p
            if b==a:
                continue
            eps = mp.exp(twopi*j/n)
            us = mapping(root%f, f, phi(p,b))
            chi = {r:eps**e for r,e in logs.items()}
            chi0 = {s:eps**e for s,e in us.items()}
            es = [mp.exp(twopi*r/f) for r in range(f)]
            gauss = sum(chi0[r]*es[r] for r in us)
            cache = {}
            for h in range(1,p):
                for ell in (-3,-2,-1,0,1,2,3):
                    direct=sum(chi0[s]*es[s*ell%f] for s in us if s%p==h)
                    filtered=sum(mp.exp(-twopi*k*h/p) *
                        ((mp.conj(chi0[(ell+k*(f//p))%f])*gauss)
                         if (ell+k*(f//p))%p else 0)
                        for k in range(p))/p
                    err[0]=max(err[0],abs(direct-filtered))
                    counts[0]+=1
                for ell in range(-36,37):
                    cache[h,ell]=sum(chi0[s]*es[s*ell%f] for s in us if s%p==h)
            direct=mp.fsum(chi[r]*B(mp.mpf(r)/q,mp.mpf(r%p)/p) for r in chi)
            terms=[]
            for h in range(1,p):
                y=mp.mpf(h)/p
                terms.append((mp.mpf('.5')-y)*cache[h,0])
                for ell in range(1,37):
                    k=d0*ell
                    terms.append((T**(k*y)*cache[h,ell]-T**(k*(1-y))*cache[h,-ell])/(1-T**k))
            estimate=-twopi*d0*mp.fsum(terms)
            err[1]=max(err[1],abs(direct-estimate))
            counts[1]+=1
    for p in (3,5,7,11):
        for x,y in ((mp.mpf('.071'),mp.mpf('.123')),(mp.mpf('.31'),mp.mpf('.23'))):
            actual=mp.fsum(B(x+mp.mpf(i)/p,y+mp.mpf(j)/p) for i in range(p) for j in range(p))
            err[2]=max(err[2],abs(actual-p*B(p*x,p*y)))
            counts[2]+=1
    assert max(err)<mp.mpf('1e-49'),err
    return counts,[mp.nstr(e,8) for e in err]


if __name__=="__main__":
    print("Signed lifts, triangular intersections, orbit lines, conductor tests:",finite_checks())
    print("Filtered Gauss sums, adjacent rows and zeta trace checks:",analytic_checks())
