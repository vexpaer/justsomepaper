#!/usr/bin/env python3
"""Replay the exact rational inequality checks for the capped-W subrank proof."""
from fractions import Fraction as F
from itertools import product
from math import comb

def binom(k, a):
    return F(comb(k, a) * 2 ** (k - a), 3 ** k)

def verify_cap_probabilities():
    checked = 0
    for k in range(3, 15):
        for t in range((k + 2) // 3, k + 1):
            lo = max(0, k - 2*t)
            stay = sum(F(comb(k, a)*comb(k-a, b), 3**k)
                       for a in range(t+1) for b in range(min(t, k-a)+1)
                       if k-a-b <= t)
            mass = sum(binom(k, a) for a in range(lo, t + 1))
            tail = sum(binom(k, a) for a in range(t + 1, k + 1))
            assert 0 < stay <= mass <= 1
            assert 1-stay <= 3*tail
            if t < k:
                assert mass < 1
            # Count conditional Alice marginals entirely in integers/rationals.
            alpha = [sum(F(comb(k, a)*comb(k-a, b), 3**k)
                        for b in range(min(t, k-a)+1) if k-a-b <= t) / stay
                     for a in range(t+1)]
            assert sum(alpha) == 1
            assert sum(a*x for a,x in enumerate(alpha)) == F(k,3)
            if k <= 8:
                brute = sum(max(seq.count(j) for j in range(3)) <= t
                            for seq in product(range(3), repeat=k))
                assert stay == F(brute, 3**k)
            checked += 1
    return checked

def orbit_mixture(s, p):
    if s == 1:
        return [((1,0,0), F(1))]
    if s == 2:
        return [((2,0,0),3*p[2]),((1,1,0),F(3,2)*p[1])]
    if s == 3:
        return [((3,0,0),3*p[3]),((2,1,0),3*p[2]),((1,1,1),p[1]-p[2])]
    return [((4,0,0),3*p[4]),((3,1,0),3*p[3]),
            ((2,2,0),F(3,2)*p[2]-F(3,4)*(p[1]-p[3])),
            ((2,1,1),F(3,2)*(p[1]-p[3]))]

def verify_orbits():
    checked = 0
    for s in range(1,5):
        for m in range(max(2,s),90):
            k=3*m-s
            B=[comb(k,m-d) for d in range(s+1)]
            assert all(B[d]**2 >= B[d-1]*B[d+1] for d in range(1,s))
            def poly(z):
                return sum((3*d-s)*B[d]*z**d for d in range(s+1))
            l, r = F(0), F(8)
            assert poly(l) < 0 < poly(r)
            for _ in range(48):
                z = (l+r)/2
                if poly(z)>0: r=z
                else: l=z
            assert poly(l)<=0<=poly(r)
            if s==3:
                assert poly(F(B[1],B[2])) > 0
                assert r < F(B[1],B[2])
            if s==4:
                assert 2*B[2]==B[1] and B[3]*4<=B[1] and 8*B[4]<=B[1]
                assert 5*B[1]<=4*B[0]
                assert B[1]**3 >= B[0]**2*B[3]
                assert poly(F(1))<0
                assert l>1 and r*r < F(B[1],B[3])
            z=(l+r)/2
            weights=[B[d]*z**d for d in range(s+1)]
            p=[a/sum(weights) for a in weights]
            # Move a tiny mass between deficit 0 and 1 to set the mean
            # exactly at the rational approximation; no approximate values
            # are used to certify the manuscript's algebraic inequalities.
            delta=F(s,3)-sum(d*mass for d,mass in enumerate(p))
            p[1]+=delta
            p[0]-=delta
            assert min(p)>0
            mix=orbit_mixture(s,p)
            assert sum(v for _,v in mix)==1 and min(v for _,v in mix)>=0
            assert [sum(F(q.count(d),3)*v for q,v in mix) for d in range(s+1)]==p
            checked+=1
    return checked

if __name__ == "__main__":
    print(f"PASS: {verify_cap_probabilities()} cap probabilities; "
          f"{verify_orbits()} exact rational Gibbs-root/orbit checks.")
