"""Exact finite checks for the smooth-sum p-adic population supplement."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import re

P, Q = 3, 2
CSTAR = F(59049, 16384)
LEFT, RIGHT = F(81, 256), 2/CSTAR
HEIGHT, WITNESS = 14, 859430


def ceil_power(x, q):
    s = F(1)
    while s < x:
        s *= q
    while s / q >= x:
        s /= q
    return s


def row(x, C, p, q, j, closed):
    s = ceil_power(x/p**j, q)
    L, count = s*p**j, 1
    while L < C*x or (closed and L == C*x):
        L *= q
        count *= q
    return s, count - 1


def interval_checks():
    cases = fibers = transitions = 0
    for p, q in [(2,3),(3,2),(3,4),(4,3),(5,2),(5,3),(7,2)]:
        for x, C, closed in product(
            [F(5,7), F(3,4), F(1), F(9,8)],
            [F(p), F(4*p+1,4), F(7*p,6), F(p*q)],
            [False, True]
        ):
            h = 3
            rows = [row(x,C,p,q,j,closed) for j in range(h)]
            H = max(s.denominator for s,b in rows)
            # A valuation-specific scale chosen large enough to clear ALL denominators.
            reachable = {0}
            prev = {0:(0,0)}
            prevs = int(H*rows[0][0])
            for j,(s,B) in enumerate(rows):
                sj = int(H*s)
                pj = p**j
                g = sj*pj
                mod = p*pj
                r = prevs//sj
                assert prevs == r*sj and B+1 >= r
                brute = {a+g*d for a in reachable for d in range(B+1)}
                by = {}
                for a in brute:
                    by.setdefault(a % mod, set()).add(a)
                predicted = {}
                for n0,(lo,hi) in prev.items():
                    raw_hi = hi+B*g
                    sizes = []
                    for k in range(p):
                        n1 = n0+k*pj
                        d = (((n1-lo)//pj)*pow(sj,-1,p))%p
                        assert (n1-lo)%pj == 0
                        A = lo+d*g
                        Z = raw_hi-(((raw_hi-A)//g)%p)*g
                        if Z>=A:
                            predicted[n1]=(A,Z)
                            assert by[n1] == set(range(A,Z+1,p*g))
                            sizes.append((Z-A)//(p*g)+1)
                        else:
                            assert n1 not in by
                            sizes.append(0)
                        transitions += 1
                    N = (hi-lo)//(pj*prevs)+1
                    length = r*(N-1)+B+1
                    a,b = divmod(length,p)
                    assert Counter(sizes) == Counter([a]*(p-b)+[a+1]*b)
                    assert sum(sizes) == length
                assert set(predicted) == set(by)
                fibers += len(by)
                reachable,prev,prevs = brute,predicted,sj
            cases += 1
    print(f'Exact interval/population audit: {cases} windows, {fibers} nonempty fibers, {transitions} child transitions.')


def seed_checks():
    assert RIGHT/LEFT > CSTAR-2
    a,b = F(13,25), F(27,50)
    assert LEFT*(CSTAR-2) < a < b < RIGHT
    # -32 <= i <= 1 contains all terms for all 14 rows over the whole phase band.
    assert F(2)**(-33)*3**(HEIGHT-1) < LEFT
    assert F(2)**2 > CSTAR*RIGHT
    coins = sorted(F(2)**i*3**j for j in range(HEIGHT) for i in range(-32,2)
                   if LEFT <= F(2)**i*3**j <= CSTAR*RIGHT)
    assert len(coins)==len(set(coins))
    events = sorted({LEFT,RIGHT} | {e for w in coins for e in (w,w/CSTAR) if LEFT<e<RIGHT})
    tests = events[1:-1] + [(l+r)/2 for l,r in zip(events,events[1:])]
    source = Path(__file__).with_name('Snug845PopulationSeed.lean').read_text()
    literal = source.split('def cells : List (Nat × Nat) := [',1)[1].split(']',1)[0]
    lean_tests = [F(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',literal)]
    assert sorted(tests) == sorted(lean_tests)
    M = 3**HEIGHT
    mask = (1<<M)-1
    closed_survivors = []
    for x in tests:
        for closed in (False, True):
            chosen = [w for w in coins if x<=w and (w<CSTAR*x or (closed and w==CSTAR*x))]
            state = 1
            for w in chosen:
                if w.denominator>1:
                    assert gcd(w.denominator,M)==1
                a = w.numerator*pow(w.denominator,-1,M)%M
                state |= ((state<<a)|(state>>(M-a)))&mask
            # Independent interval-carry exclusion, validated by explicit subset
            # sums for the separate short windows above.
            rows = [row(x,CSTAR,P,Q,j,closed) for j in range(HEIGHT)]
            D = max(s.denominator for s,b in rows)
            lo = hi = 0
            possible = True
            for j,(s,B) in enumerate(rows):
                sj = int(D*s)
                g = sj*3**j
                assert (WITNESS*D-lo)%3**j==0
                d = ((WITNESS*D-lo)//3**j*pow(sj,-1,3))%3
                lo += d*g
                hi += B*g
                hi -= ((hi-lo)//g)%3*g
                if lo>hi:
                    possible=False
                    break
            assert possible == bool(state>>WITNESS&1)
            if closed and possible:
                closed_survivors.append(x)
            else:
                assert not possible
    assert sorted(closed_survivors) == [F(3,8),F(27,64)]
    print(f'Exact modulo-3^14 certificate: {len(tests)} strict cells/boundaries, {len(coins)} candidate coins.')
    print('At the closed endpoint exactly two tested phases admit the residue: 3/8 and 27/64.')


def strong_checks():
    # Free cutoff x in (81/256,11/20), C=371/100 with a fixed cap w<2.
    C,L,U = F(371,100), F(81,256), F(11,20)
    h,R,D = 31,305980924526120,2**52
    coins=sorted((w,j) for j in range(h) for i in range(-52,1)
                 if L <= (w:=F(2)**i*3**j) < 2)
    assert F(2)**(-53)*3**(h-1)<L
    assert 0<=R<3**h
    events=sorted({L,U} | {e for w,j in coins for e in (w,w/C) if L<e<U})
    tests=sorted(events[1:-1]+[(l+r)/2 for l,r in zip(events,events[1:])])
    source = Path(__file__).with_name('Snug845PopulationSeed.lean').read_text()
    literal = source.split('def strongCells : List (Nat × Nat) := [',1)[1].split(']',1)[0]
    lean_tests = [F(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',literal)]
    assert lean_tests == tests
    states = 0
    for x in tests:
        support={0}
        all_rows=[]
        for j in range(h):
            contributions={0}
            for w,k in coins:
                if k==j and x<=w<=C*x:
                    assert (w*D).denominator==1
                    contributions |= {a+int(w*D) for a in contributions}
            all_rows.append(contributions)
            support={a+b for a in support for b in contributions
                     if (a+b-R*D)%3**(j+1)==0}
            states+=len(support)
        assert not support
        # Independent interval prune in exact length units.
        lo=hi=0
        seen_live=True
        for j,W in enumerate(all_rows):
            sj=int(ceil_power(x/3**j,2)*D)
            g=sj*3**j
            B=len(W)-1
            assert W=={k*g for k in range(B+1)}
            assert (R*D-lo)%3**j==0
            d=((R*D-lo)//3**j*pow(sj,-1,3))%3
            lo+=d*g
            hi+=B*g
            hi-=((hi-lo)//g)%3*g
            if lo>hi:
                seen_live=False
                break
        assert not seen_live
    c=F(37057,10000)
    low,high=F(539697,10**6),F(539705,10**6)
    assert L*(c-2)<low<high<min(U,2/c)
    assert (high-low)/(2*high)>F(1,200000)
    print(f'Exact modulo-3^31 cap certificate: {len(tests)} cells/boundaries, {len(coins)} candidate coins, {states} live prefix sums.')


def explicit_examples():
    def cutoff_support(n, a, C, closed):
        top = (C.numerator*a-(0 if closed else 1))//C.denominator
        lo=hi=0
        pj=1
        sj=int(ceil_power(F(a),2))
        while pj<=top:
            prev=sj
            while sj>1 and (sj//2)*pj>=a:
                sj//=2
            g=sj*pj
            B=0
            w=g
            while w<=top:
                w*=2
                B=2*B+1
            assert B+1>=prev//sj
            assert (n-lo)%pj==0
            d=((n-lo)//pj*pow(sj,-1,3))%3
            lo+=d*g
            hi+=B*g
            hi-=((hi-lo)//g)%3*g
            if lo>hi or lo>n:
                return False
            pj*=3
        assert sj==1
        return lo<=n<=hi

    cases=[
        (575996750590649236700, F(31381059609,8589934592)),
        (105035213191700448659483446801189619301627743903,
         F(16677181699666569,4503599627370496)),
    ]
    for n,C in cases:
        smooth=[]
        p3=1
        while p3<=n:
            w=p3
            while w<=n:
                smooth.append(w)
                w*=2
            p3*=3
        assert len(smooth)==len(set(smooth))
        assert not any(cutoff_support(n,a,C,False) for a in smooth)
        closed=[a for a in smooth if cutoff_support(n,a,C,True)]
        assert closed
        print(f'Exact optimum of {n}: {C} ({len(smooth)} cutoffs).')

if __name__ == '__main__':
    interval_checks()
    seed_checks()
    strong_checks()
    explicit_examples()
