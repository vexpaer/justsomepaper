#!/usr/bin/env python3
"""Exact cross-checks of finite window grids, good phases, and cylinder counts."""
from fractions import Fraction as F
from itertools import product


def power_above(p, q):
    w = q
    while w <= p:
        w *= q
    return w


def row_data(p, q, L, C, strict):
    j, power, U = 0, 1, C*L
    inside = (lambda x: x < U) if strict else (lambda x: x <= U)
    rows = []
    while inside(power):
        m = power
        while m < L:
            m *= q
        Q, w = 1, m
        while inside(w):
            Q *= q
            w *= q
        rows.append((m, Q))
        j += 1
        power *= p
    return rows


def advance(A, D, n, mod, p, m, Q):
    assert (n-A) % mod == (n-D) % mod == m % mod == 0
    u = pow(m//mod, -1, p)
    A += (((n-A)//mod)*u % p)*m
    D += (Q-1)*m
    D -= (((D-n)//mod)*u % p)*m
    return A, D


def exact_windows():
    tested = 0
    individual = 0
    empty = 0
    moments = 0
    for p, q in [(3,2),(2,3),(4,3),(5,2),(7,3),(13,4),(23,5)]:
        P = power_above(p,q)
        for L,C,strict in product(
                [F(5,3),F(3),F(13,2),F(11)],
                [F(7*p+P,8),F(p+P,2),F(p+7*P,8),F(P)],
                [False,True]):
            rows = row_data(p,q,L,C,strict)
            assert rows and rows[-1][0] == p**(len(rows)-1)
            # Direct enumeration of physical subset sums, including multiplicities.
            reachable = {0}
            children = {0:(0,0,True)}
            mod = 1
            for m,Q in rows:
                empty += (Q == 1)
                row_coins = [m*q**i for i in range(20) if q**i < Q]
                row_sums = {sum(w*d for w,d in zip(row_coins, ds))
                            for ds in product(range(q),repeat=len(row_coins))}
                assert row_sums == {m*d for d in range(Q)}
                reachable = {a+b for a in reachable for b in row_sums}
                residues = [[] for _ in range(p*mod)]
                for n in sorted(reachable):
                    residues[n%(p*mod)].append(n)
                new = {}
                for n in range(p*mod):
                    A,D,live = children[n%mod]
                    A,D = advance(A,D,n,mod,p,m,Q)
                    live = live and A <= D
                    assert residues[n] == (list(range(A,D+1,p*m)) if live else [])
                    new[n] = (A,D,live)
                    individual += 1
                for z,(A,D,_) in children.items():
                    ups = sorted((new[z+d*mod][0]-A)//m for d in range(p))
                    downs = sorted((D+(Q-1)*m-new[z+d*mod][1])//m for d in range(p))
                    assert ups == downs == list(range(p))
                    moments += 1
                children = new
                mod *= p
            for n,(A,D,live) in children.items():
                # Verify last-row step is the full modulus, not a sublattice.
                assert (not live) or A%mod == D%mod == n
            tested += 1
    print(f'{tested} exact physical windows, {individual} residue intervals; {empty} empty rows')
    print(f'{moments} exact conditional adjustment distributions, including virtual endpoints')


def scaled_least(p,q,j,x):
    m = F(p**j)
    while m >= q*x:
        m /= q
    while m < x:
        m *= q
    return m


def good_prefixes():
    total = 0
    for p,q,h in [(3,2,7),(2,3,8),(4,3,6),(5,2,5),(7,3,4)]:
        P=power_above(p,q)
        B=P//q
        C=F(999*P,1000)
        L,U=F(11,10),F(7,5)
        walls={L,U}
        for j in range(h):
            m=scaled_least(p,q,j,L)
            while m < q*U:
                for a in [m,m/q,B*m/C]:
                    if L<a<U:
                        walls.add(a)
                m*=q
        wall=sorted(walls)
        x=next(t for a,b in zip(wall,wall[1:]) if
               all(B*scaled_least(p,q,j,t:=(a+b)/2) < C*t for j in range(h)))
        ms=[scaled_least(p,q,j,x) for j in range(h)]
        scale=max(t.denominator for t in ms)
        mod=1
        reachable={0}
        for m in ms:
            assert (m*scale).denominator==1
            mod*=p
            w=int(m*scale)
            reachable={(a+d*w)%mod for a in reachable for d in range(P)}
        assert len(reachable)==mod
        total += mod
    print(f'5 exact avoiding phases; all {total} residues survive full prefixes')


def cylinder_counts():
    checks=0
    for p in (2,3,4,5,6):
        for M,h in ((3,0),(3,1),(4,2),(4,3)):
            mod,low=p**M,p**h
            for a in range(min(low,9)):
                allowed=[r for r in range(a,mod,low) if (17*r+3)%11 in (1,2)]
                S=set(allowed)
                u=F(len(S)*low,mod)
                for t0,T in product((-51,0,17,123),(1,4,17,109,511)):
                    actual=sum(n%mod in S for n in range(t0,t0+T))
                    assert actual <= u*(T+mod)/low
                    checks+=1
    print(f'{checks} exact finite cylinder-transfer checks')


if __name__=='__main__':
    exact_windows()
    good_prefixes()
    cylinder_counts()
