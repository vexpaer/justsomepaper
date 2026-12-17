#!/usr/bin/env python3
"""Exact finite checks for wide-radix.tex. The infinite argument is analytic."""
from fractions import Fraction as F
from itertools import pairwise
from math import gcd


def scale(p, q):
    k, power = 0, 1
    while power * p <= q:
        k, power = k + 1, power * p
    return k, F(q, power)


def qpow(q, i):
    return F(q**i) if i >= 0 else F(1, q**(-i))


def grid(p, q, x, h):
    out = []
    for j in range(h):
        v, e = F(p**j), 0
        while v < x:
            v, e = v*q, e+1
        while v/q >= x:
            v, e = v/q, e-1
        assert x <= v < q*x
        out.append((v, e))
    return out


def phases(p, q, c, h):
    walls = {F(1), F(q)}
    for j in range(h):
        for i in range(-2*h-2, 3):
            w = p**j*qpow(q,i)
            for x in (w, w/c):
                if 1 < x < q:
                    walls.add(x)
    walls = sorted(walls)
    return walls + [(a+b)/2 for a,b in pairwise(walls)]


def run(p, q, c, h, x, closed):
    gr = grid(p, q, x, h)
    ok = [v <= c*x if closed else v < c*x for v,_ in gr]
    mod = p**h
    reached = {0}
    weight = []
    common_den = q ** max(0, -min(e for _,e in gr))
    for j, ((v,e),full) in enumerate(zip(gr,ok)):
        if j:
            prev = gr[j-1][0]
            r = p*prev/v
            assert r in (1,q)
            if r == q:
                assert full and v < p*x
        # An independent modular sumset enumeration; not the count recursion.
        if full:
            val = p**j * pow(q,e,mod) % mod
            reached = {(a+d*val) % mod for a in reached for d in range(q)}
            weight.append(int(v*common_den))
    first = next((i for i,b in enumerate(ok) if b),h)
    assert len(reached) == p**(h-first)
    assert all(r % p**first == 0 for r in reached)
    # In small cases also enumerate actual integer sums before reduction.
    direct = 0
    if h <= 4 and q <= 13:
        ints = {0}
        for w in weight:
            ints = {n+d*w for n in ints for d in range(q)}
        inv = pow(common_den,-1,mod)
        assert {n*inv % mod for n in ints} == reached
        direct = len(ints)

    # At the long-block wall the second row must be strictly admitted.
    k,a = scale(p,q)
    forced = 0
    for j, ((v,_),full) in enumerate(zip(gr,ok)):
        if full and v < a*x and j+1 < h:
            assert ok[j+1] and gr[j+1][0] == p*v < c*x
            forced += 1
    return len(reached), direct, forced


def profile(p, q, c):
    k,_ = scale(p,q)
    g = 1 + 2*(c-p)/(p-1)
    w = c*g
    # u=Ct. On a normalized q-period, enumerate both positive and
    # negative octave shifts in the projected physical coin intervals.
    arcs = [(p**j*qpow(q,i), w*p**j*qpow(q,i), j)
            for j in range(k+1) for i in range(-3,2)]
    walls = sorted({F(1),F(q)} |
                   {z for a,b,_ in arcs for z in (a,b) if 1 < z < q})
    tested = 0
    for a,b in pairwise(walls):
        u = (a+b)/2
        j0 = min(j for lo,hi,j in arcs if lo < u < hi)
        for j in range(k+1):
            assert (j0 <= j) == (u < w*p**j)
            tested += 1
    return tested


def main():
    systems = ((2,5),(2,7),(2,9),(2,11),(2,13),(2,15),(2,17),(2,19),(2,21),(2,31),
               (3,10),(3,26),(3,82),(4,17),(4,63),(6,37),(6,79))
    windows = residues = direct = forced = arcs = 0
    for p,q in systems:
        assert gcd(p,q) == 1
        k,a = scale(p,q)
        low = p*a
        assert low < q
        for c in (low,(low+q)/2,F(q)-F(1,101)):
            assert low <= c < q
            arcs += profile(p,q,c)
            for h in (4, (7 if p <= 4 else 5)):
                for x in phases(p,q,c,h):
                    for closed in (False,True):
                        z,d,f = run(p,q,c,h,x,closed)
                        windows += 1
                        residues += z
                        direct += d
                        forced += f
        # Exact sign comparison C_* >= p a without evaluating radicals.
        def width(c):
            return c*(1+2*(c-p)/(p-1))
        if p == 2:
            assert (width(low) <= q) == (q not in (7,15))
        if (p,q) == (2,5):
            assert low == F(5,2) and width(low) == q
            for c in (F(249,100),F(251,100)):
                assert (width(c) > q) == (c > low)
    print(f"wide-radix: {len(systems)} coprime systems; {windows} exact windows")
    print(f"{residues} reachable residue checks; {direct} direct integer sums")
    print(f"{forced} forced second-full-row checks; {arcs} profile cell checks")
    print("Exact touching case p=2, q=5, C=5/2 checked under both conventions.")


if __name__ == "__main__":
    main()
