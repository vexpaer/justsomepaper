#!/usr/bin/env python3
"""Exact-rational examples for the paired endpoint certificate; no dependencies."""
from fractions import Fraction as F
from math import gcd, log


def least(p, q, j, x):
    """The floating estimate is only a starting point; comparisons are exact."""
    z = p**j * F(q)**int((log(float(x)) - j*log(p))/log(q))
    while z < x:
        z *= q
    while z/q >= x:
        z /= q
    return z


def prepare(p, q, P, C, x, m):
    r, B = P-p, P//q
    g, G = 1+2*(C-p)/(p-1), q*C/P
    e = min(g-1, P/C-1, q*C/P-1, G/g-1)/16
    U = (1+4*e)*x
    L = (U/G+(1+e)*x/g)/2
    L0 = L
    goal = (1+max(C/P,F(1,q)))*x/2
    assert U/L<G and L<x<U<min(P*x/C,C*x/B)
    A, out, ntrim = F(0), [], 0
    for j in range(m):
        w = least(p,q,j,U)
        add = r*w
        if L <= goal:
            lo, hi = max(U,C*L/B), min(q*L,C*x/B)
            assert lo < hi
            z = least(p,q,j,(2*lo+hi)/3)
            if z < (lo+2*hi)/3:
                add, L = B*z, B*z/C
                ntrim += 1
        A += add
        out.append(A)
    assert U/G < (1+e)*x/g and L0 < (1+e)*x/g
    assert (1+2*e)*x < U
    return L0,U,L,A,out,ntrim


def phase_check(p,q,C,x,L,U,Aseq):
    """Independent finite test: split at all coin entry and exit walls."""
    walls = {L,U,x}
    rowcoins = []
    for j in range(len(Aseq)):
        w, coins = least(p,q,j,L), []
        while w <= C*U:
            coins.append(w)
            for y in (w,w/C):
                if L <= y <= U:
                    walls.add(y)
            w *= q
        rowcoins.append(coins)
    e = sorted(walls)
    phases = sorted(walls | {(a+b)/2 for a,b in zip(e,e[1:])})
    moduli = [p**(j+1) for j in range(len(Aseq))]
    def residue(y,m):
        return y.numerator * pow(y.denominator,-1,m) % m
    prior = F(0)
    for j,(A,M,cs) in enumerate(zip(Aseq,moduli,rowcoins)):
        step = A-prior
        need = residue(step,M)
        rowcoins[j] = [(w,w/C,{d for d in range(q**len(cs))
                               if d*wm%M==need}, step/w)
                       for w,wm in ((w,residue(w,M)) for w in cs)]
        prior=A
    for strict in (False,True):
        live = phases
        for row in rowcoins:
            next_live = []
            for y in live:
                allowed = [k for k, (w, c, _, _) in enumerate(row)
                           if w>=y and (c<y or (not strict and c==y))]
                if not allowed:
                    # For all banks in these test cases C>q and a row is nonempty.
                    raise AssertionError((y, row))
                k=allowed[0]
                w, _, coeffs, prescribed = row[k]
                survival = {d for d in coeffs if d<q**len(allowed)}
                if survival:
                    assert survival=={prescribed}
                    next_live.append(y)
            live=next_live
            if not live:
                break
        assert live == ([] if strict else [x]), (p,q,C,strict,live[:30])
    return len(phases)


def replay(p,q,u,v):
    assert gcd(p,q)==1 and v
    P=q
    while P<=p:
        P*=q
    C=F(q)**u*F(p)**v
    assert p<C<P and q*(P-p)<p
    m=8
    while True:
        coin=least(p,q,m,F(1))
        x=coin if v>0 else coin/C
        L0,U,L,A,out,ntrim=prepare(p,q,P,C,x,m)
        if L>max(C/P,F(1,q))*x:
            break
        m*=2
        if m>16384:
            raise ValueError('example outside replay budget')
    for j in range(m,m+abs(v)+1):
        if j==m:
            A+=(P-p)*x if v>0 else C*x
            if v>0:
                U_live= x
            else:
                U_live=U
        elif j==m+abs(v):
            A+=C*x if v>0 else (P-p)*x
        else:
            A+=(P-p)*least(p,q,j,U_live)
        out.append(A)
    n=phase_check(p,q,C,x,L0,U,out)
    print(f'p={p} q={q} C={C} v={v:+d} prep={m} trim={ntrim} depth={len(out)} phases={n}: PASS',flush=True)


if __name__=='__main__':
    examples = [
        (3,2,-3,3), (3,2,5,-2), (3,2,-6,5), (3,2,8,-4), (3,2,13,-7),
        (7,2,-14,6), (7,2,31,-10),
        (15,2,-125,33), (15,2,168,-42),
        (7,3,-23,14), (7,3,39,-21),
        (13,4,-37,21), (13,4,87,-46),
        (23,5,-37,20), (23,5,113,-57),
    ]
    for inputs in examples:
        replay(*inputs)
