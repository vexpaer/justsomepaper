#!/usr/bin/env python3
"""Exact O(N^2) certificate: three-neighbour path comparison.
Only the rational witnesses are inputs. No floating arithmetic or eigenvalue
calculation is needed. See THREE-NEIGHBOUR-CRITERION.md.
"""
import json
from math import isqrt
from pathlib import Path

S = 10**24
Q = 10**40
E = 10**6
GAMMA_NUM, GAMMA_DEN = 11, 20
NMAX = 256

def require(test, message):
    if not test:
        raise ArithmeticError(message)

def residual_bound(x):
    n = len(x)
    e = 0
    for i, pi in enumerate(x):
        lo = hi = Q*pi//S
        for j, pj in enumerate(x):
            if i == j:
                continue
            v = (-1 if (i+j)%2 == 0 else 1)*Q*S
            den = pj-pi
            lo += v//den
            hi -= (-v)//den
        e = max(e, abs(lo), abs(hi))
    return (isqrt(n-1)+1)*e

def verify(p):
    m = len(p)
    n = 2*m
    x = [-a for a in reversed(p)] + p
    require(p[0] > E and all(b-a > 2*E for a,b in zip(x,x[1:])), "order")
    eps = residual_bound(x)
    require(eps*10**18 < Q, "residual")
    prefix = 0
    for k in range(m-1):
        prefix += (p[k]-E)**2
        gap = p[k+1]-p[k]
        num = den = 1
        for side in (-1,1):
            i = m+k+(side == 1)
            for ell in (1,2,3):
                j = i+side*ell
                if not 0 <= j < n:
                    break
                d = (x[j]-x[i])*side
                # Coordinate enclosure radius E/S. Each difference error <=2E/S.
                if ell%2:
                    num *= d-2*E
                    den *= d+gap
                else:
                    num *= d+gap
                    den *= d+2*E
        # upper bound for c_k*gap_true^2, using equilibrium cut identity
        qnum = (gap+2*E)*((k+1)*S*S-2*prefix)
        qden = S*S*(p[k]+p[k+1]-2*E)
        require(qnum > 0 and qden > 0, "positive cut bound")
        require(GAMMA_DEN*num*qden > GAMMA_NUM*den*qnum,
                f"local spectral comparison N={n}, k={k+1}")
    return eps

def main():
    directory = Path(__file__).parent
    rows = {}
    for name in ("even-n-certificates.json", "even-n-local-130-256.json"):
        new = json.loads((directory/name).read_text())
        require(not (set(rows) & set(new)), "duplicate case")
        rows.update(new)
    require(set(rows) == {str(n) for n in range(4,NMAX+1,2)}, "missing case")
    emax = 0
    for n in range(4,NMAX+1,2):
        p = list(map(int,rows[str(n)]))
        require(len(p) == n//2, "dimension")
        emax = max(emax,verify(p))
        print(f"N={n}: PASS; lambda_3(H) > 11/10")
    print(f"PASS: {(NMAX-2)//2} even dimensions; max residual bound {emax}/{Q}")

if __name__ == "__main__":
    main()
