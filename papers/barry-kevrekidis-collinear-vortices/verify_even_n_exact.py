#!/usr/bin/env python3
"""Exact integer verification of even-N Conjecture 4.6 certificates.

The JSON input is untrusted; the checks below use Python integers only.
See EVEN-N-EXACT-CERTIFICATES.md for the mathematical reduction.
"""
import json
from math import isqrt
from pathlib import Path

S = 10**24
Q = 10**40
T = 10**16
NMAX = 128

def require(test, msg):
    if not test:
        raise ArithmeticError(msg)

def residual_interval(p):
    """Return rigorous lower/upper bounds for Q*(x-F(x))."""
    lo, hi = [], []
    for i, pi in enumerate(p):
        a = b = Q*pi//S
        for j, pj in enumerate(p):
            if i == j:
                continue
            num = (-1 if (i+j)%2 == 0 else 1)*Q*S
            den = pj-pi
            a += num//den
            b -= (-num)//den
        lo.append(a)
        hi.append(b)
    return lo, hi

def bareiss_pd(M):
    """Sylvester criterion: fraction-free exact leading principal minors."""
    A = [row[:] for row in M]
    prev = 1
    for k in range(len(A)):
        piv = A[k][k]
        require(piv > 0, f"nonpositive leading minor {k+1}")
        for i in range(k+1, len(A)):
            for j in range(i, len(A)):
                a, rem = divmod(piv*A[i][j]-A[i][k]*A[k][j], prev)
                require(rem == 0, "inexact Bareiss division")
                A[i][j] = A[j][i] = a
        prev = piv

def verify(r):
    m = len(r)
    n = 2*m
    require(4 <= n <= NMAX, "outside proven range")
    require(r[0] > 0 and all(a < b for a,b in zip(r,r[1:])), "not ordered")
    p = [-a for a in reversed(r)] + r
    lo, hi = residual_interval(p)
    e = max(map(abs, lo+hi))
    eps_num = (isqrt(n-1)+1)*e
    # norm(x-F(x)) <= ceil(sqrt(N))*max coordinate residual < 10^-18
    require(eps_num*10**18 < Q, "residual bound")
    # Both approximate and true pair distances exceed 10^-3.
    require(all((b-a)*1000 > S+2*S*1000//10**18
                for a,b in zip(p,p[1:])), "gap bound")
    # Folded even Hessian, rounded down off-diagonal; exact zero row sums.
    A = [[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1,m):
            v = ((-1)**(i+j)*4*r[i]*r[j]*S*S*T)//(r[j]**2-r[i]**2)**2
            A[i][j] = A[j][i] = v
            A[i][i] -= v
            A[j][j] -= v
    # Test M = H_even + (3/m)11^T - 1.995 I, with rounding.
    for i in range(m):
        for j in range(m):
            A[i][j] += 3*T//m
        A[i][i] -= 399*T//200
    bareiss_pd(A)
    # 8(N-1)*10^-18/(10^-3)^3 + (2(m-1)+m)/T < 1/200.
    # Entire error bound is checked by cross multiplication.
    require(200*(8*(n-1)*T + (3*m-2)*10**9) < 10**9*T,
            "operator error bound")
    return eps_num

def main():
    obj = json.loads(Path(__file__).with_name("even-n-certificates.json").read_text())
    require(set(obj) == {str(n) for n in range(4,NMAX+1,2)}, "missing case")
    emax = 0
    for n in range(4,NMAX+1,2):
        r = list(map(int,obj[str(n)]))
        require(len(r) == n//2, "wrong dimension")
        emax = max(emax, verify(r))
        print(f"N={n}: PASS; lambda_3(H) > 199/100")
    print(f"PASS: {(NMAX-2)//2} even dimensions; max residual norm upper bound = {emax}/{Q}")

if __name__ == "__main__":
    main()
