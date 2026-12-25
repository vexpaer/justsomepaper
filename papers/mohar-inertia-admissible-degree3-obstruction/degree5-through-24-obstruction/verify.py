#!/usr/bin/env python3
"""Exact rational checker for the punctured-Boolean interpolation certificates.

No numerical solver or floating-point arithmetic is used.
"""
from fractions import Fraction as F
from math import comb, prod, lcm

CASES = (
    (5, 26, (0, 2, 8, 16, 22, 25)),
    (6, 37, (0, 2, 9, 18, 27, 33, 36)),
    (7, 50, (0, 2, 9, 19, 30, 39, 46, 49)),
    (8, 65, (0, 2, 9, 20, 32, 44, 54, 61, 64)),
    (9, 82, (0, 2, 9, 20, 33, 47, 60, 71, 78, 81)),
    (10, 101, (0, 2, 10, 21, 34, 50, 65, 79, 90, 97, 100)),
    (11, 122, (0, 2, 10, 21, 35, 52, 69, 85, 100, 111, 118, 121)),
    (12, 145, (0, 2, 10, 21, 36, 53, 72, 90, 108, 122, 134, 141, 144)),
    (13, 170, (0, 2, 10, 21, 36, 54, 74, 94, 114, 132, 147, 159, 166, 169)),
    (14, 197, (0, 2, 10, 21, 37, 55, 76, 98, 119, 140, 159, 174, 186, 193, 196)),
    (15, 225, (0, 2, 10, 21, 37, 56, 77, 100, 123, 146, 168, 186, 202, 214, 221, 224)),
    (16, 256, (0, 2, 10, 21, 37, 57, 79, 102, 127, 152, 176, 198, 217, 233, 245, 252, 255)),
    (17, 289, (0, 2, 10, 22, 38, 57, 80, 104, 130, 157, 183, 208, 230, 250, 266, 278, 285, 288)),
    (18, 324, (0, 2, 10, 22, 38, 58, 81, 106, 133, 161, 189, 216, 242, 265, 285, 301, 313, 320, 323)),
    (19, 361, (0, 2, 10, 22, 38, 58, 81, 108, 136, 165, 195, 224, 252, 278, 301, 321, 338, 350, 357, 360)),
    (20, 399, (0, 2, 10, 22, 38, 58, 82, 109, 137, 168, 199, 230, 260, 289, 315, 339, 359, 376, 388, 395, 398)),
    (21, 440, (0, 2, 10, 22, 38, 59, 83, 110, 139, 170, 203, 236, 268, 299, 329, 356, 380, 400, 417, 429, 436, 439)),
    (22, 483, (0, 2, 10, 22, 38, 59, 83, 111, 141, 173, 206, 241, 275, 308, 341, 371, 398, 423, 443, 460, 472, 479, 482)),
    (23, 528, (0, 2, 10, 22, 38, 59, 84, 111, 142, 175, 210, 245, 281, 317, 351, 384, 415, 443, 467, 488, 505, 517, 524, 527)),
    (24, 574, (0, 2, 10, 22, 38, 59, 84, 112, 143, 177, 212, 249, 286, 324, 360, 396, 429, 460, 489, 513, 534, 551, 563, 570, 573)),
)

def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def certificate(s, q, J):
    assert len(J) == s+1 and tuple(sorted(set(J))) == J
    assert 0 <= J[0] < J[-1] < q
    w = [prod((F(q-k, j-k) for k in J if k != j), start=F(1))
         for j in J]
    L = lcm(*(x.denominator for x in w))
    W = [int(x*L) for x in w]
    r = []
    for t in range(q+1):
        c = comb(q,t)
        num = L*c-sum(Wj*binom(j,t) for Wj,j in zip(W,J))
        r.append(F(num,L*c))
    B = -1-sum((x for x in w if x < 0), start=F(0))
    assert r[:s+1] == [F(0)]*(s+1)
    assert all(x>0 for x in r[s+1:]) and r[q] == 1
    assert all(a<=b for a,b in zip(r,r[1:]))
    assert 0 < B < 1
    D=max(t for t in range(q) if r[t]<=B)
    assert q-D>s
    return r,B,D

def verify():
    total=0
    for s,q,J in CASES:
        r,B,D=certificate(s,q,J)
        candidates=[]
        for i in range(q-D,D+1):
            j=max(i,q-i)
            if j>D:
                continue
            total+=1
            U=B-r[i]-r[j]
            if U<0:
                continue
            m=q-i
            assert 2*s < m
            if s>5:
                assert r[(m+1)//2] > U
            candidates.append((i,j))
        if s==5:
            pairs=[(i,j) for i in range(q-D,D+1)
                   for j in range(max(i,q-i),D+1)
                   if r[i]+r[j]<=B]
            assert pairs==[(12,14),(13,13)]
            U1=B-r[12]-r[14]
            U2=B-2*r[13]
            assert U1<r[7]
            assert U2<r[8] and U2<2*r[7]
            assert U2-r[7]<2*r[6]
            assert B==F(139,340)
            assert U1==F(25617,2600150) and U2==F(14853,1040060)
        print(f"s={s:2d} q={q:3d} D={D:3d} first-index candidates={len(candidates):2d} PASS")
    print(f"ALL {len(CASES)} CERTIFICATES PASS; {total} first-index checks")

if __name__=="__main__":
    verify()

