"""Independent exact replays for the corrected A380971/A380179 identity."""
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

@lru_cache(None)
def stir(r,a,b):
    if b<0 or b>a: return 0
    if a==0: return int(b==0)
    return (r+b)*stir(r,a-1,b)+stir(r,a-1,b-1)

def original(n,k):
    return sum(Fraction((-1)**(k-i)*(i+1)**(n-i+j),
                        factorial(j)*factorial(k-i))
               for i in range(k+1) for j in range(i+2))-comb(n+1,k)

def row(n,prev):
    return [1]+[(k+1)*prev[k]+prev[k-1]+k*comb(n,k)
                for k in range(1,n)]+[1]

def add_scaled(dst,src,scale=1,shift=0):
    for j,c in enumerate(src):
        dst[j+shift]+=scale*c

def even(p,w):
    return [0]+[j*(p[j] if j<len(p) else 0)+w*comb(w,j-1)
                for j in range(1,w+1)]

# Literal independently computed integer-index R_i, not the aggregate.
rows=[[1]]
for n in range(1,81):
    rows.append(row(n,rows[-1]))
direct=stirling=0
for n in range(81):
    for k,t in enumerate(rows[n]):
        assert t==sum(stir(r,n+1-r,k+1-r) for r in range(k+2))-comb(n+1,k)
        stirling+=1
        if n<=35:
            assert t==original(n,k)
            direct+=1

# Direct enumeration of all i < 2^14. Leading zeroes do not change R_0.
rs=[[0]]
for i in range(1,2**14):
    p=rs[i//2]
    r=[0]+p if i%2 else even(p,(i//2).bit_count())
    assert len(r)<=i.bit_count()+1
    rs.append(r)
pairs=0
for m in range(1,15):
    s=[0]*(m+1); literal=[0]*(m+1)
    for i in range(2**m):
        w=i.bit_count()
        for j,c in enumerate(rs[i]):
            s[j]+=(-1)**(w+j)*c
            if w<=j: literal[j]+=(-1)**(w+j)*c
    assert s==[0]+rows[m-1][:-1]+[0]
    if m>=2: assert literal[1]==comb(m,2)
    pairs+=m-1

# A separate weight-grouped recurrence, computing the actual unsigned
# coefficient sums before applying signs. This does not use the simplified
# S_m(x) identity or the A380179 recurrence in its computation.
by_weight=[[0]]
checks=0
for m in range(1,82):
    nex=[[0]*(w+1) for w in range(m+1)]
    for w,p in enumerate(by_weight):
        add_scaled(nex[w+1],p,shift=1)
        for j in range(1,w+1):
            nex[w][j]+=j*p[j]+comb(m-1,w)*w*comb(w,j-1)
    s=[0]*(m+1)
    for w,p in enumerate(nex):
        for j,c in enumerate(p):
            s[j]+=(-1)**(w+j)*c
    assert s==[0]+rows[m-1][:-1]+[0]
    checks+=m-1
    by_weight=nex

data=[tuple(map(int,l.split())) for l in
      Path(__file__).with_name("a380179_data.txt").read_text().splitlines() if l.strip()]
flat=[x for r in rows[:45] for x in r]
assert len(data)==len(flat)==1035 and all((i,v)==d for i,(v,d) in enumerate(zip(flat,data)))
assert rs[1]==[0,0] and rs[2]==[0,1] and rs[4]==[0,2]
assert rows[2][0]==1 and sum(rs[i][1] for i in (1,2,4))==3
print(f"PASS: {direct} literal rational entries, {stirling} r-Stirling entries")
print(f"PASS: {len(rs)} binary polynomials, {pairs} corrected coefficients from direct enumeration")
print(f"PASS: {checks} corrected coefficients from independent weight grouping")
print("PASS: 1035 fixed public-repository entries; literal counterexample n=2,k=0: 1 != 3")
