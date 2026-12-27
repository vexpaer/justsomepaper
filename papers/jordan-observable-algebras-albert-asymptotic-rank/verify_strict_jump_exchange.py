"""Exact support and dimension audit; the border-rank-17 input is cited in the paper."""
from itertools import combinations, permutations, product

def supported(t):
    rows, cols = zip(*(divmod(x, 3) for x in t))
    return len(set(rows)) == len(set(cols)) == 3

WITNESS = {(0,4,8), (1,5,6), (3,7,2), (5,6,1), (7,2,3), (8,0,4)}
sets = tuple({e[i] for e in WITNESS} for i in range(3))
assert [len(s) for s in sets] == [6, 6, 6]
assert {t for t in product(*sets) if supported(t)} == WITNESS

# Independent exact upper check for coordinate extraction only, not ordinary subrank.
leg_masks = [sum(1 << i for i in s) for s in combinations(range(9), 7)]
support = [(tuple(1 << (3 * r + c) for r,c in zip(rs,cs))) for rs in permutations(range(3)) for cs in permutations(range(3))]
assert len(set(support)) == 36
pair_masks = {}
for x,y in product(leg_masks, repeat=2):
    z = {}
    for i,j,k in support:
        if x & i and y & j:
            z[k] = z.get(k, 0) + 1
    pair_masks[x,y] = z
for zcounts in pair_masks.values():
    for z in leg_masks:
        assert sum(n == 1 and (z & t) != 0 for t,n in zcounts.items()) < 7

def ceil_div(n,d):
    return (n+d-1)//d

def profile(k, pattern):
    J = max(j for j in range(k) if 9**j * 2*k <= 9**(k-1))
    D=9**k
    mj=[]
    for j in range(1,J+1):
        cap=D//(2*k*9**j)
        residue=2 if j==1 else 0
        assert cap>=residue
        mj.append(residue+4*(((cap-residue)//4)*pattern//2))
    m0=D-9**(k-1)-sum(m*9**j for j,m in enumerate(mj,1))
    assert m0%4==2 and 18*m0>=7*D
    return tuple([m0]+mj+[0]*(k-2-J)+[1])

checks=0
for k in range(3,25):
    D=9**k
    for T,U in product((profile(k,p) for p in (0,1,2)), repeat=2):
        A=sum(m*6**j for j,m in enumerate(T))
        B=sum(m*17**j for j,m in enumerate(U))
        for a,b in product(range(1,8), repeat=2):
            M=max(a,b)
            g,h=D**(M-a),D**(M-b)
            r=max(2,ceil_div(h*B**b,g*A**a))
            ub=max(2,ceil_div(18**a*17**((k-1)*b),7**a*9**((k-1)*b)))
            assert g*A**a*r>=h*B**b and r<=ub<D**M
            checks+=1
assert ceil_div(594+6*17+17**2,630+2*6+6**2)==2
print(f"{len(leg_masks)**3:,} coordinate masks; {checks:,} strict-jump exchange arithmetic cases")
