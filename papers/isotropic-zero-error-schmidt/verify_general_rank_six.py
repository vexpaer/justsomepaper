"""Exact active-set and threshold certificates for the three-factor rank-six test."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt

SINGLE = (1, 2, 4)
ODD = (1, 2, 4, 7)
EVEN = (3, 5, 6)


def profile(*masks):
    return tuple(masks.count(i) for i in range(1, 8))


def catalogue():
    edges = {profile(i, j, i ^ j) for i, j in combinations(ODD, 2)}
    loops = {profile(7, 7, k) for k in EVEN}
    bells = {profile(k, k, k) for k in EVEN}
    extras = set()
    for i, j, k in permutations(SINGLE):
        p = list(profile(7, i ^ j))
        p[i-1] = p[k-1] = Q(1, 2)
        extras.add(tuple(p))
    assert (len(edges), len(loops), len(bells), len(extras)) == (6,3,3,6)
    return sorted(edges | loops | bells), extras


def inequalities():
    """Return (row, bound) of G A <= b in seven mask coordinates."""
    out = []
    for i in range(1, 8):
        out.append((tuple(-int(k == i) for k in range(1,8)), 0))
    out.append((tuple(-int(k in EVEN) for k in range(1,8)), -1))
    for i in SINGLE:
        j, k = [p for p in SINGLE if p != i]
        out.append((tuple(int(m==i)-int(m in (j,k,j^k)) for m in range(1,8)),0))
        out.append((tuple(2*int(m==i)+int(m in EVEN) for m in range(1,8)),3))
        out.append((tuple(2*int(m in (j,k))+int(m in EVEN)-2*int(m==j^k)
                          for m in range(1,8)),3))
    assert len(out) == 17
    return out


def solve_integer(active):
    """Exact square solve via fraction-free elimination and back substitution."""
    M = [list(row)+[b] for row,b in active]
    n = len(M)
    before = 1
    for i in range(n):
        j = next((j for j in range(i,n) if M[j][i]),None)
        if j is None:
            return None
        M[j], M[i] = M[i], M[j]
        pivot = M[i][i]
        for j in range(i+1,n):
            a = M[j][i]
            for k in range(i+1,n+1):
                value, rem = divmod(pivot*M[j][k] - a*M[i][k], before)
                assert not rem
                M[j][k] = value
            M[j][i] = 0
        before = pivot
    out = []
    for i in range(n-1,-1,-1):
        rhs = M[i][-1]-sum(M[i][j]*out[j-i-1] for j in range(i+1,n))
        out.insert(0,Q(rhs,M[i][i]))
    return out


def vertex_replay():
    G = inequalities()
    # Eliminate A_7=3-sum_{i<7} A_i.
    reduced = [(tuple(v-row[-1] for v in row[:-1]),b-3*row[-1])
               for row,b in G]
    feasible = set()
    active_count = 0
    for act in combinations(reduced,6):
        active_count += 1
        sol = solve_integer(act)
        if sol is None:
            continue
        if all(sum(a*x for a,x in zip(row,sol))<=b for row,b in reduced):
            feasible.add(tuple(sol+[3-sum(sol)]))
    V,E = catalogue()
    mean=[sum(v[j] for v in V)*Q(1,len(V)) for j in range(7)]
    assert all(sum(a*x for a,x in zip(row,mean))<b for row,b in G)
    assert active_count == 12376
    assert feasible == set(V) | E
    print(f"Rank-two outer moment polytope: {active_count} active sets, {len(feasible)} vertices.")
    print("Catalogue: 6 diagonal edges, 3 full-mask loops, 3 Bell vertices, 6 extras.")



def check_examples():
    # Odds direction (1,a,b), a bracket for its common scale, and
    # exact decimal primal and dual candidates from an exploratory solver.
    # Neither the solver nor its tolerances are used in these checks.
    rows = [
        ("4/5","1/3","0.15586239","0.15586260",
         [0,0,0,0,0,0,0,0,1331322153,77256503,2194376546,6397044798],
         [4240277043,4016722116,1742996929,3838728927,1920990116,2144545049,3615174001]),
        ("3/5","1/5","0.18802517","0.18802538",
         [0,0,0,0,0,0,0,0,601174963,86151944,2134815985,7177857107],
         [4472714894,3808209443,1719072530,3707367870,1819913727,2484419555,3042863024]),
        ("19/20","3/50","0.16939193","0.16939214",
         [0,0,0,0,0,0,0,0,328523206,20782884,398983286,9251710625],
         [4185043427,4098454326,1716498784,3737692055,2077261277,2163848623,3651102536]),
        ("1/5","1/50","0.33002576","0.33002597",
         [0,0,0,0,0,0,0,0,0,59646927,903668437,9036684636],
         [5744786854,2702616047,1552595314,2702616087,1552595337,2702616116,1552595354]),
        ("2/5","19/50","0.18940658","0.18940679",
         [0,0,0,0,0,0,0,0,728210981,119204166,4446852007,4705732846],
         [4519763967,3733962503,1746270073,3729335968,1750896650,2536698623,2943534740]),
        ("23/25","87/100","0.11741743","0.11741764",
         [0,0,0,0,0,0,0,0,2934291714,80565393,3350854377,3634288517],
         [4076509429,4055313767,1868171959,4031514058,1891970554,1913166274,4010316404]),
    ]
    V,E = catalogue()
    for a,b,lo,hi,p,dual in rows:
        def terms(value):
            x = Q(value)
            y,z = x*Q(a),x*Q(b)
            return (x,y,x*y,z,x*z,y*z,x*y*z)
        assert min(p)>=0 and sum(p)>0 and min(dual)>0
        A=[sum(Q(w,sum(p))*v[j] for w,v in zip(p,V)) for j in range(7)]
        cap=max(sum(w*v for w,v in zip(dual,point)) for point in list(V)+list(E))
        assert cap*sum(x/u for x,u in zip(terms(lo),dual))<1
        scale=10**16
        def sqrt_below(q):
            w=q*scale**2
            return Q(isqrt(w.numerator//w.denominator),scale)
        assert sum(sqrt_below(x*y) for x,y in zip(terms(hi),A))>1
        print(f"Odds ray (1,{a},{b}): {lo} < scale < {hi} [primal and dual rational]")


if __name__ == "__main__":
    vertex_replay()
    check_examples()
