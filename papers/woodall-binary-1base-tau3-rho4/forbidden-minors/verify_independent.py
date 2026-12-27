"""Independent rank-by-bases and Boolean-identity replay. No numerical solvers."""
from pathlib import Path
from itertools import combinations, product
from ast import parse, literal_eval, walk, Assign, Name
s=Path(__file__).with_name('verify_r349_woodall_excluded_minors_O7_F7_V8_P8.py')
tree=parse(s.read_text())
def val(name):
    return next(literal_eval(node.value) for node in walk(tree) if isinstance(node,Assign) and any(isinstance(t,Name) and t.id==name for t in node.targets))
def combs(n,r):return [frozenset(c) for c in combinations(range(n),r)]
def check(n,r,ch,weights,W):
    H=ch[:len(weights)]
    Bs=[B for B in combs(n,r) if B not in ch]
    def rank(X):return max(len(B&X) for B in Bs)
    def connected(S,rk):
        k=rk(S)
        return all(rk(frozenset(a))+rk(S-set(a))>k for i in range(1,len(S)) for a in combinations(S,i))
    E=frozenset(range(n))
    assert connected(E,rank)
    for X in H:
        assert rank(X)==r-1 and all(rank(X|{e})==r for e in E-X)
        assert connected(X,rank)
        assert connected(E-X,lambda Y: rank(X|Y)-rank(X))
    assert sum(weights)==sum(c for c,_ in W)
    def f(X,terms): return any(set(t)<=X for t in terms)
    for bits in product((0,1),repeat=len(H)):
        X={i for i,b in enumerate(bits) if b}
        assert sum(c*f(X,t) for c,t in W)==sum(weights[i] for i in X)
    rank_sum=0
    for c,t in W:
        out=frozenset(e for e in E if not f({i for i,X in enumerate(H) if e not in X},t))
        assert 0<len(out)<n
        rank_sum+=c*(r-1-rank(out))
    assert rank_sum==-1
L=[frozenset(x) for x in [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]]
W=[(1,ts) for _,ts in val('W_defs')]
for k in (5,6,7):check(7,3,L[:k],[1]*5,W)
V=[frozenset(x) for x in [(0,1,2,3),(0,1,4,5),(2,3,4,5),(2,3,6,7),(4,5,6,7)]]
check(8,4,V,[3,2,3,3,2],val('V8_W'))
A=val('A_P8')
# Test column dependence via direct exhaustive nonzero coefficient vectors.
def indep(C):
    C=tuple(C)
    return all(any(sum(A[i][j]*c for j,c in zip(C,coeff))%3 for i in range(4)) for coeff in product(range(3),repeat=len(C)) if any(coeff))
assert all(indep(C) for C in combs(8,3))
ch=[C for C in combs(8,4) if not indep(C)]
assert len(ch)==10
assert ch[:6]==[frozenset(x) for x in [(0,1,2,7),(0,1,3,6),(0,2,3,5),(0,3,4,7),(0,4,5,6),(1,2,3,4)]]
check(8,4,ch,[7,6,5,5,5,5],val('P8_W'))
# Every circuit-hyperplane listed for the ground set of a deletion/contraction
# must be a line in the rank-3 contraction, using self-duality for deletions.
for e in range(8):
    lines=[C-{e} for C in ch if e in C]
    assert sorted(sum(i in L for L in lines) for i in range(8) if i!=e)==[2]*6+[3]
print('PASS: 192 independent Boolean cells and rank/flacet checks by bases; direct GF(3) coefficient enumeration and contraction degrees')
