"""Independent determinant/basis replay of R350 certificate data."""
import ast, itertools as it
from pathlib import Path
E=set(range(8))
tree=ast.parse(Path('verify.py').read_text())
def data(name):
    f=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name)
    return {x.targets[0].id:ast.literal_eval(x.value) for x in f.body if isinstance(x,ast.Assign) and isinstance(x.targets[0],ast.Name) and x.targets[0].id in {'flacets','d_vec','entries'}}
def det(A):
    n=len(A)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*prod(A[i][p[i]] for i in range(n)) for p in it.permutations(range(n)))
def prod(xs):
    v=1
    for x in xs:v*=x
    return v
def bases(cols,r):
    return [set(C) for C in it.combinations(range(len(cols)),r) if det([[cols[j][i] for j in C] for i in range(r)])%3]
def rank(B,S):return max(len(b&S) for b in B)
def subsets(S):
    for k in range(len(S)+1):
        yield from map(set,it.combinations(sorted(S),k))
def connected(B,S,contract=set()):
    r=lambda X:rank(B,X|contract)-rank(B,contract)
    return all(r(A)+r(S-A)>r(S) for A in subsets(S) if A and A!=S)
ag=[(1,x,y) for x,y in it.product(range(3),repeat=2) if (x,y)!=(0,0)]
dy=list(zip([2,1,2,1,0,0,2,2],[1,2,0,1,2,0,0,2],[1,1,2,2,2,0,0,0],[0,0,0,0,0,1,1,1]))
p8=list(zip([1,0,0,0,0,1,1,2],[0,1,0,0,1,0,1,1],[0,0,1,0,1,1,0,1],[0,0,0,1,2,1,1,0]))
BA,BD,BP=bases(ag,3),bases(dy,4),bases(p8,4)
all4=list(map(set,it.combinations(range(8),4))); CH=[b for b in all4 if b not in BP]
pair=[(a,b) for a,b in it.combinations(CH,2) if not a&b]
assert len(CH)==10 and len(pair)==1
H=[a for a in CH if a not in pair[0]]
D=data('check_3_p8eq_and_p8_6'); H6=list(map(set,D['flacets']))
assert all(a in H for a in H6)
BPe=[b for b in all4 if b not in H]; BP6=[b for b in all4 if b not in H6]
# Direct Delta-Y inverse: add pairwise differences of three new columns to the five old columns.
tri=[tuple((dy[i][k]-dy[j][k])%3 for k in range(3)) for i,j in it.combinations([5,6,7],2)]
old=[c[:3] for c in dy[:5]]+tri
perm=(0,1,2,3,4,5,7,6)
assert {frozenset(perm[i] for i in B) for B in bases(old,3)}==set(map(frozenset,BA))
certificate_count=0
for func,B in [('check_1_ag23e',BA),('check_2_m_dy',BD),('check_3_p8eq_and_p8_6',BPe),('check_3_p8eq_and_p8_6',BP6)]:
    d=data(func);ls=list(map(set,d['flacets']));entries=d['entries'];r=len(B[0]);assert connected(B,E)
    assert sum(c for c,_,_ in entries)==sum(d['d_vec'])
    for L in ls:
        assert rank(B,L)==r-1 and connected(B,L) and connected(B,E-L,L)
        assert all(rank(B,L|{x})==r for x in E-L)
    def test(cell,terms):return any(set(t)<=cell for t in terms)
    for cell in subsets(set(range(6))):
        assert sum(c for c,t,_ in entries if test(cell,t))==sum(d['d_vec'][i] for i in cell)
        certificate_count+=1
    total=0
    for c,t,expected in entries:
        out={x for x in E if not test({i for i,L in enumerate(ls) if x not in L},t)}
        assert 0<len(out)<8 and r-rank(B,out)-1==expected
        total+=c*expected
    assert total==-1
# All actual upper sets of the 8-point ambient poset, including empty/full ground intersections.
ground=set(range(6));line={0,1,2};F=[line]+[{s} for s in ground]
masks=[sum(1<<i for i,L in enumerate(F) if p not in L) for p in ground]+[126,127]
weights=[1]*6+[-1,-3]
P=[set(b) for b in it.combinations(range(6),3) if set(b)!=line]
cnt=0
for W in subsets(set(range(8))):
    if not W or len(W)==8 or any(masks[i]&masks[j]==masks[i] and j not in W for i in W for j in range(8)):continue
    assert sum(weights[i] for i in W)<=2-rank(P,ground-W)
    cnt+=1
for i,L in enumerate(F):
    W={j for j,m in enumerate(masks) if (m>>i)&1}
    assert W&ground==ground-L and sum(weights[j] for j in W)==2-rank(P,L)
print('PASS independent:',certificate_count,'Boolean identities; four actual base sets',list(map(len,[BA,BD,BPe,BP6])),'; Delta-Y inverse 3 columns; P6',cnt,'ambient proper upsets.')
