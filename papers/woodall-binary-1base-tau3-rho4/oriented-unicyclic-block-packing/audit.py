from verify import GeneralUnicyclicOfBlocks, find_all_minimal_dicuts
import random, traceback
rng=random.Random(881366)
n=0
for trial in range(25000):
    k=rng.randint(1,3); B=2*k
    ss=list(range(k)); ts=list(range(k,2*k))
    ep=[];op=[]
    for i in range(k):
        l1=rng.randint(1,5); l2=rng.randint(1,5)
        if k==1 and l1==l2==1:l2=2
        ep.append([ss[i],*range(B,B+l1-1),ts[(i-1)%k]]);B+=l1-1
        op.append([ss[i],*range(B,B+l2-1),ts[i]]);B+=l2-1
    ta=[]
    for i in range(2*k):
      nodes=[i]
      for _ in range(rng.randint(0,3)):
        j=rng.choice(nodes)
        edge=(B,j) if (j==i and i<k) or (j!=i and rng.randrange(2)) else (j,B)
        ta.append(edge);nodes.append(B);B+=1
    bs=[rng.randint(1,3) for _ in range(B)]
    G=GeneralUnicyclicOfBlocks(bs,ep,op,ta)
    w=[rng.randint(0,5) if trial%3==0 else rng.randint(1,5) for _ in G.arcs]
    try:
        tau,WE,WO=G.tau_formula(w)
        if tau<2:continue
        if G.V<=14:
            dcs=find_all_minimal_dicuts(G.V,G.arcs)
            assert min(sum(w[i] for i in dc) for _,dc in dcs)==tau,'formula'
        ds=G.pack_all_dijoins(w,tau)
        assert len(ds)==tau
        assert all(sum(d[i] for d in ds)==w[i] for i in range(G.m))
        for d in ds: assert G.tau_formula(d)[0]>=1,'packing bad'
        n+=1
    except Exception:
        print('FAIL',trial,n,repr(bs),repr(ep),repr(op),repr(ta),repr(w),tau,WE,WO,flush=True);traceback.print_exc();break
else: print('PASS',n)
# H1 alone fails; no c profile of sum 2 gives augmented minimum 2.
def exact_tau(n,arcs):
    vals=[]
    for mask in range(1,(1<<n)-1):
        if any(not(mask>>a&1) and mask>>b&1 for a,b,w in arcs):continue
        cut=[w for a,b,w in arcs if mask>>a&1 and not(mask>>b&1)]
        if cut:vals.append(sum(cut))
    return min(vals)
assert exact_tau(5,[(0,2,2),(1,3,2),(2,4,2),(3,4,2)])==2
for c in range(3):
    assert exact_tau(5,[(0,2,2),(1,3,2),(2,4,c),(3,4,2-c)])==min(c,2-c)
print('H1-only exact counterexample: all 3 dummy profiles fail')
