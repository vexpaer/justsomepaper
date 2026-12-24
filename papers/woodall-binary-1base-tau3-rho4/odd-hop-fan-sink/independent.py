"""Independent dicut and weight replay for R370; no reliance on its cut formula for verification."""
import random,itertools
from r370 import ThetaFanOdd, pack_dijoins_full, exhaustive_hoffman_audit, split_theta_fan_odd
rng=random.Random(37020261224)
def allcuts(D):
    for mask in range(1,(1<<D.n)-1):
        cross=[]
        for j,(u,v) in enumerate(D.arcs):
            if ((mask>>v)&1) and not ((mask>>u)&1): break
            if ((mask>>u)&1) and not ((mask>>v)&1): cross.append(j)
        else:
            if cross: yield cross
def audit(D,w):
    cuts=list(allcuts(D))
    tau=min(sum(w[j] for j in C) for C in cuts)
    assert D.compute_tau_formula(w)[0]==tau
    if tau:
        packing=pack_dijoins_full(D,w,rng)
        assert len(packing)==tau
        alloc=[0]*len(w)
        for J in packing:
            J=set(J)
            for C in cuts: assert J.intersection(C)
            for j in J: alloc[j]+=1
        assert all(a<=b for a,b in zip(alloc,w))
    return len(cuts),tau
D=ThetaFanOdd(k=2,spine_L=[1],branch_T_sizes=[[1],[2]])
w=[1,0,1,3,3,5,2,2,2,2,0,2]
assert audit(D,w)[1]==4
c=0
# All valid p/q budgets on the actual original 8-vertex witness, all nonempty compressed Hoffman cuts.
for p in range(1,4):
    q=4-p
    for pp in itertools.product(range(p+1),repeat=3):
        if sum(pp)!=p: continue
        for qq in itertools.product(range(q+1),repeat=3):
            if sum(qq)!=q or any(a+b>u for a,b,u in zip(pp,qq,[1,1,2])):continue
            assert exhaustive_hoffman_audit(D,w,p,q,pp,qq)[0]>=0;c+=1
print("Actual 8-vertex/12-arc Witness C all valid splits:",c)
# Exhaust all binary/ternary weights on a 5-hop cycle + direct spine.
D=ThetaFanOdd(k=1,spine_L=[1],branch_T_sizes=[[1,1]])
total=nonzero=0
for w in itertools.product(range(3),repeat=len(D.arcs)):
    cuts,tau=audit(D,list(w));total+=cuts;nonzero+=tau>0
print("5-hop ternary weights:",3**len(D.arcs), "dicut audits",total,"positive minima",nonzero)
# Distinct mixed random instances, including zero structural arcs and parallel spines.
cases=total=packed=0
while cases<400:
    D=ThetaFanOdd(k=rng.randint(1,3),spine_L=[rng.randint(1,3) for _ in range(rng.randint(1,3))],branch_T_sizes=[[rng.randint(1,2) for _ in range(rng.randint(1,3))] for _ in range(rng.randint(0,2))])
    if D.n>14:continue
    w=[rng.randint(0,5) for _ in D.arcs]
    z,tau=audit(D,w);total+=z;packed+=tau;cases+=1
print("Independent fresh mixed cases",cases,"dicuts",total,"dijoins",packed,"PASS")
