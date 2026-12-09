"""Direct rational matrix-element audits; these are sanity checks, not the proof."""
if not __debug__:
    raise RuntimeError("Run with assertion checking enabled (no -O).")
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from verify_mixed_three import P,A,B,I,local,mul
S=tuple(product(range(2),repeat=3))
def action(p,s):
    r=[0]*3
    for i,j in enumerate(p): r[j]=s[i]
    return tuple(r)
def partial_elem(p,r,s,slot):
    xx,yy=list(r),list(s)
    xx[slot],yy[slot]=yy[slot],xx[slot]
    return tuple(xx)==action(p,tuple(yy))
def form(p,l,r,slot):
    return sum(a*b*partial_elem(p,x,y,slot) for x,a in l.items() for y,b in r.items())
for d in (3,4,7):
    z=Q(2,d-1); columns=[]
    for q in (1,-1):
        v=defaultdict(Q)
        for j in range(d):
            v[j,j,0]+=Q(1,d+q)
            v[j,0,j]+=Q(q,d+q)
        columns.append(v)
    for p,slot in product(P,(0,1)):
        kind=('A','B')[slot]
        cols=columns if slot==0 else [{action(A,s):t for s,t in c.items()} for c in columns]
        out=[[(1+z)*form(p,u,v,slot) for v in cols] for u in cols]
        assert out==local(z,kind,2,p),(d,p,slot)
        for k in (0,1):
            sgn=(-1)**k
            col={ (0,1,2):1, (0,2,1):sgn }
            if slot==1: col={action(A,s):t for s,t in col.items()}
            assert [[(1+z)*form(p,col,col,slot)/2]]==local(z,kind,k,p),(d,p,slot)
def element_G(r,s): return sum(Q(r==action(p,s),6) for p in P)
def element_Q(r,s): return Q(r==s,2)+Q(r==action(B,s),2)
for r,s in product(S,repeat=2):
    a,b=list(r),list(s)
    a[0],b[0]=1-b[0],1-a[0]
    aa,bb=tuple(a),tuple(b)
    observed=(-1)**(r[0]+s[0])*(element_G(aa,bb)-element_Q(aa,bb)/3)
    assert observed==element_Q(r,s)-element_G(r,s)
print('Direct matrix-entry audits pass for all local probes at d=3,4,7 and the logical spin-flip identity')
