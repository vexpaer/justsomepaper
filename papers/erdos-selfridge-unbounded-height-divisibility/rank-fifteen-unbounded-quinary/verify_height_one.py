from fractions import Fraction as F
from itertools import product
from math import prod,ceil,lcm
import json
from common import list_trees,make_alpha_tree_exact,make_support,make_caps_exact

def exact_loss(primes,h,mb,ub,b,theta,caps,a5,cut=64,K5=10):
    if a5 is None:
        r=[F(4,3),F(4,3)]
        if theta:r[b]=F(20,11)
        heights5=K5
        sums=[x/4 for x in r];tail=[x/20 for x in r]
        E_tail5=[x/(4*5**K5) for x in r]
    else:
        N=F(3*5**a5+1,4)
        r=[5**a5/N]*2
        if theta:r[b]=5**a5/(N-5**(a5-1))
        heights5=a5
        sums=[sum((x/5**e for e in range(1,a5+1)),F(0)) for x in r]
        tail=[x-y/5 for x,y in zip(sums,r)]
        E_tail5=[F(0)]*2
    base=F(0) if theta else mb[b]*r[b]/5
    base+=max(tail[j]*mb[j] for j in range(2))
    base+=sum(max(sums[j]*ub[j][d] for j in range(2)) for d in range(1,h))
    th=[[x/5**e for e in range(1,heights5+1)] for x in r]
    pts=sorted(set([F(0),F(1)]+th[0]+th[1]))
    counts={}
    for lo,hi in zip(pts,pts[1:]):
        z=(lo+hi)/2;k=tuple(1+sum(z<=q for q in ts) for ts in th);counts[k]=counts.get(k,F(0))+hi-lo
    assert sum(counts.values())==1
    tailsum=(h+1)*sum(mb[i]*E_tail5[i] for i in range(2))
    active=[]
    for j in range(2):
        levels=ub[j]+[F(0)]
        for d in range(1,h+1):
            length=levels[d-1]-levels[d]
            if length:active.append((j,d,length))
    achoices=list(product(range(2),repeat=h))
    maxu=[max(ub[0][d],ub[1][d]) for d in range(h)]
    tailsA=[sum(ub[v][d] for d,v in enumerate(A))-sum(maxu) for A in achoices]
    dist={1:F(1)}
    fullmean=F(1)
    total=base
    for p,c in zip(primes[2:],caps):
        sig=F(1,p-1);csig=c*sig;z0=1-c
        assert cut*csig>=c-1
        pm=1-sum(dist.values());mt=fullmean-sum(u*pr for u,pr in dist.items())
        assert pm>=0 and mt>=0
        lens_den=lcm(*(l.denominator for _,_,l in active))
        weights=[int(l*lens_den) for _,_,l in active]
        val_den=lcm(z0.denominator,csig.denominator)
        zint=int(z0*val_den);sint=int(csig*val_den)
        pden=lcm(*[(prob*pr).denominator for prob in counts.values() for pr in dist.values()])
        raw=[]
        for ks,prob in counts.items():
            kmin=min(ks)
            ts=sum(mb[j]*ks[j] for j in range(2))+sum((ks[j]-kmin)*sum(ub[j]) for j in range(2))+kmin*sum(maxu)
            for u,pr in dist.items():
                Us=[k*u for k in ks];umin=min(Us)
                raw.append((Us,umin,int(prob*pr*pden)))
        rows=[[sum(v==j for v in vec[:d]) for j,d,_ in active] for vec in achoices]
        vals=[]
        for A,jA,ar in zip(achoices,tailsA,rows):
            acc=0
            val=F(0)
            for ks,prob in counts.items():
                kmin=min(ks)
                ts=sum(mb[j]*ks[j] for j in range(2))+sum((ks[j]-kmin)*sum(ub[j]) for j in range(2))+kmin*sum(maxu)
                val+=prob*(z0*pm+csig*(ts*mt+jA*pm))
            for Us,umin,probint in raw:
                basev=[zint+sint*(Us[j]+(Us[j]-umin)*d+ar[i]) for i,(j,d,l) in enumerate(active)]
                step=sint*(umin-1)
                best=max(sum(w*max(0,a+step*b) for w,a,b in zip(weights,basev,row)) for row in rows)
                acc+=probint*best
            val+=F(acc,lens_den*val_den*pden)
            vals.append(val)
        total+=max(vals)+csig*fullmean*tailsum
        # all product states below cut, exact infinite count distribution
        nd={}
        for u,pr in dist.items():
            for e in range((cut-1)//u):
                q=(1-c/p) if e==0 else c*F(p-1,p**(e+1))
                v=u*(1+e)
                assert v<cut
                nd[v]=nd.get(v,F(0))+pr*q
        dist=nd
        fullmean*=1+csig
    return total


if __name__=='__main__':
    import hashlib
    specs=json.load(open("spec-all.json"))
    expected={(h,p0,l0,l1,b) for h,p0 in [(3,13),(4,11)] for _,l0,l1 in list_trees(h) for b in [0,1]}
    assert len(specs)==12 and {tuple(s[:5]) for s in specs}==expected
    for h,p0,l0,l1,b,m,caps in specs:
        p=make_support(15,p0); mb,ub=make_alpha_tree_exact(h,l0,l1,F(m)); caps=list(map(F,caps))
        assert len(caps)==13 and all(1<=c<=prime for c,prime in zip(caps,p[2:]))
        v=exact_loss(p,h,mb,ub,b,b,caps,1,cut=64,K5=10)
        assert v<1
        digest=hashlib.sha256(f"{v.numerator}/{v.denominator}".encode()).hexdigest()
        print(h,p0,l0,l1,b,'ceiling',ceil(v*10**9),'/1e9','PASS',digest,flush=True)
    print("ALL 12 HEIGHT-ONE EXACT MASKS PASS",flush=True)
