from fractions import Fraction as F
from itertools import product
from math import prod

def moments(ds,s,t):
    return prod(1+s[i]*ds[i] for i in t)

def linear_certificate(ds,m,q,z):
    ss=list(product((-1,1), repeat=len(ds)))
    subsets=[tuple(i for i,x in enumerate(b) if x) for b in product((0,1), repeat=len(ds))]
    rows=[(c,t) for c in (m+1,1-m) for t in subsets]
    cols=[(v,s) for v in (True,False) for s in ss]
    mat=[[moments(ds,s,t)*(c if v else 1) for v,s in cols] for c,t in rows]
    w=[prod(d+s[i] for i,d in enumerate(ds)) for v,s in cols]
    b=[sum(a*v for a,v in zip(row,q)) for row in mat]
    residual=[a-sum(x*y for x,y in zip(z,col)) for a,col in zip(w,zip(*mat))]
    assert all(v>=0 for v in q+z+b+residual)
    assert q[0]==1 and all(x*y==0 for x,y in zip(b,z))
    assert all(x*y==0 for x,y in zip(q[1:],residual[1:]))
    assert sum(x*y for x,y in zip(w,q))==residual[0]
    return F(w[0],residual[0])

def padded_core(ds,m):
    ss=list(product((-1,1), repeat=len(ds)))
    D=prod(ds)
    assert m>=D
    q=[F(i==0) for i in range(len(ss))]
    q += [F(m,D)*prod(d-1 for d,a in zip(ds,s) if a==1) - int(i==0) for i,s in enumerate(ss)]
    z=[]
    for positive in (True,False):
        for b in product((0,1), repeat=len(ds)):
            selected=sum(b)
            z.append(prod(F(1,d) if bit else d-F(1,d) for d,bit in zip(ds,b)) if positive==bool(selected%2) else F(0))
    result=linear_certificate(ds,m,q,z)
    assert result==F(1,m)*prod(F(d,d+2) for d in ds)
    return result

assert padded_core((3,3),16)==F(9,400)
assert padded_core((3,3),9)==F(1,25)
assert padded_core((3,7,11),231)==F(1,585)
assert padded_core((3,7,11),1024)==F(231,599040)
assert padded_core((),64)==F(1,64)

edge_off=[F(19208,15523),F(1458,1331),F(1024,801),F(15625,10854),F(23328,14825),F(48,41),F(400,317),F(300,269),F(96,83)]
def parity(ds): return 1/(1+prod(1+F(2,d) for d in ds))
edge_off += [24*parity((4,3,2,2,2)),24*parity((3,3,3,2,2))]
assert min(edge_off)>F(27,25)
x=F(1,3)
small=8/((1-x)**3*(1+(1+2*x)**6))
large=8/((1-x)*(1+F(9,7)**4*(1+2*x)**2))
assert small==F(19683,16354) and large==F(14406,10313)
assert min(small,large)>F(27,25)
assert padded_core((3,3),16)*48==F(27,25)
print('Exact: six-factor gap, arbitrary padded-core witness and off-edge bounds; no basis search.')

def chamber(ds,m,extend=False):
    D=prod(ds);n=len(ds);delta=F(D,m)-1
    assert 0<=delta and ds and min(ds)>=3
    ss=list(product((-1,1),repeat=n));bs=list(product((0,1),repeat=n))
    v_cost=prod(d-2 for d in ds)
    even=tuple(range(n)) if not n%2 else tuple(i for i in range(n) if i!=min(range(n),key=lambda i:ds[i]))
    t_cost=2**n*prod(d-1 for i,d in enumerate(ds) if i not in even)
    C=min(v_cost,t_cost)
    def coef(b):return prod(F(1,d) if bit else d-F(1,d) for d,bit in zip(ds,b))
    def inverse(s,b):
        return prod(F(a,2*d) for d,a in zip(ds,[(sg if bit else d-sg) for sg,d,bit in zip(s,ds,b)]))
    def mirror(s,s0):
        return prod(F(-1 if a==b==1 else 1 if a==b else d+b,d) for d,a,b in zip(ds,s,s0))
    V=[F(i==0) for i in range(len(ss))]
    r={b:F(0) for b in bs}
    if v_cost<=t_cost:
        V[-1]=delta/prod(d+1 for d in ds)
        if extend:
            sign_condition=min(prod(d-1 if bit else d+1 for d,bit in zip(ds,b)) for b in bs if sum(b)%2)
            per_site=min(d*d-1 for d in ds) if n>1 else 10**100
            assert delta<=min(sign_condition,per_site)
            assert delta*(delta+2*(n%2))<=prod(d*d-1 for d in ds)
    else:
        b=tuple(int(i in even) for i in range(n))
        r[b]=(1-F(m,D))/inverse(ss[0],b)
        if extend: assert delta<=min(ds[i]-1 for i in even)
    U=[m*sum(mirror(s,s0)*v for s0,v in zip(ss,V))-V[i]+sum(inverse(s,b)*t for b,t in r.items()) for i,s in enumerate(ss)]
    z=[]
    for positive in (True,False):
        for b in bs:
            a=coef(b)-C*inverse(ss[0],b)
            assert a>=0
            coefficient=a if positive==bool(sum(b)%2) else 0
            z.append(coefficient)
    result=linear_certificate(ds,m,V+U,z)
    w0=prod(d-1 for d in ds)
    assert result==F(w0)/(m*prod((d-1)*(1+F(2,d)) for d in ds)+(1-F(m,D))*C)
    return result

# Stand-alone all-sector certificates, exercising each branch and parity.
from itertools import combinations_with_replacement
count=0
for n in range(1,6):
    for ds in combinations_with_replacement((3,4,5,7),n):
        D=prod(ds)
        for m in ((D+1)//2, (3*D+3)//4, D):
            chamber(ds,m)
            count+=1
assert chamber((3,3),8,True)==F(4,89)
assert chamber((3,3),1,True)==F(1,3)
assert chamber((4,4),1,True)==F(3,8)
assert chamber((5,5),5,True)==F(1,10)
print(f'Exact: {count} primal/dual pairs across both new all-core branches.')

def verify_mixed_threshold(ds,ps):
    ws=[]; xs=[]; ratios=[]
    for d,p in zip(ds,ps):
        if p<=F(1,2):
            x,y=p,1-p
            k=F(0)
        elif p<=F(d+2,2*d):
            x=y=F(1,2)
            k=1-2*p
        else:
            x,y=F(d,d+2)*p,F(d,d-2)*(1-p)
            k=F(-2,d)
        assert all(r>0 for r in (1-k,1+k))
        assert abs(1+d*k)<=1
        special=(y-x)/d
        ordinary=x/F(d*(d-1))+y/F(d*(d+1))
        assert abs(special)+(d*d-1)*ordinary==1
        assert x*(1-k)==p and y*(1+k)==1-p
        assert 0<x+y<=1
        sx,sy=2*x/F(d*(d-1)),2*y/F(d*(d+1))
        tau=2*max(F(0),-special)/d
        assert sx-tau>=0 and sy+tau>=0
        assert sx==0 or sx-tau>0
        beta=d*x/(x+(d-1)*y) if x>y else F(1)
        local=[a/b for a,b in [(sx,sx-tau),(sy,sy+tau)] if b>0]
        assert max(local)==beta
        ws.append((1-k,1+k))
        xs.append((x,y))
        ratios.append(local)
    assert sum(prod(ws[i][j]*xs[i][j] for i,j in enumerate(s)) for s in product((0,1),repeat=len(ds)))==1
    return max(prod(v) for v in product(*ratios))

assert verify_mixed_threshold((3,5,7,9),(F(0),F(1,2),F(9,14),F(1)))==9
assert verify_mixed_threshold((3,5,7),(F(7,8),F(8,9),F(2,3)))==F(11025,3536)
assert verify_mixed_threshold((3,3),(F(1),F(1)))==9
print('Exact: mixed sector sign witnesses and sharp Bell rank tests.')
