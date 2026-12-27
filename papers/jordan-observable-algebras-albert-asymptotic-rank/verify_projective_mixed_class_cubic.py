"""Independent exact mixed/ordinary cubic count audit for reference-lag control.
Finite checks support the combinatorial identity and bound, not a 20-power theorem.
Only Python integers/sets are used; projective planes have odd-prime square order.
"""
from random import Random
from math import isqrt

def fixture(s):
    q=s*s
    nr=next(a for a in range(2,s) if all(a!=x*x%s for x in range(s)))
    add=[[(a%s+b%s)%s+s*((a//s+b//s)%s) for b in range(q)] for a in range(q)]
    mul=[[(a%s*(b%s)+nr*(a//s)*(b//s))%s
          +s*((a%s*(b//s)+(a//s)*(b%s))%s) for b in range(q)] for a in range(q)]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    inv=[0]+[row.index(1) for row in mul[1:]]
    def norm(v):
        a=inv[next(a for a in v if a)]
        return tuple(mul[a][b] for b in v)
    vv=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    ix={v:i for i,v in enumerate(vv)}
    n=len(vv)
    def incident(v):
        i=next(i for i in range(3) if v[i])
        j,k=[j for j in range(3) if j!=i]
        for u,w in [(1,t) for t in range(q)]+[(0,1)]:
            t=[0]*3
            t[j],t[k]=u,w
            t[i]=neg[mul[inv[v[i]]][add[mul[v[j]][u]][mul[v[k]][w]]]]
            yield ix[norm(t)]
    A=[set(incident(v)) for v in vv]
    rng=Random(101+s)
    def dot(x,y):
        return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]]
                        [neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):
        return ix[norm(tuple(dot(row,v) for row in zip(*cols)))]
    # Disjoint Baer images, one for each oriented odd-lag probe.
    odd_count=3
    # A Singer subgroup orbit partitions the full point and dual line sets
    # into Baer subplanes; use actual disjoint classes instead of random
    # disjoint subplane rejection (impractical for ten finite probes).
    def orbit(cols,start):
        v=start; seen=set(); out=[]
        for _ in range(n):
            if v in seen:break
            seen.add(v);out.append(v);v=image(cols,vv[v])
        return out
    for trial in range(100):
        cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
        dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
        if not dot(cols[0],dual[0]):continue
        po=orbit(cols,0)
        if len(po)==n:break
    else:raise AssertionError("no Singer cycle")
    step=q-s+1
    base_line=next(iter(A[po[0]]&A[po[step]]))
    lo=orbit(dual,base_line);assert len(lo)==n
    planes=[(set(po[i::step]),set(lo[i::step])) for i in range(odd_count)]
    PP=set.union(*(p for p,l in planes));LL=set.union(*(l for p,l in planes))
    assert len(PP)==len(LL)==odd_count*(q+s+1)
    for Ps,Ls in planes:
        assert all(len(A[p]&Ls)==s+1 for p in Ps)
        assert all(len(A[l]&Ps)==s+1 for l in Ls)
        assert all(len(A[p]&Ls)==1 for p in set(range(n))-Ps)
        assert all(len(A[l]&Ps)==1 for l in set(range(n))-Ls)


    U=set(range(n));D=q+s+1;checks=0
    def cnt(R,S):return sum(len(A[a]&S) for a in R)
    for mode in ('ordinary/ordinary','ordinary/Baer','Baer/ordinary'):
        for _ in range(240):
            e=rng.randrange(2*s+1);f=rng.randrange(2*s+1)
            if mode=='ordinary/ordinary':
                L=rng.randrange(n);c=rng.choice(sorted(U-A[L]));RR=A[L];CC=A[c]
                E=set(rng.sample(sorted(U-RR-{c}),e));F=set(rng.sample(sorted(U-CC-{L}),f))
                a=b=0;low=q+1-e-f;baseline=q+1
            elif mode=='ordinary/Baer':
                BP,BL=rng.choice(planes);L=rng.choice(sorted(U-BL));RR=A[L];CC=BL
                a=rng.randrange(min(e,2)+1);b=0
                E=set(rng.sample(sorted(BP-RR),a)+rng.sample(sorted(U-RR-BP),e-a));F=set(rng.sample(sorted(U-CC-{L}),f))
                low=D-2*s-e-f;baseline=D
            else:
                BP,BL=rng.choice(planes);c=rng.choice(sorted(U-BP));RR=BP;CC=A[c]
                a=0;b=rng.randrange(min(f,2)+1)
                E=set(rng.sample(sorted(U-RR-{c}),e));F=set(rng.sample(sorted(BL-CC),b)+rng.sample(sorted(U-CC-BL),f-b))
                low=D-2*s-e-f;baseline=D
            R0=RR-set(rng.sample(sorted(RR),len(RR)-(q+1-e)));S0=CC-set(rng.sample(sorted(CC),len(CC)-(q+1-f)))
            R=R0|E;S=S0|F;assert len(R)==len(S)==q+1
            assert cnt(RR,CC)==baseline
            m=cnt(E,F);assert m*m<=e*(m+f*(f-1));rt=isqrt(e)+int(isqrt(e)**2<e)
            assert cnt(E,S0)<=e+s*a and cnt(R0,F)<=f+s*b
            raw=cnt(R,S)
            assert low<=raw<=baseline+2*e+f+s*(a+b)+f*rt,(mode,s,raw,low)
            assert n*raw-(q+1)**3==n*(raw-q-2)+1
            checks+=1
    print(f's={s}: {checks} exact mixed/ordinary counts PASS')
    return checks
if __name__=='__main__':
    print(sum(fixture(s) for s in (3,5,7)), 'mixed and ordinary cases PASS')
