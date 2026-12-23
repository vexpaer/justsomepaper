"""Independent exact cross-class cubic count audit for a future reference-lag test.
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

    # B/C point-line classes are disjoint. Their cross-incidence is a bijection.
    for i,(BP,BL) in enumerate(planes):
        for j,(CP,CL) in enumerate(planes):
            if i!=j:
                assert all(len(A[x]&CL)==1 for x in BP)
                assert all(len(A[L]&BP)==1 for L in CL)
    U=set(range(n))
    checks=0
    max_scaled_error=0
    for _ in range(240):
        i,j=rng.sample(range(3),2)
        BP,BL=planes[i]; CP,CL=planes[j]
        D=q+s+1
        e,f=rng.randrange(2*s+1),rng.randrange(2*s+1)
        a=rng.randrange(min(e,2)+1); b=rng.randrange(min(f,2)+1)
        E=set(rng.sample(sorted(CP),a)+rng.sample(sorted(U-BP-CP),e-a))
        F=set(rng.sample(sorted(BL),b)+rng.sample(sorted(U-BL-CL),f-b))
        R0=BP-set(rng.sample(sorted(BP),s+e))
        S0=CL-set(rng.sample(sorted(CL),s+f))
        R=R0|E; S=S0|F
        assert len(R)==len(S)==q+1 and len(R-BP)==e and len(S-CL)==f
        assert len(E&CP)==a and len(F&BL)==b
        def cnt(X,Y): return sum(len(A[x]&Y) for x in X)
        m0, m1, m2, m3=cnt(R0,S0),cnt(E,S0),cnt(R0,F),cnt(E,F)
        raw=cnt(R,S)
        assert raw==m0+m1+m2+m3
        assert D-2*s-e-f<=m0<=D
        assert m1<=e+s*a and m2<=f+s*b
        assert m3*m3<=e*(m3+f*(f-1))
        r=isqrt(e); r+=int(r*r<e)
        assert m3<=e+f*r
        assert D-2*s-e-f<=raw<=D+2*e+f+s*(a+b)+f*r
        # exact centered numerator (normalization by s^3 may follow)
        assert n*raw-(q+1)**3==n*(raw-q-2)+1
        max_scaled_error=max(max_scaled_error,abs(n*(raw-q-2)+1))
        checks+=1
    print(f"s={s}: {checks} cross-class counts, exact incidence/Cauchy bounds PASS; max integer centered numerator {max_scaled_error}")
    return checks

if __name__=="__main__":
    checks=sum(fixture(s) for s in (3,5,7))
    print(f"{checks} finite exact cross-class checks PASS")
