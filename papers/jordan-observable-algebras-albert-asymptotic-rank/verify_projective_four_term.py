"""Exact finite-field replay of the four-power dual via the two low-flag diagonal entries in one perfect matching."""
from collections import deque

def fixture(p):
    q = p*p
    nr = next(a for a in range(2,p) if all(a != x*x % p for x in range(p)))
    add = [[(a%p+b%p)%p + p*((a//p+b//p)%p) for b in range(q)] for a in range(q)]
    mul = [[(a%p*(b%p)+nr*(a//p)*(b//p))%p + p*((a%p*(b//p)+(a//p)*(b%p))%p)
            for b in range(q)] for a in range(q)]
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    inv = [0]+[row.index(1) for row in mul[1:]]
    def norm(v):
        a = inv[next(a for a in v if a)]
        return tuple(mul[a][b] for b in v)
    vv = [(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    idx = {v:i for i,v in enumerate(vv)}
    n = len(vv)
    def incident(l):
        i = next(i for i in range(3) if l[i])
        j,k = [j for j in range(3) if j != i]
        for u,v in [(1,t) for t in range(q)]+[(0,1)]:
            w = [0]*3
            w[j],w[k] = u,v
            w[i] = neg[mul[inv[l[i]]][add[mul[l[j]][u]][mul[l[k]][v]]]]
            yield idx[norm(w)]
    adj = [list(incident(v)) for v in vv]
    baer = {i for i,v in enumerate(vv) if max(v)<p}
    from random import Random
    rng = Random(p)
    def dot(x,y):
        return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]]
                        [neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):
        return idx[norm(tuple(dot(row,v) for row in zip(*cols)))]
    planes=[(baer,baer)]
    PP=set(baer); LL=set(baer)
    for attempt in range(20000):
        cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
        dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
        if not dot(cols[0],dual[0]): continue
        Bp={image(cols,vv[k]) for k in baer}
        if Bp & PP: continue
        Bl={image(dual,vv[k]) for k in baer}
        if Bl & LL: continue
        assert len(Bp)==len(Bl)==q+p+1
        planes.append((Bp,Bl)); PP.update(Bp); LL.update(Bl)
        if len(planes)==6: break
    assert len(planes)==6, (p,len(planes))
    A=[set(z) for z in adj]
    def meet(x,y): return next(iter(A[x]&A[y]))
    cert={}; flags=[]
    for t in range(3):
        L=next(j for j in range(n) if j not in LL and j not in cert.values())
        x=next(i for i in adj[L] if i not in PP and i not in cert)
        Li=next(j for j in adj[x] if j not in LL and j!=L and j not in cert.values())
        Bp,Bl=planes[2*t+1]
        b=next(iter(A[Li]&Bp))
        y=next(i for i in adj[L] if i not in PP and i!=x and i not in cert
               and b not in A[next(iter(A[i]&Bl))])
        assert Li not in A[y]
        cert[x]=Li;cert[y]=L;flags.append((x,Li,y,L))
    req=[]; extras={}
    for t,(u,R,v,S) in enumerate(flags):
        for side,(x,Y) in enumerate(((u,S),(v,R))):
            Bp,Bl=planes[2*t+side]
            Lx=next(iter(A[x]&Bl)); b=next(iter(A[Y]&Bp))
            assert b not in A[Lx]
            h=[(next(iter(A[L]&Bp)),L) for L in adj[x] if L!=Lx]
            if (t,side) in ((0,0),(1,1)):
                h += [(j,next(iter(A[j]&Bl))) for j in adj[Y] if j!=b]
            else:
                z=meet(Lx,Y)
                assert z not in Bp
                c,d=sorted(A[Lx]&Bp)[:2]
                extras[c]=Lx; extras[d]=Lx
                h.append((z,Lx))
                # b may be skipped; it is only one exception.
                for j in adj[Y]:
                    if j in (b,z): continue
                    line=meet(c,j)
                    if line in Bl: line=meet(d,j)
                    assert line not in Bl
                    h.append((j,line))
                assert len({i for i,_ in h})==len(h)
                assert len({j for _,j in h})==len(h)
            req.append(h)
    used=set(cert.values())
    for c,Lx in extras.items():
        line=next(j for j in adj[c] if j!=Lx and j not in used)
        cert[c]=line;used.add(line)
    for pairs in req:
        for v,l in pairs:
            if v not in cert and l not in used:
                assert v in A[l]
                cert[v]=l;used.add(l)
    forbid=set()
    for x,Li,y,L in flags:
        forbid.update((meet(Li,g),g) for g in adj[y])
    left=set(range(n))-cert.keys();right=set(range(n))-used
    assert len(left)==len(right)
    nbr={x:[z for z in adj[x] if z in right and (x,z) not in forbid] for x in left}
    dr=[0]*n
    for neighbors in nbr.values():
        for j in neighbors:dr[j]+=1
    assert min(map(len,nbr.values()))>=q-6*p-40
    assert min(dr[j] for j in right)>=q-6*p-40
    m,r={},{}
    for x in left:
        todo=deque([x]);seen={x};parent={}
        while todo:
            u=todo.popleft()
            for j in nbr[u]:
                if j not in parent:
                    parent[j]=u
                    if j not in r:
                        break
                    if r[j] not in seen:
                        seen.add(r[j]);todo.append(r[j])
            else:
                continue
            if j not in r:
                break
        else:
            raise AssertionError("No completion")
        while True:
            u=parent[j];old=m.get(u);m[u]=j;r[j]=u
            if old is None:break
            j=old
    cert.update(m)
    assert len(cert)==len(set(cert.values()))==n
    def count(x,L):
        X={t for t,l in cert.items() if l in A[x]}
        Y={cert[t] for t in A[L]}
        return sum(len(X&A[l]) for l in Y)
    for i,(x,Li,y,L) in enumerate(flags):
        pair=count(x,L),count(y,Li)
        steps=sum(cert[t] in A[x] for t in A[L]),sum(cert[t] in A[y] for t in A[Li])
        for j,c in enumerate(pair):
            if (i,j) in ((0,0),(1,1)):
                assert 4*c >= 3*p**3
            else:
                assert c <= 4*p
        assert steps[0]==2 and steps[1]<=40
        print(f"s={p} flag={i} raw cubic={pair} raw quadratic={steps} n={n}",flush=True)
    u,R,v,S=flags[2]
    low_diag=(count(u,R),count(v,S))
    assert max(low_diag)<=4*q
    print(f"s={p} low flag raw cubic diagonals={low_diag}",flush=True)
    return True

def verify_dual():
    from fractions import Fraction as F
    for k in range(1001,1400):
        a=F(k,1000); b=F(1); c=a*a-1
        lam=1/(a*(1-c)); t=lam*c
        assert 0<c<1 and lam*b==a+t*c and lam*a==b+t*a and lam*c==t*b
        assert lam*lam-lam-t*t==lam*(a-1)>0
        B=[[-c,0,1,t],[0,1,t,0],[1,t,0,0],[t,0,0,0]]
        y=(0,b,a,c); z=(b,a,c,0)
        def mat(v):
            return tuple(sum(x*u for x,u in zip(row,v)) for row in B)
        assert mat(y)==tuple(lam*u for u in z)
        assert mat(z)==tuple(lam*u for u in y)
        N=b*b+a*a+c*c
        M=(2*b*c+a*a)/N
        assert lam==2*a*b/N+t*M

        # Orthogonal two-channel copies classify exact equality.
        # Work at squared norm N to retain rational coordinates.
        u=tuple(zip(z[::-1],y[::-1]))
        v=tuple(zip(y,z))
        def lag(u,v,r):
            return sum(sum(x*y for x,y in zip(u[i],v[j]))
                       for i in range(4) for j in range(4) if i-j==r)
        assert (lag(u,v,3),lag(u,v,-3))==(0,0)
        assert lag(u,v,0)==2*N*M and lag(u,v,1)==4*a*b
        for r in range(-3,4):
            assert lag(u,v,r)==2*lag(tuple((x,) for x in z[::-1]),
                                      tuple((x,) for x in y),r)
        # A small overlap between the two coefficient directions
        # is exactly reflected in both opposite endpoint products.
        eta=F(1,k)
        un=tuple((x+eta*w,w) for x,w in u)
        vn=tuple((x+eta*w,w) for x,w in v)
        assert lag(un,vn,3)==b*b*eta
        assert lag(un,vn,-3)==c*c*eta

        # Check the exact chart Jacobian, using norm N before
        # normalizing both columns (the common factor divides out).
        x=z[::-1]; e0=(F(1),F(0),F(0),F(0)); zero=(F(0),)*4
        tangent=tuple(v-M*w for v,w in zip(y,x))
        assert sum(v*w for v,w in zip(x,tangent))==0
        def one(v): return tuple((x,) for x in v)
        def dlag(dx,dy,r): return (lag(one(dx),one(y),r)+lag(one(x),one(dy),r))/N
        jac=[[dlag(dx,dy,r) for dx,dy in ((e0,zero),(zero,e0),(tangent,zero))]
             for r in (-3,3,0)]
        assert jac==[[c/N,0,0],[0,b/N,0],[0,0,1-M*M]]
        assert c>0 and b>0 and 1-M*M>0
        # Mixed-column Gram weight is exactly the quotient of
        # the added squared norm by the mixed squared norm.
        tau=F(1,k); n=k*k+k+1
        D=1+F(1,k); P=1-F(1,n); G=(1-tau)*D+tau*P
        rho=tau*P/G
        assert ((1-tau)*D*M+tau*P)/G==(1-rho)*M+rho
        eps=F(1,k); ff=2*a*b*eps/N
        assert ((1-tau)*D*ff-tau/n)/G==(1-rho)*ff-rho/(n-1)


    print("399 exact rational dual fixtures passed")

if __name__ == "__main__":
    verify_dual()
    for p in (7,11):
        assert fixture(p)
    for s in range(30,2001):
        q=s*s; n=q*q+q+1; d=q-6*s-40
        assert 2*d*d>2*q+n-1
    print("1971 exact Hall margins passed")
