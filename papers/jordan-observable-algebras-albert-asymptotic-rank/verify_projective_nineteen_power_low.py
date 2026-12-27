"""Low-cubic extended nine-class-chain and protected Singer repair fixtures and exact replay of bounded matching repair.
Numerical scaled prints are diagnostics; all stated checks use integers.
The proof uses a covariance estimate, not extrapolation from these sizes.
"""
from random import Random
from collections import deque
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def fixture(s,seed):
    q=s*s; rng=Random(seed)
    nr=next(a for a in range(2,s) if all(a!=x*x%s for x in range(s)))
    add=[[(a%s+b%s)%s+s*((a//s+b//s)%s) for b in range(q)] for a in range(q)]
    mul=[[(a%s*(b%s)+nr*(a//s)*(b//s))%s+s*((a%s*(b//s)+(a//s)*(b%s))%s) for b in range(q)] for a in range(q)]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    inv=[0]+[row.index(1) for row in mul[1:]]
    def norm(v):
        a=inv[next(a for a in v if a)]
        return tuple(mul[a][b] for b in v)
    vv=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    ix={v:i for i,v in enumerate(vv)}; n=len(vv)
    def incident(v):
        i=next(i for i in range(3) if v[i]); j,k=[j for j in range(3) if j!=i]
        for u,w in [(1,t) for t in range(q)]+[(0,1)]:
            t=[0]*3; t[j],t[k]=u,w
            t[i]=neg[mul[inv[v[i]]][add[mul[v[j]][u]][mul[v[k]][w]]]]
            yield ix[norm(t)]
    A=[set(incident(v)) for v in vv]
    baer={i for i,v in enumerate(vv) if max(v)<s}
    def dot(x,y):return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]][neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):return ix[norm(tuple(dot(row,v) for row in zip(*cols)))]
    def rndcols():
        while True:
            cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
            dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
            if dot(cols[0],dual[0]):return cols,dual
    maps={}
    def plane(cols,dual):
        p=({image(cols,vv[k]) for k in baer},{image(dual,vv[k]) for k in baer})
        maps[id(p)]=(cols,dual)
        return p
    def newplane():return plane(*rndcols())
    def pair():
        cols,dual=rndcols(); B=plane(cols,dual)
        ccols=cols[:2]+[tuple(mul[s][x] for x in cols[2])]
        cdual=[cross(ccols[(i+1)%3],ccols[(i+2)%3]) for i in range(3)]
        C=plane(ccols,cdual); H=image(dual,(0,0,1)); T=image(cols,(0,0,1))
        h=A[H]&B[0]; K=A[T]&C[1]
        assert len(h)==len(K)==s+1 and B[0]&C[0]==h|{T} and B[1]&C[1]==K|{H}
        assert all(not (A[l]&(B[0]-h)) for l in C[1]-K)
        return B,C,H,T,h,K
    # Sparse seed matching, no incidence flags imposed.
    indices=np.array([l for row in A for l in sorted(row)],dtype=np.int32)
    ptr=np.arange(0,n*(q+1)+1,q+1,dtype=np.int64)
    M=csr_matrix((np.ones(len(indices),dtype=np.int64),indices,ptr),shape=(n,n))
    # Explicit projective Singer cycle: find one regular orbit on points
    # (the induced dual orbit is then regular too) and pair cyclic labels.
    for trial in range(100):
        cols,dual=rndcols()
        def orbit(cols,start):
            v=start; seen=set(); out=[]
            for _ in range(n):
                if v in seen: break
                seen.add(v);out.append(v);v=image(cols,vv[v])
            return out
        po=orbit(cols,0)
        if len(po)!=n:continue
        lo=orbit(dual,min(A[0]))
        if len(lo)!=n:continue
        f0=np.zeros(n,dtype=np.int64)
        for p,l in zip(po,lo):f0[p]=l
        assert all(f0[p] in A[p] for p in range(n))
        D=[i for i,l in enumerate(lo) if l in A[po[0]]]
        assert len(D)==q+1 and len({(a-b)%n for a in D for b in D if a!=b})==n-1
        cnt=np.bincount([(a+b)%n for a in D for b in D],minlength=n)
        assert max(cnt)<=2
        Ds=tuple(D)
        break
    else:raise AssertionError("Singer seed not found")
    step=q-s+1
    bl=next(iter(A[po[0]]&A[po[step]]))
    blo=orbit(dual,bl);assert len(blo)==n
    part=[(set(po[i::step]),set(blo[i::step])) for i in range(step)]
    # Frame coordinates of one Singer Baer class: three noncollinear
    # points plus a fourth off their three joins.
    B0,C0=part[0]
    a,b=rng.sample(sorted(B0),2); l=next(iter(A[a]&A[b]))
    c=rng.choice(sorted(B0-A[l]))
    cols0=[vv[a],vv[b],vv[c]]
    dual0=[cross(cols0[(i+1)%3],cols0[(i+2)%3]) for i in range(3)]
    d=rng.choice(sorted(B0-set.union(*(A[next(iter(A[x]&A[y]))] for x,y in ((a,b),(a,c),(b,c))))))
    coeff=[dot(row,vv[d]) for row in dual0];assert all(coeff)
    cols0=[tuple(mul[t][x] for x in v) for t,v in zip(coeff,cols0)]
    dual0=[cross(cols0[(i+1)%3],cols0[(i+2)%3]) for i in range(3)]
    # Map inverse has rows dual0, transpose to make the column format.
    invcols=list(zip(*dual0));invdual=list(zip(*cols0))
    # Transform classes on demand; first normalize to standard subplane.
    assert {image(invcols,vv[k]) for k in B0}==baer
    assert {image(invdual,vv[k]) for k in C0}==baer
    standard=[({image(invcols,vv[k]) for k in P},{image(invdual,vv[k]) for k in L}) for P,L in part]
    # Find paired Baer planes with bounded intersections between different
    # pairs, and a physical forward flag in the two axes.
    def overlap(z,p):return max(len(z[0]&p[0]),len(z[1]&p[1]))
    for _ in range(500):
        b0,c1,H0,T1,h0,K1=pair(); b1,c0,H1,T0,h1,K0=pair()
        if H0==H1 or T0 in A[H0] or T1 in A[H1]:continue
        if max(overlap(z,p) for z in [b0,c1] for p in [b1,c0])>6:continue
        base=[b0,b1,c0,c1]
        allp=set.union(*(x[0] for x in base)); alll=set.union(*(x[1] for x in base))
        opts=[]
        for x0 in A[H0]-allp:
            Y1=next(iter(A[x0]&A[T1]));Y0=next(iter(A[x0]&A[T0]))
            if Y0==Y1 or Y0 in alll or Y1 in alll:continue
            x1=next(iter(A[Y1]&A[H1]))
            if x1==x0 or x1 in allp or Y0 in A[x1]:continue
            opts.append((x0,x1,Y0,Y1))
        if opts:break
    else: raise AssertionError('no base flag')
    # Each chain has pairwise disjoint point and line classes; different
    # chains may intersect in boundedly many objects. Use random images
    # for the finite fixtures rather than a Singer-cycle implementation.
    companions=[]
    for b in base:
        chain=[]
        cols,dual=maps[id(b)]
        order=list(range(1,len(standard)));rng.shuffle(order)
        for z in order:
            P,L=standard[z]
            p=({image(cols,vv[k]) for k in P},{image(dual,vv[k]) for k in L})
            assert not overlap(p,b) and not any(overlap(p,c) for c in chain)
            if any(overlap(p,z)>6 for z in base+companions):continue
            chain.append(p);companions.append(p)
            if len(chain)==15:break
        if len(chain)<15:return None
    chains=[companions[15*i:15*(i+1)] for i in range(4)]
    allp|=set.union(*(p[0] for p in companions));alll|=set.union(*(p[1] for p in companions))
    opts=[a for a in opts if a[0] not in allp and a[1] not in allp and a[2] not in alll and a[3] not in alll]
    if not opts: return None
    x0,x1,Y0,Y1=rng.choice(opts); obs=[x0,x1]; ys=[Y0,Y1]
    Pstar={x0:Y0,x1:Y1}; used={Y0,Y1}
    def reserve(x,l):
        assert l in A[x]
        if x in Pstar or l in used:return
        Pstar[x]=l;used.add(l)
    packages=[]
    for B,x,H,h in [(b0,x0,H0,h0),(b1,x1,H1,h1)]:
        pkg=[(next(iter(A[l]&B[0])),l) for l in A[x]-{H}]
        assert set(a for a,_ in pkg)==B[0]-h
        packages.append(pkg)
    for C,Y,T,K in [(c0,Y0,T0,K0),(c1,Y1,T1,K1)]:
        pkg=[(p,next(iter(A[p]&C[1]))) for p in A[Y]-{T}]
        assert set(l for _,l in pkg)==C[1]-K
        packages.append(pkg)
    transports=[]
    for start,chain in zip((b0,b1,c0,c1),chains):
        seq=[start]+chain
        transports.extend(zip(seq[1:],seq[:-1]) if start in (b0,b1) else zip(seq[:-1],seq[1:]))
    for D,E in transports:
        assert not D[0]&E[0] and not D[1]&E[1]
        pkg=[(p,next(iter(A[p]&E[1]))) for p in D[0]]
        assert set(l for _,l in pkg)==E[1] and len(pkg)==len(E[1])
        packages.append(pkg)
    for pkg in packages:
        for x,l in pkg:reserve(x,l)
    # Fixed geometry before shifting the seed. Use cyclic coordinates.
    po=np.array(po);lo=np.array(lo)
    ip=np.empty(n,dtype=np.int64);il=np.empty(n,dtype=np.int64)
    ip[po]=np.arange(n);il[lo]=np.arange(n)
    Mc=M[po,:][:,lo]
    hvec=[];kvec=[];Dnm=n*s**8
    # All r=2,3,4,5,6,7,8 seeded neighbors stored at the common denominator.
    def seed_vectors(support,idx,matrix):
        e=np.zeros(n,dtype=np.int64);e[idx[list(support)]]=1
        v=n*e-len(support); out=[]
        for r in range(1,9):
            if v.dtype!=object and (q+1)*int(np.max(np.abs(v)))<2**63:v=matrix@v
            else:
                limb=2**32; Q,R=v//limb,v%limb
                assert (q+1)*max(abs(int(x)) for x in Q.flat)<2**63 and (q+1)*limb<2**63
                v=(matrix@Q.astype(np.int64)).astype(object)*limb+(matrix@R.astype(np.int64)).astype(object)
            if r>=2:
                w=v*s**(8-r)
                # |W^r_ij| <= r(q-1)/q^(3/2)+1/(n*q^(3r/2)).
                assert max(abs(w))<=Dnm*(r+1)*len(support)//s
                assert sum(int(x)**2 for x in w)<=Dnm**2*len(support)
                out.append((r,w))
        return out
    for H in (h0,h1):hvec+=seed_vectors(H,ip,Mc.T)
    for K in (K0,K1):kvec+=seed_vectors(K,il,Mc)
    Ap=set(Pstar);Al=set(Pstar.values())
    # A itself is fixed independent of d; verify multiplicity second moment
    # for both shift multipliers exactly, including nonunits of the cycle.
    for S,idx in ((Ap,ip),(Al,il)):
        baseidx=idx[list(S)]
        for mm in (1,2,3,4,5,6,7,8):
            Bcnt=np.zeros(n,dtype=np.int64)
            for d in Ds:Bcnt[(baseidx-mm*d)%n]+=1
            assert int(Bcnt@Bcnt)<=(q+1)*len(S)+mm*len(S)**2
    def shift_seed(d):
        f=np.empty(n,dtype=np.int64);f[po]=lo[(np.arange(n)+d)%n]
        g=np.empty(n,dtype=np.int64);g[f]=np.arange(n)
        return f,g
    def energy(d):
        f,g=shift_seed(d)
        LH=[v[(il+(r-1)*d)%n] for r,v in hvec]
        RK=[v[(ip-(r-1)*d)%n] for r,v in kvec]
        wl=[sum(int(v[i])**2 for v in LH) for i in range(n)]
        wp=[sum(int(v[i])**2 for v in RK) for i in range(n)]
        Ip=Ap|{int(g[l]) for l in Al};Il=Al|{int(f[p]) for p in Ap}
        E=sum(wp[i] for i in Ip)+sum(wl[i] for i in Il)
        return E,f,g,wp,wl,LH,RK,Ip,Il
    # To keep the finite check tractable, use the exact squared energy for
    # initial endpoints only when selecting d; compute all vectors once.
    shh=[(r,np.array([int(x)**2 for x in v],dtype=object)) for r,v in hvec]
    shk=[(r,np.array([int(x)**2 for x in v],dtype=object)) for r,v in kvec]
    apidx=ip[list(Ap)];alidx=il[list(Al)]
    vals=[]
    for d in Ds:
        Ip=np.union1d(apidx,(alidx-d)%n)
        Il=np.union1d(alidx,(apidx+d)%n)
        E=sum(sum(v[(Ip-(r-1)*d)%n]) for r,v in shk)+sum(sum(v[(Il+(r-1)*d)%n]) for r,v in shh)
        vals.append((E,d))
    E,d=min(vals); E0,f0,g0,wp,wl,LH,RK,Ip,Il=energy(d)
    assert E==E0 and E*(q+1)<=sum(t for t,_ in vals)
    assert all(f0[p] in A[p] for p in range(n))
    # Finite test of the actual protected repair. The analytic proof uses
    # threshold s^-3/2; a constant multiplier accommodates the small fixtures.
    def try_repair(scale,stress=False):
        hp={p for p in range(n) if p not in Ap and wp[p]**2*s**3 > scale**2*Dnm**4}
        hl={l for l in range(n) if l not in Al and wl[l]**2*s**3 > scale**2*Dnm**4}
        f=dict(Pstar); rev={l:p for p,l in f.items()}
        for p,l in enumerate(f0):
            if p not in f and int(l) not in rev:f[p]=int(l);rev[int(l)]=p
        beforep=set(f);beforel=set(rev)
        if stress:
            # Exercise both bad-vertex searches by enlarging the heavy sets
            # on unmatched endpoints' neighborhoods, without changing a
            # frozen edge. The supersets are an extra finite stress test.
            p=next(p for p in range(n) if p not in beforep and len(A[p]-Al)>q//10)
            l=next(l for l in range(n) if l not in beforel and len(A[l]-Ap)>q//10)
            hl.update(sorted(A[p]-Al)[:q//10+1]);hp.update(sorted(A[l]-Ap)[:q//10+1])
        Hp=hp|{int(g0[l]) for l in hl}; Hl=hl|{int(f0[p]) for p in hp}
        badp={p for p in range(n) if len(A[p]&Hl)*10>=q and p not in Ap}
        badl={l for l in range(n) if len(A[l]&Hp)*10>=q and l not in Al}
        if stress:assert p in badp and l in badl
        assert set(range(n))-beforep<=Ip and set(range(n))-beforel<=Il
        frozenp=set(Ap);frozenl=set(Al)
        preP=set();preL=set();laterP=set();laterL=set();lengths=[]
        def aug(start,F,G,blockedP,blockedL,touchP,touchL):
            todo=deque([start]);prev={start:None};prevl={};end=None
            while todo and end is None:
                p=todo.popleft()
                for l in A[p]-blockedL:
                    if l in prevl:continue
                    prevl[l]=p
                    if l not in G:end=l;break
                    j=G[l]
                    if j not in prev and j not in blockedP:prev[j]=l;todo.append(j)
            if end is None:return False
            L=end;steps=0
            while True:
                p=prevl[L];old=F.get(p);F[p]=L;G[L]=p;steps+=1
                touchP.add(p);touchL.add(L)
                if old is None:break
                L=old
            lengths.append(2*steps-1)
            return 2*steps-1<=9
        for p in sorted(badp):
            if p not in f and not aug(p,f,rev,frozenp,frozenl,preP,preL):return None
        for l in sorted(badl):
            if l not in rev and not aug(l,rev,f,frozenl,frozenp,preL,preP):return None
        assert badp<=f.keys() and badl<=rev.keys()
        if stress:assert preP and preL
        protected={p:l for p,l in f.items() if p in frozenp or p in hp|badp or l in hl|badl}
        frozenp=set(protected);frozenl=set(protected.values())
        # No new heavy/bad matched vertex can be changed after protection.
        for p in range(n):
            if p not in f and not aug(p,f,rev,frozenp,frozenl,laterP,laterL):return None
        assert all(f[p]==l for p,l in protected.items())
        assert laterP.isdisjoint(frozenp) and laterL.isdisjoint(frozenl)
        assert laterP&hp<=Ip|preP and laterL&hl<=Il|preL
        changesP={p for p in range(n) if f[p]!=f0[p]}
        changesL={l for l in range(n) if rev[l]!=g0[l]}
        assert changesP<=Ip|preP|laterP and changesL<=Il|preL|laterL
        assert all(wp[p]**2*s**3<=scale**2*Dnm**4 for p in laterP-Ip-preP)
        assert all(wl[l]**2*s**3<=scale**2*Dnm**4 for l in laterL-Il-preL)
        print('protected',s,scale,'stress',stress,'heavy',len(hp),len(hl),'bad',len(badp),len(badl),'pre',len(preP),len(preL),'extra',len(protected)-len(Pstar),'changed',len(changesP),max(lengths,default=0),flush=True)
        return f,rev,lengths,changesP,changesL
    if s==7 and seed==18:
        stress_result=try_repair(1,stress=True)
        assert stress_result is not None
    result=None
    for scale in (1,2,4,8,16,32,64,128,256,512):
        result=try_repair(scale)
        if result is not None:break
    assert result is not None
    f,rev,lengths,changesP,changesL=result
    assert len(f)==len(set(f.values()))==n and all(f[p] in A[p] for p in f)
    assert max(lengths,default=0)<=9 and sum(f[p]!=f0[p] for p in range(n))<=90*q
    assert all(f[p]==l for p,l in Pstar.items())
    fl=np.array([f[p] for p in range(n)])
    # Exact data: U^h_{ij} = (n (N^h)_{ij} − (q+1)^h)/(n s^h).
    N=M[:,fl]
    vec=np.zeros((n,2),dtype=np.int64);vec[x0,0]=vec[x1,1]=n;vec-=1
    blocks=[]
    def mul_exact(A,v):
        if v.dtype!=object and (q+1)*int(np.max(np.abs(v)))<2**63:return A@v
        limb=2**32;Q,R=v//limb,v%limb
        assert (q+1)*max(abs(int(x)) for x in Q.flat)<2**63 and (q+1)*limb<2**63
        return (A@Q.astype(np.int64)).astype(object)*limb+(A@R.astype(np.int64)).astype(object)
    for h in range(1,19):
        vec=mul_exact(N,vec)
        blocks.append(np.array([[int(v) for v in row] for row in vec[obs]],dtype=object))
    # Independent physical support counts for U2/U3.
    RR=[{p for p in range(n) if f[p] in A[x]} for x in obs]
    SS=[{f[p] for p in A[Y]} for Y in ys]
    for i in range(2):
        for j in range(2):
            raw2=len(RR[i]&A[ys[j]])
            raw3=sum(len(A[p]&SS[j]) for p in RR[i])
            assert blocks[1][i,j]==n*raw2-(q+1)**2
            assert blocks[2][i,j]==n*raw3-(q+1)**3
    errR=[len(RR[i]^(b[0]-h)) for i,(b,h) in enumerate([(b0,h0),(b1,h1)])]
    errS=[len(SS[i]^(c[1]-K)) for i,(c,K) in enumerate([(c0,K0),(c1,K1)])]
    # Quantitative checks of raw off-diagonal cubic count by the
    # bounded indicator repairs; each main paired incidence is zero.
    for i,j in ((0,1),(1,0)):
        raw3=int((blocks[2][i,j]+(q+1)**3)//n)
        assert raw3<=(s+1)*(errR[i]+errS[j])+errR[i]*errS[j]
    # Exact centered short-subline bilinear forms, on seed and repair.
    def short(H,K,perm):
        h=np.zeros(n,dtype=np.int64);h[list(H)]=1
        k=np.zeros(n,dtype=np.int64);k[list(K)]=1
        a=n*(M.T@h)-(q+1)*len(H)
        b=n*(M@k)-(q+1)*len(K)
        r=a[perm];v=np.zeros(n,dtype=np.int64);v[perm]=b
        assert sum(a)==sum(b)==0
        m=M@v
        w=np.zeros(n,dtype=np.int64);w[perm]=m
        mm=M@w
        dot=lambda x,y:sum(int(xx)*int(yy) for xx,yy in zip(x,y))
        w2=np.zeros(n,dtype=np.int64);w2[perm]=mm
        mmm=M@w2
        return dot(r,b),dot(r,m),dot(r,mm),dot(r,mmm)
    for H in (h0,h1):
        for K in (K0,K1):
            for perm in (f0,fl):
                u,v,w,z=short(H,K,perm)
                # Exact, centered norm upper safety checks only; the
                # asymptotic short bounds follow from the proved covariance
                # and sparse edge repair, not these finite values.
                assert u*u<=(n*n*q*(s+1))**2
                assert v*v<=(n*n*s**3*(s+1))**2
                assert w*w<=(n*n*q*q*(s+1))**2
                assert z*z<=(n*n*q*q*s*(s+1))**2
            # Seed double-incidence convolution has max centered numerator
            # O(1/q). Exact row and column vectors retain the small support bound.
            h=np.zeros(n,dtype=np.int64);h[list(H)]=1
            k=np.zeros(n,dtype=np.int64);k[list(K)]=1
            row=np.asarray(M.T@h)
            rr=M.T@row[f0]
            col=np.asarray(M@k);v=np.zeros(n,dtype=np.int64);v[f0]=col
            cc=M@v
            assert max(abs(n*rr-(q+1)**2*len(H)))<=2*n*len(H)
            assert max(abs(n*cc-(q+1)**2*len(K)))<=2*n*len(K)
    # Exact six-permutation telescope. Each middle replacement has
    # a protected seed triple-incidence vector on one side and an
    # arbitrary contracted vector on the other.
    def sides(H,K,ps,k):
        h=np.zeros(n,dtype=np.int64);h[list(H)]=1
        l=n*(M.T@h)-(q+1)*len(H)
        for P in ps[:k]:l=mul_exact(M.T,l[P])
        v=np.zeros(n,dtype=np.int64);v[list(K)]=1
        r=n*(M@v)-(q+1)*len(K)
        for P in reversed(ps[k+1:]):
            z=np.zeros(n,dtype=r.dtype);z[P]=r;r=mul_exact(M,z)
        return l,r
    def form15(H,K,ps):
        l,r=sides(H,K,ps,0)
        return sum(int(x)*int(y) for x,y in zip(l[ps[0]],r))
    for i,H in enumerate((h0,h1)):
        for j,K in enumerate((K0,K1)):
            ps=[fl]*15; start=form15(H,K,ps);terms=[]
            for k in (0,14,1,13,2,12,3,11,4,10,5,9,6,8,7):
                old=form15(H,K,ps)
                L,R=sides(H,K,ps,k)
                ps[k]=f0;new=form15(H,K,ps);terms.append(old-new)
                central=sum((int(L[fl[p]])-int(L[f0[p]]))*int(R[p]) for p in changesP)
                assert central==terms[-1]
                if k in (1,2,3,4,5,6,7): assert np.array_equal(L*s**(7-k),LH[7*i+k-1])
                if k in (13,12,11,10,9,8): assert np.array_equal(R*s**(k-7),RK[7*j+13-k])
                if k==7: assert np.array_equal(R,RK[7*j+6])
                el=sum(int(L[l])**2 for l in changesL);er=sum(int(R[p])**2 for p in changesP)
                assert central**2<=4*el*er
                assert sum(int(z)**2 for z in L)<=(n*s**(k+1))**2*(s+1)
                assert sum(int(z)**2 for z in R)<=(n*s**(15-k))**2*(s+1)
            assert sum(terms)==start-form15(H,K,[f0]*15)
    print('exact fifteen-permutation telescope with jointly protected degree 2--8 seed terms: PASS',flush=True)
    print('s',s,'fixed',len(Pstar),'seed changes',sum(fl!=f0),
          'augmentations',len(lengths),'maxpath',max(lengths,default=0),
          'preimage/image symmetric differences',errR,errS,
          'cubic raw',[[int((blocks[2][i,j]+(q+1)**3)//n) for j in range(2)] for i in range(2)],
          'scaled quartic',np.round(np.asarray(blocks[3],dtype=float)/(n*s**3),4).tolist(),
          'scaled fifth',np.round(np.asarray(blocks[4],dtype=float)/(n*s**4),4).tolist(),
          'scaled sixth',np.round(np.asarray(blocks[5],dtype=float)/(n*s**5),4).tolist(),
          'scaled seventh',np.round(np.asarray(blocks[6],dtype=float)/(n*s**6),4).tolist(),'scaled eighth',np.round(np.asarray(blocks[7],dtype=float)/(n*s**7),4).tolist(),'scaled ninth',np.round(np.asarray(blocks[8],dtype=float)/(n*s**8),4).tolist(),'scaled tenth',np.round(np.asarray(blocks[9],dtype=float)/(n*s**9),4).tolist(),'scaled eleventh',np.round(np.asarray(blocks[10],dtype=float)/(n*s**10),4).tolist(),'scaled twelfth',np.round(np.asarray(blocks[11],dtype=float)/(n*s**11),4).tolist(),'scaled thirteenth',np.round(np.asarray(blocks[12],dtype=float)/(n*s**12),4).tolist(),'scaled fourteenth',np.round(np.asarray(blocks[13],dtype=float)/(n*s**13),4).tolist(),'scaled fifteenth',np.round(np.asarray(blocks[14],dtype=float)/(n*s**14),4).tolist(),'scaled sixteenth',np.round(np.asarray(blocks[15],dtype=float)/(n*s**15),4).tolist(),flush=True)
    return True

if __name__=='__main__':
    for s in (11,13):
        done=0
        for seed in range(11+s,30+s):
            ans=fixture(s,seed)
            if ans:done+=1
            if done>=2:break
        assert done>=2
    print('four exact completed low-cubic fifteen-transport protected fixture checks; finite magnitudes are diagnostic only')

