"""Low-cubic extended four-class-chain fixtures and exact replay of bounded matching repair.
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
    def plane(cols,dual):
        return ({image(cols,vv[k]) for k in baer},{image(dual,vv[k]) for k in baer})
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
        break
    else:raise AssertionError("Singer seed not found")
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
        for _ in range(4):
            for attempt in range(20000):
                p=newplane()
                if overlap(p,b) or any(overlap(p,c) for c in chain):continue
                if any(overlap(p,z)>6 for z in base+companions):continue
                chain.append(p);companions.append(p);break
            else:raise AssertionError('no companion')
    X0,W0,V0,J0,X1,W1,V1,J1,G0,Z0,Q0,R0,G1,Z1,Q1,R1=companions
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
    for D,E in [(X0,b0),(W0,X0),(V0,W0),(J0,V0),(X1,b1),(W1,X1),(V1,W1),(J1,V1),(c0,G0),(G0,Z0),(Z0,Q0),(Q0,R0),(c1,G1),(G1,Z1),(Z1,Q1),(Q1,R1)]:
        assert not D[0]&E[0] and not D[1]&E[1]
        pkg=[(p,next(iter(A[p]&E[1]))) for p in D[0]]
        assert set(l for _,l in pkg)==E[1] and len(pkg)==len(E[1])
        packages.append(pkg)
    for pkg in packages:
        for x,l in pkg:reserve(x,l)
    # Keep the seed on unused ends, complete by shortest alternating
    # paths, with no arbitrary complete-bipartite reassignment.
    f=dict(Pstar); rev={l:p for p,l in f.items()}
    for p,l in enumerate(f0):
        if p not in f and l not in rev:f[p]=int(l);rev[int(l)]=p
    fixedp=set(Pstar); fixedl=set(Pstar.values())
    lengths=[]
    for x in range(n):
        if x in f:continue
        todo=deque([x]); prev={x:None}; prevl={}; end=None
        while todo and end is None:
            p=todo.popleft()
            for l in A[p]-fixedl:
                if l in prevl:continue
                prevl[l]=p
                if l not in rev:end=l;break
                j=rev[l]
                if j not in prev:prev[j]=l;todo.append(j)
        assert end is not None
        L=end;steps=0
        while True:
            p=prevl[L];old=f.get(p);f[p]=L;rev[L]=p;steps+=1
            if old is None:break
            L=old
        lengths.append(2*steps-1)
    assert len(f)==len(set(f.values()))==n and all(f[p] in A[p] for p in f)
    assert max(lengths,default=0)<=9 and sum(f[p]!=f0[p] for p in range(n))<=70*q
    assert all(f[p]==l for p,l in Pstar.items())
    fl=np.array([f[p] for p in range(n)])
    # Exact data: U^h_{ij} = (n (N^h)_{ij} − (q+1)^h)/(n s^h).
    N=M[:,fl]
    vec=np.zeros((n,2),dtype=np.int64);vec[x0,0]=vec[x1,1]=1
    blocks=[]
    for h in range(1,8):
        vec=N@vec;blocks.append(n*vec[obs]-(q+1)**h)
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
    print('s',s,'fixed',len(Pstar),'seed changes',sum(fl!=f0),
          'augmentations',len(lengths),'maxpath',max(lengths,default=0),
          'preimage/image symmetric differences',errR,errS,
          'cubic raw',[[int((blocks[2][i,j]+(q+1)**3)//n) for j in range(2)] for i in range(2)],
          'scaled quartic',np.round(blocks[3]/(n*s**3),4).tolist(),
          'scaled fifth',np.round(blocks[4]/(n*s**4),4).tolist(),
          'scaled sixth',np.round(blocks[5]/(n*s**5),4).tolist(),
          'scaled seventh',np.round(blocks[6]/(n*s**6),4).tolist(),flush=True)
    return True

if __name__=='__main__':
    for s in (7,11,13):
        done=0
        for seed in range(11+s,30+s):
            ans=fixture(s,seed)
            if ans:done+=1
            if done>=2:break
        assert done>=2
    print('six exact completed low-cubic four-transport fixture checks; finite magnitudes are diagnostic only')

