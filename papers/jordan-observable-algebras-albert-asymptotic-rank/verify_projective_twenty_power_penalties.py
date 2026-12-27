"""Exact replay of all sixteen signed penalty blocks and thirty-four H=19 sign probes in one finite matching, including fifteenth-reference cancellation. Finite scaled magnitudes are diagnostic only; asymptotic estimates follow from the analytic reservations."""
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def fixture(s,H,seed=None):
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
    baer={i for i,v in enumerate(vv) if max(v)<s}
    rng=Random(101+s if seed is None else seed)
    def dot(x,y):
        return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]]
                        [neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):
        return ix[norm(tuple(dot(row,v) for row in zip(*cols)))]
    # Disjoint Baer images, one for each oriented odd-lag probe.
    odd_count=2*len(range(3,H+1,2))+16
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
    f={}; used=set(); rules=[]; cubic=[]; probes=[]; named=set()
    join=lambda x,y: next(iter(A[x]&A[y]))
    def reserve(x,l):
        assert x not in f and l not in used and l in A[x]
        assert x not in PP and l not in LL
        f[x]=l; used.add(l); named.add(x); return x
    def pick(S): return rng.choice(sorted(S))
    # Two negative fifth flags, opposite observed orientations.
    # Reserve ALL endpoints before any of their projection packages.
    families=[]
    for mode,flip in [(5,0),(5,1),(7,0),(7,1),(9,0),(9,1),(12,0),(12,1),(14,0),(14,1),(16,0),(16,1),(18,0),(18,1),(19,0),(19,1)]:
        if not flip:
            B=pick(set(range(n))-LL-used)
            j=pick(A[B]-PP-f.keys())
            C=pick(A[j]-LL-used-{B})
            i=pick(A[B]-PP-f.keys()-{j})
            z=pick(A[C]-PP-f.keys()-{j}-
                   {next(iter(A[C]&A[l])) for l in A[i]&(LL|used)})
            AL=join(i,z)
            w=pick(A[AL]-PP-f.keys()-{i,z}-
                   {next(iter(A[AL]&A[l])) for l in A[j]&(LL|used)})
            D=join(j,w)
        else:
            AL=pick(set(range(n))-LL-used)
            i,j,z=rng.sample(sorted(A[AL]-PP-f.keys()),3)
            B=pick(A[j]-LL-used-{AL})
            C=pick(A[z]-LL-used-{AL,B})
            p=next(iter(A[B]&A[C]))
            L=join(i,p)
            w=pick(A[L]-PP-f.keys()-{i,p}-
                   {next(iter(A[L]&A[l])) for l in A[j]&(LL|used|{AL,B,C})})
            D=join(j,w)
        assert len({AL,B,C,D})==4 and not {AL,B,C,D}&(LL|used)
        E=pick(set(range(n))-LL-used-A[i]-A[j]-A[z]-A[w])
        zz=pick(A[E]-PP-f.keys()-A[AL]-A[B]-A[C]-A[D])
        ww=pick(set(range(n))-PP-f.keys()-A[AL]-A[B]-A[C]-A[D]-A[E])
        F=pick(A[ww]-LL-used-A[i]-A[j]-A[z]-A[w]-A[zz])
        for x,l in [(i,AL),(j,B),(z,C),(w,D),(zz,E),(ww,F)]: reserve(x,l)
        # Additional reserved defects: x on C but not the other row template;
        # yline in the pencil at w but not the other column template.
        x=pick(A[C]-PP-f.keys()-A[E]-A[D]-A[F]-A[AL]-A[B])
        lx=pick(A[x]-LL-used-A[i]-A[j]-A[z]-A[zz])
        reserve(x,lx)
        yl=pick(A[w]-LL-used-A[ww]-A[z]-A[zz]-A[x])
        y=pick(A[yl]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[lx])
        reserve(y,yl)
        x2=pick(set(range(n))-PP-f.keys()-A[C]-A[E]-A[F]-A[D]-A[yl])
        lx2=pick(A[x2]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[y])
        reserve(x2,lx2)
        yl2=pick(set(range(n))-LL-used-A[w]-A[ww]-A[z]-A[zz]-A[x]-A[x2])
        y2=pick(A[yl2]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[lx]-A[lx2])
        reserve(y2,yl2)
        if mode in (5,9,12,14,16,18,19):
            xc,xd,La,Lb,ka,kb,Ta,Tb=x,x2,yl,yl2,y,y2,lx,lx2
        else:
            # New reference centres are outside observation templates and lines;
            # their matched lines are not in either observation or reference pencil.
            xc=pick(set(range(n))-PP-f.keys()-A[C]-A[E]-A[D]-A[F]-A[yl]-A[yl2])
            Ta=pick(A[xc]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[x]-A[x2]-A[y]-A[y2])
            reserve(xc,Ta)
            xd=pick(set(range(n))-PP-f.keys()-A[C]-A[E]-A[D]-A[F]-A[yl]-A[yl2]-A[Ta])
            Tb=pick(A[xd]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[x]-A[x2]-A[y]-A[y2])
            reserve(xd,Tb)
            La=pick(set(range(n))-LL-used-A[w]-A[ww]-A[z]-A[zz]-A[xc]-A[xd]-A[x]-A[x2])
            ka=pick(A[La]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[yl]-A[yl2]-A[Ta]-A[Tb]-A[lx]-A[lx2])
            reserve(ka,La)
            Lb=pick(set(range(n))-LL-used-A[w]-A[ww]-A[z]-A[zz]-A[xc]-A[xd]-A[x]-A[x2])
            kb=pick(A[Lb]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[yl]-A[yl2]-A[Ta]-A[Tb]-A[lx]-A[lx2])
            reserve(kb,Lb)
        families.append((mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb))
    downstream={}; third={}; fourth={}; fifth={}; sixth={}; seventh={}; eighth={}
    # For fifth mode, add line-to-pencil projections T -> pnew and
    # Lnew -> k, with downstream centers/source lines off error supports.
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        if mode==7:
            xp,lp=[x,x2],[yl,yl2]
        else:
            xp=[]
            for T in (Ta,Tb):
                p=pick(set(range(n))-PP-f.keys()-A[Ta]-A[Tb]-A[C]-A[E]-A[La]-A[Lb])
                L=pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb])
                reserve(p,L);xp.append(p)
            lp=[]
            for k in (ka,kb):
                L=pick(set(range(n))-LL-used-A[ka]-A[kb]-A[w]-A[ww]-A[z]-A[zz]-A[xc]-A[xd]-A[xp[0]]-A[xp[1]])
                p=pick(A[L]-PP-f.keys()-A[AL]-A[B]-A[C]-A[E]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]])
                reserve(p,L);lp.append(L)
        downstream[i,j]=(tuple(xp),tuple(lp))
        # Third package: only mode 9 is negative at this terminal.
        revf={l:p for p,l in f.items()}
        k2,k2d=revf[lp[0]],revf[lp[1]]
        common=PP|f.keys()|A[E]|A[D]|A[F]|A[AL]|A[B]|A[f[xp[0]]]|A[f[xp[1]]]|A[La]|A[Lb]|A[lp[0]]|A[lp[1]]
        x3=pick((A[C] if mode==9 else set(range(n))-A[C])-common)
        reserve(x3,pick(A[x3]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]))
        x4=pick(set(range(n))-PP-f.keys()-A[C]-A[E]-A[D]-A[F]-A[f[xp[0]]]-A[f[xp[1]]]-A[La]-A[Lb]-A[lp[0]]-A[lp[1]])
        reserve(x4,pick(A[x4]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]))
        revf={l:p for p,l in f.items()}
        k2,k2d=revf[lp[0]],revf[lp[1]]
        commonL=LL|used|A[ww]|A[z]|A[zz]|A[x3]|A[x4]|A[k2]|A[k2d]|A[xc]|A[xd]|A[xp[0]]|A[xp[1]]
        L3=pick((A[w] if mode==9 else set(range(n))-A[w])-commonL)
        L4=pick(set(range(n))-commonL-{L3}-A[w])
        for L in (L3,L4):
            p=pick(A[L]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]]-A[f[x3]]-A[f[x4]])
            reserve(p,L)
        third[i,j]=((x3,x4),(L3,L4))
        revf={l:p for p,l in f.items()}
        k30,k31=revf[L3],revf[L4]
        xp4=[];lp4=[]
        for k,c in enumerate((x3,x4)):
            common=PP|f.keys()|A[E]|A[D]|A[F]|A[f[x3]]|A[f[x4]]|A[La]|A[Lb]|A[lp[0]]|A[lp[1]]|A[L3]|A[L4]
            if mode==12 and k==0:
                BP,BL=planes[2*flip]
                by=next(iter(A[f[c]]&BP))
                p=pick({p for p in A[C]-common if next(iter(A[p]&BL)) not in A[by]})
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]-A[k30]-A[k31]))
                cubic.append((p,c,BP,BL))
            else:
                p=pick(set(range(n))-common-A[C])
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]-A[k30]-A[k31]))
            xp4.append(p)
        revf={l:p for p,l in f.items()}
        for k,c in enumerate((revf[L3],revf[L4])):
            commonL=LL|used|A[ww]|A[z]|A[zz]|A[revf[L3]]|A[revf[L4]]|A[xc]|A[xd]|A[xp[0]]|A[xp[1]]|A[x3]|A[x4]|A[xp4[0]]|A[xp4[1]]
            if mode==12 and k==0:
                BP,BL=planes[2*flip+1]
                lx=next(iter(A[c]&BL))
                l=pick({l for l in A[w]-commonL if next(iter(A[l]&BP)) not in A[lx]})
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]]-A[f[x3]]-A[f[x4]])
                reserve(p,l);cubic.append((c,p,BP,BL))
            else:
                l=pick(set(range(n))-commonL-A[w])
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]]-A[f[x3]]-A[f[x4]])
                reserve(p,l)
            lp4.append(l)
        fourth[i,j]=(tuple(xp4),tuple(lp4))
        xp5=[];lp5=[]
        for k,p0 in enumerate(xp4):
            common=PP|f.keys()|A[E]|A[D]|A[F]|A[f[p0]]|A[La]|A[Lb]|A[lp[0]]|A[lp[1]]|A[L3]|A[L4]
            if mode==14 and k==0:
                BP,BL=planes[4+2*flip]
                by=next(iter(A[f[p0]]&BP))
                p=pick({p for p in A[C]-common if next(iter(A[p]&BL)) not in A[by]})
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]))
                cubic.append((p,p0,BP,BL))
            else:
                p=pick(set(range(n))-common-A[C])
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]-A[k2]-A[k2d]))
            xp5.append(p)
        revf={l:p for p,l in f.items()}
        for k,l0 in enumerate(lp4):
            c=revf[l0]
            commonL=LL|used|A[ww]|A[z]|A[zz]|A[c]|A[xc]|A[xd]|A[xp[0]]|A[xp[1]]|A[x3]|A[x4]
            if mode==14 and k==0:
                BP,BL=planes[4+2*flip+1]
                lx=next(iter(A[c]&BL))
                l=pick({l for l in A[w]-commonL if next(iter(A[l]&BP)) not in A[lx]})
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]])
                reserve(p,l);cubic.append((c,p,BP,BL))
            else:
                l=pick(set(range(n))-commonL-A[w])
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb]-A[f[xp[0]]]-A[f[xp[1]]])
                reserve(p,l)
            lp5.append(l)
        fifth[i,j]=(xp5,lp5)
        xp6=[];lp6=[]
        for k,p0 in enumerate(xp5):
            common=PP|f.keys()|A[E]|A[D]|A[F]|A[f[p0]]|A[La]|A[Lb]|A[lp[0]]|A[lp[1]]
            if mode==16 and k==0:
                BP,BL=planes[8+2*flip]
                by=next(iter(A[f[p0]]&BP))
                p=pick({p for p in A[C]-common if next(iter(A[p]&BL)) not in A[by]})
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]))
                cubic.append((p,p0,BP,BL))
            else:
                p=pick(set(range(n))-common-A[C])
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]-A[ka]-A[kb]))
            xp6.append(p)
        revf={l:p for p,l in f.items()}
        for k,l0 in enumerate(lp5):
            c=revf[l0]
            commonL=LL|used|A[ww]|A[z]|A[zz]|A[c]|A[xc]|A[xd]|A[xp[0]]|A[xp[1]]
            if mode==16 and k==0:
                BP,BL=planes[8+2*flip+1]
                lx=next(iter(A[c]&BL))
                l=pick({l for l in A[w]-commonL if next(iter(A[l]&BP)) not in A[lx]})
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb])
                reserve(p,l);cubic.append((c,p,BP,BL))
            else:
                l=pick(set(range(n))-commonL-A[w])
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb])
                reserve(p,l)
            lp6.append(l)
        sixth[i,j]=(xp6,lp6)
        xp7=[];lp7=[]
        for k,p0 in enumerate(xp6):
            common=PP|f.keys()|A[E]|A[D]|A[F]|A[f[p0]]|A[La]|A[Lb]
            if mode==18 and k==0:
                BP,BL=planes[12+2*flip]
                by=next(iter(A[f[p0]]&BP))
                p=pick({p for p in A[C]-common if next(iter(A[p]&BL)) not in A[by]})
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]))
                cubic.append((p,p0,BP,BL))
            else:
                p=pick(set(range(n))-common-A[C])
                reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]))
            xp7.append(p)
        revf={l:p for p,l in f.items()}
        for k,l0 in enumerate(lp6):
            c=revf[l0]
            commonL=LL|used|A[ww]|A[z]|A[zz]|A[c]|A[xc]|A[xd]
            if mode==18 and k==0:
                BP,BL=planes[12+2*flip+1]
                lx=next(iter(A[c]&BL))
                l=pick({l for l in A[w]-commonL if next(iter(A[l]&BP)) not in A[lx]})
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb])
                reserve(p,l);cubic.append((c,p,BP,BL))
            else:
                l=pick(set(range(n))-commonL-A[w])
                p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb])
                reserve(p,l)
            lp7.append(l)
        seventh[i,j]=(xp7,lp7)
        xp8=[];lp8=[]
        for k,p0 in enumerate(xp7):
            common=PP|f.keys()|A[E]|A[D]|A[F]|A[La]|A[Lb]|A[f[p0]]
            p=pick((A[C]-common) if mode==19 and k==0 else (set(range(n))-common-A[C]))
            reserve(p,pick(A[p]-LL-used-A[i]-A[j]-A[z]-A[zz]))
            xp8.append(p)
        revf={l:p for p,l in f.items()}
        for k,l0 in enumerate(lp7):
            c=revf[l0]
            commonL=LL|used|A[ww]|A[z]|A[zz]|A[c]|A[xc]|A[xd]
            l=pick((A[w]-commonL) if mode==19 and k==0 else (set(range(n))-commonL-A[w]))
            p=pick(A[l]-PP-f.keys()-A[AL]-A[B]-A[D]-A[F]-A[Ta]-A[Tb])
            reserve(p,l);lp8.append(l)
        eighth[i,j]=(xp8,lp8)



    def add(x,l):
        if x in f or l in used:return
        assert l in A[x]
        f[x]=l;used.add(l)
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        for x in sorted(A[C]):
            if x!=z:add(x,join(i,x))
        for x in sorted(A[B]):
            if x!=j:add(x,join(w,x))
        for x in sorted(A[E]):add(x,join(j,x))
        for x in sorted(A[AL]):add(x,join(ww,x))
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        for p in (i,j):
            for l in sorted(A[p]-used):add(pick(A[l]-f.keys()),l)
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        for L in (AL,B):
            for x in sorted(A[L]-f.keys()):add(x,pick(A[x]-used))
    tests=set();high_tests=set()
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        high_tests.update(((xc,D),(xd,F),(z,La),(zz,Lb)))
        xp,lp=downstream[i,j]
        high_tests.update(((xp[0],Ta),(xp[1],Tb),(ka,lp[0]),(kb,lp[1])))
        xp3,lp3=third[i,j]
        revf={l:p for p,l in f.items()}
        high_tests.update(((xp3[0],f[xp[0]]),(xp3[1],f[xp[1]]),(revf[lp[0]],lp3[0]),(revf[lp[1]],lp3[1])))
        xp4,lp4=fourth[i,j]
        high_tests.update(((xp4[1],f[xp3[1]]),(revf[lp3[1]],lp4[1])))
        if mode!=12:high_tests.update(((xp4[0],f[xp3[0]]),(revf[lp3[0]],lp4[0])))
        xp5,lp5=fifth[i,j]
        for k in (0,1):
            if mode!=14 or k==1:high_tests.update(((xp5[k],f[xp4[k]]),(revf[lp4[k]],lp5[k])))
        xp6,lp6=sixth[i,j]
        for k in (0,1):
            if mode!=16 or k==1:high_tests.update(((xp6[k],f[xp5[k]]),(revf[lp5[k]],lp6[k])))
        xp7,lp7=seventh[i,j]
        for k in (0,1):
            if mode!=18 or k==1:high_tests.update(((xp7[k],f[xp6[k]]),(revf[lp6[k]],lp7[k])))
        xp8,lp8=eighth[i,j]
        for k in (0,1):high_tests.update(((xp8[k],f[xp7[k]]),(revf[lp7[k]],lp8[k])))
        tests.update((revf[l],f[x]) for l in lp3 for x in xp3)
        tests.update((p,L) for p in (z,zz) for L in (D,F))
        # Also audit cubic low tests, excluding the two intentional prior projections.
        for p,L in [(i,C),(j,E)]:
            u={a for a,l in f.items() if l in A[p]}^A[L]
            tests.update((a,L) for a in u for L in (AL,B) if (a,L) not in ((w,B),(ww,AL)))
        for p,L in [(i,C),(j,E)]:
            u={x for x,l in f.items() if l in A[p]}^A[L]
            tests.update((a,l) for a in u for l in [D,F])
            tests.update((a,l) for a in u for l in [Ta,Tb])
        for p,L in [(ww,AL),(w,B)]:
            v={f[x] for x in A[L]}^A[p]
            tests.update((a,l) for a in [z,zz,ka,kb] for l in v)
    tests-=high_tests
    core=set(f)  # immutable observation/initial flags; optional projection edges may be repaired at finite order
    for z,D in high_tests:
        for x in sorted(A[D]):add(x,join(z,x))
    test_points={p for p,l in tests}; test_lines={l for p,l in tests}
    forbidden_map={}
    for p,L in tests:
        for x in A[L]-{p}:
            for l in A[x]&A[p]-{L}: forbidden_map.setdefault(x,set()).add(l)
    # For the two real fourth-splice orientations, prohibit cross-Baer
    # contamination of the third-reference row and column. Named/immutable
    # exceptions are separately counted rather than assumed absent.
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        if mode!=12:continue
        xp3,lp3=third[i,j];revf={l:p for p,l in f.items()}
        cp,cl=planes[2*flip];rp,rl=planes[2*flip+1]
        for a0 in cp:forbidden_map.setdefault(a0,set()).update(A[a0]&A[revf[lp3[0]]])
        for a0 in A[f[xp3[0]]]:forbidden_map.setdefault(a0,set()).update(A[a0]&rl)
    def forbidden(x,l):return l in forbidden_map.get(x,())
    def fresh(predecessor=None,avoid=set()):
        x=pick(set(range(n))-f.keys()-PP-test_points-avoid)
        forbidden=set() if predecessor is None else A[predecessor]
        return reserve(x,pick(A[x]-used-LL-test_lines-forbidden))
    plane_id=16
    for h in range(3,H+1):
        for rev in (0,1):
            a=fresh(); R=f[a]
            S=pick(A[a]-used-LL-test_lines)
            candidates=A[S]-PP-test_points-f.keys()-A[R]
            # For the exceptional reverse cubic, its Baer line and
            # the Baer point of R must not be incident.
            if h==3 and rev:
                BP,BL=planes[plane_id]
                bR=next(iter(A[R]&BP))
                candidates={b for b in candidates if next(iter(A[b]&BL)) not in A[bR]}
            b=reserve(pick(candidates),S)
            i,j=(b,a) if rev else (a,b)
            if h%2==0:
                chain=[i]
                for _ in range(h//2-1):
                    chain.append(fresh(chain[-1],A[f[j]]))
                chain.append(j)
                rules.extend(zip(chain,chain[1:]))
            else:
                m=(h-3)//2
                BP,BL=planes[plane_id];plane_id+=1
                if m==0:
                    z=i
                else:
                    # Cubic splice is forward z -> j, while the
                    # original observed orientation is chosen above.
                    z=pick(A[f[j]]-PP-test_points-f.keys())
                    reserve(z,pick(A[z]-LL-test_lines-used-A[i]))
                    chain=[i]
                    for _ in range(m-1):
                        chain.append(fresh(chain[-1],A[f[z]]))
                    chain.append(z)
                    rules.extend(zip(chain,chain[1:]))
                cubic.append((z,j,BP,BL))
            chain=[j]
            for _ in range(H//2):
                chain.append(fresh(chain[-1]))
            rules.extend(zip(chain,chain[1:]))
            probes.append((a,b,h,rev))
    assert len({x for x,y in rules}|{x for x,y,_,_ in cubic})==len(rules)+len(cubic)
    assert len({y for x,y in rules}|{y for x,y,_,_ in cubic})==len(rules)+len(cubic)
    packages=[]
    for x,y,BP,BL in cubic:
        by=next(iter(A[f[y]]&BP))
        lx=next(iter(A[x]&BL))
        assert lx not in A[by]
        packages.extend((next(iter(A[l]&BP)),l) for l in A[x] if l not in BL)
        packages.extend((a,next(iter(A[a]&BL))) for a in A[f[y]] if a!=by)
    for x,y in rules:
        assert f[y] not in A[x]
        packages.extend((a,join(x,a)) for a in A[f[y]])
    for x,l in packages:
        if x not in f and l not in used and not forbidden(x,l):
            assert l in A[x]
            f[x]=l; used.add(l)
    left=[x for x in range(n) if x not in f]
    right=sorted(set(range(n))-used)
    ri={x:i for i,x in enumerate(right)}
    ptr=[0]; ind=[]
    for x in left:
        ind.extend(ri[l] for l in sorted(A[x]) if l in ri and not forbidden(x,l))
        ptr.append(len(ind))
    R=csr_matrix((np.ones(len(ind),dtype=np.int8),ind,ptr),shape=(len(left),len(right)))
    m=maximum_bipartite_matching(R,perm_type='column')
    # All observation/defect supports depend only on line membership
    # in the observed pencils, not on the particular line within a class.
    # Allow finite repairs of the old core while fixing named flags and
    # keeping that membership signature for every point. This preserves
    # the low-test families computed from the exact observation supports.
    obs_pencils=set()
    for fam in families:
        obs_pencils.update((fam[2],fam[3])) # i,j
    sig=[0]*n
    for bit,p in enumerate(sorted(obs_pencils)):
        for l in A[p]:sig[l]|=1<<bit
    observed_pattern={x:sig[f[x]] for x in core}
    point_sig=[0]*n
    obs_lines=sorted({L for fam in families for L in (fam[8],fam[9])})
    for bit,L in enumerate(obs_lines):
        for x in A[L]:point_sig[x]|=1<<bit
    image_pattern={f[x]:point_sig[x] for x in core}
    assert all(point_sig[x]==image_pattern.get(l,0) for x,l in f.items())
    for x,l in f.items():assert sig[l]==observed_pattern.get(x,0)
    optional_before={x:l for x,l in f.items() if x not in named}
    core=set(named)
    locked={x:f[x] for x in core};locked_lines=set(locked.values())
    for x,v in zip(left,m):
        if v>=0:f[x]=right[v]
    rev={l:x for x,l in f.items()}
    from collections import deque
    # In a small fixture the optional packages can saturate the residual
    # graph. Repair an unmatched vertex through optional edges, preserving
    # every observation package and named flag. All actual counts are rechecked.
    repairs=0;maxpath=0;exception_repairs=0
    for start in range(n):
        if start in f:continue
        # At finite small orders the forbidden rectangles may cover all
        # available lines of a point. Permit a bounded, audited exceptional
        # augmenting path only after the strict residual search fails.
        # This is a finite diagnostic, not the asymptotic completion proof.
        for relaxed in (False,True):
            todo=deque([start]);prev={start:None};prevl={};end=None
            while todo and end is None:
                x=todo.popleft()
                for l in sorted(A[x]-locked_lines,key=lambda l:(forbidden(x,l),l)):
                    if l in prevl or (not relaxed and forbidden(x,l)) or sig[l]!=observed_pattern.get(x,0) or point_sig[x]!=image_pattern.get(l,0):continue
                    prevl[l]=x
                    if l not in rev:end=l;break
                    y=rev[l]
                    if y not in core and y not in prev:prev[y]=l;todo.append(y)
            if end is not None:break
        assert end is not None,('immutable core obstructed',start)
        exception_repairs+=int(relaxed)
        steps=0;l=end
        while True:
            x=prevl[l];old=f.get(x);f[x]=l;rev[l]=x;steps+=1
            if old is None:break
            l=old
        repairs+=1;maxpath=max(maxpath,2*steps-1)
    assert all(f[x]==l for x,l in locked.items())
    assert all(sig[l]==observed_pattern.get(x,0) and point_sig[x]==image_pattern.get(l,0) for x,l in f.items())
    print('finite optional repair',repairs,maxpath,'exception repairs',exception_repairs,'final forbidden edges',sum(forbidden(x,l) for x,l in f.items()),'changed optional',sum(f[x]!=l for x,l in optional_before.items()),flush=True)
    assert len(f)==n and len(set(f.values()))==n and all(l in A[x] for x,l in f.items())
    P={l:x for x,l in f.items()}
    idx=[];pN=[0]
    for x in range(n):
        idx.extend(P[l] for l in sorted(A[x]));pN.append(len(idx))
    N=csr_matrix((np.ones(len(idx),dtype=np.int64),idx,pN),shape=(n,n))
    high_loss=max(q+1-sum(f[a] in A[x] for a in A[y]) for x,y in high_tests)
    low_count=max(sum(f[a] in A[x] for a in A[y]) for x,y in tests)
    assert 0<=high_loss<=2*(len(rules)+len(cubic)+len(probes)*(H+2)+30)
    assert low_count<=2*(len(rules)+len(cubic)+len(probes)*(H+2)+30)
    print(s,'high two-step loss',high_loss,'maximum forbidden test paths',low_count,flush=True)
    def final_mul(V,T=False):
        # Sparse exact signed multi-limb multiplication. Two limbs
        # suffice for most centered vectors; the fallback handles any
        # larger integer without assuming a signed int64 quotient.
        limb=2**32
        B=N.T if T else N
        Q,R=V//limb,V%limb
        if (q+1)*max(abs(int(x)) for x in Q.flat)<2**63:
            return (B@Q.astype(np.int64)).astype(object)*limb+(B@R.astype(np.int64)).astype(object)
        A=abs(V.astype(object));sgn=np.where(V<0,-1,1)
        out=np.zeros(V.shape,dtype=object);scale=1
        while np.any(A):
            digit=(A%limb*sgn).astype(np.int64)
            assert (q+1)*limb<2**63
            out+=(B@digit).astype(object)*scale
            A//=limb;scale*=limb
        return out
    def centered_step(V,h):
        return final_mul(V) if (V.dtype==object or n*s**h>=2**63) else N@V
    def raw_step(V,h):
        assert h>=1
        if V.dtype!=object and (q+1)*int(np.max(np.abs(V)))<2**63:return N@V
        return final_mul(V)
    # Exact rational squared norm of every row-concentration error.
    from fractions import Fraction
    losses=[q+1-sum(f[a] in A[x] for a in A[f[y]]) for x,y in rules]
    assert all(0 <= lost <= 2*(len(rules)+len(cubic)+len(probes)*(H+2)) for lost in losses)
    e2=max(Fraction(2*l,q) for l in losses)
    c2=Fraction(0);cubic_defect=Fraction(0)
    for z,j,_,_ in cubic:
        v=np.zeros(n,dtype=np.int64);v[j]=1
        v=N@v; v=N@v
        # Directly count the two retained Baer subsets in the actual matching.
        BP,BL=next((bp,bl) for x,y,bp,bl in cubic if (x,y)==(z,j))
        first={P[l] for l in A[z]} & BP
        second={f[a] for a in A[f[j]]} & BL
        retained=sum(len(A[a]&second) for a in first)
        uzj2=Fraction(n*int(v[z])-(q+1)**2,n*q)
        c2=max(c2,uzj2**2)
        v=N@v
        assert int(v[z])>=retained
        assert retained>=(q+s+1)*(s+1)-((q+s+1-len(first))+(q+s+1-len(second)))*(s+1)
        uzj3=Fraction(n*int(v[z])-(q+1)**3,n*s**3)
        defect=2*(Fraction(n-1,n)-uzj3)
        assert defect>=0
        cubic_defect=max(cubic_defect,defect)
    # A row error is a sum of at most H individual projection,
    # cubic, or entrywise errors. Cauchy-Schwarz gives this
    # enlarged exact square bound on every isolated entry.
    tol2=(H+2)**2*max(e2,c2,cubic_defect,Fraction(1,q))
    min_spike=Fraction(1); max_other=Fraction(0)
    for a,b,h,rev in probes:
        assert f[b] in A[a]
        V=np.zeros((n,2),dtype=np.int64); V[a,0]=V[b,1]=n;V-=1
        for ell in range(1,H+1):
            V=centered_step(V,ell)
            entries=[Fraction(int(V[a,1]),n*s**ell),
                     Fraction(int(V[b,0]),n*s**ell)]
            for r,val in enumerate(entries):
                desired=Fraction(n-1,n) if ell==h and r==rev else 0
                assert (val-desired)**2<=tol2
                if ell==h and r==rev: min_spike=min(min_spike,val)
                else: max_other=max(max_other,abs(val))
    print(s,H,'probes',len(probes),'max projection loss',max(losses),
          'min spike',float(min_spike),'max other',float(max_other),
          'exact max cubic row defect',cubic_defect,flush=True)

    # Two absolute negative probes in THIS SAME matching.
    for mode,flip,i,j,z,w,zz,ww,AL,B,C,D,E,F,x,yl,x2,yl2,xc,xd,La,Lb,ka,kb,Ta,Tb in families:
        assert (f[j] in A[i]) == (not flip) and (f[i] in A[j]) == bool(flip)
        # Check the signed substitutions and exact square identities as vectors.
        us=[];vs=[]
        for obsx,R in [(i,z),(j,zz)]:
            u=np.zeros(n,dtype=np.int64)
            for a in range(n):
                u[a]=int(f[a] in A[obsx])-int(a in A[f[R]])
            assert u.sum()==0
            ei=np.zeros(n,dtype=np.int64);ei[obsx]=1
            er=np.zeros(n,dtype=np.int64);er[R]=1
            assert np.array_equal((N.T@(N.T@ei)),np.ones(n,dtype=np.int64)+q*er+N.T@u)
            us.append(u)
        for y,S in [(i,ww),(j,w)]:
            v=np.zeros(n,dtype=np.int64)
            for a in range(n):
                v[a]=int(a in A[f[y]])-int(f[a] in A[S])
            assert v.sum()==0
            ey=np.zeros(n,dtype=np.int64);ey[y]=1
            es=np.zeros(n,dtype=np.int64);es[S]=1
            assert np.array_equal(N@(N@ey),np.ones(n,dtype=np.int64)+q*es+N@v)
            vs.append(v)
        assert [int(us[0][x]),int(us[1][x]),int(vs[0][P[yl]]),int(vs[1][P[yl]])]==[-1,0,0,-1]
        assert all(u[x2]==0 for u in us) and all(v[P[yl2]]==0 for v in vs)
        # Reference square tests are low; the high columns are pencil
        # approximations and the high rows are line approximations.
        for p,L in [(z,D),(z,F),(zz,D),(zz,F)]:
            assert sum(f[a] in A[p] for a in A[L])<=len(tests)+30
        assert [int(us[r][S]) for r in (0,1) for S in (ww,w)]==[0,0,0,1]
        # Independently check the cubic raw incidence bound used in
        # the new sixth estimate, not merely the final scaled entry.
        rowrefs=(z,zz); colrefs=(ww,w)
        for R,L in [(z,La),(zz,Lb)]:
            Rset={a for a in range(n) if f[a] in A[R]}
            defect=len(Rset-A[L])
            for v in vs:
                for b in np.flatnonzero(v):
                    image={f[a] for a in A[f[b]]}
                    raw3=sum(len(A[a]&image) for a in Rset)
                    assert raw3<=(2+defect)*(q+1)
        for S,center in [(ww,xd),(w,xc)]:
            Sset={f[a] for a in A[f[S]]}
            defect=len(Sset-A[center])
            for u in us:
                for a in np.flatnonzero(u):
                    pre={b for b in range(n) if f[b] in A[a]}
                    raw3=sum(len(A[b]&Sset) for b in pre)
                    assert raw3<=(2+defect)*(q+1)
        # Verify the stronger reference cube cancellation and both
        # concentrated-square chains by physical counts, then exact
        # rational U^4 error comparisons. No float threshold is used.
        from fractions import Fraction
        row_refs=[(z,La,ka),(zz,Lb,kb)]
        col_refs=[(ww,xd,Tb),(w,xc,Ta)]
        cache={}
        def centered_basis(b,h):
            if b not in cache:
                v=np.full(n,-1,dtype=np.int64);v[b]=n-1
                cache[b]=[v]
            while len(cache[b])<=h:
                cache[b].append(centered_step(cache[b][-1],len(cache[b])))
            return cache[b][h]
        def rawpow(a,b,h):
            v=int(centered_basis(b,h)[a])+(q+1)**h
            assert v%n==0
            return v//n
        def center(a,b,h):
            return Fraction(int(centered_basis(b,h)[a]),n*s**h)
        for Ra,L,ka0 in row_refs:
            RS={a for a in range(n) if f[a] in A[Ra]}
            assert f[ka0]==L
            for Sb,xc0,T in col_refs:
                CS={f[a] for a in A[f[Sb]]}
                assert f[xc0]==T
                assert xc0 not in RS and L not in CS and xc0 not in A[L]
                er=len(RS-A[L]); ec=len(CS-A[xc0])
                raw=sum(len(A[a]&CS) for a in RS)
                assert raw==rawpow(Ra,Sb,3)
                assert abs(raw-(q+1))<=2*(er+ec)+er*ec
                for a in set(np.flatnonzero(us[0]))|set(np.flatnonzero(us[1])):
                    assert (center(a,Sb,4)-center(a,xc0,2))**2<=Fraction(2*ec,q)
                for b in set(np.flatnonzero(vs[0]))|set(np.flatnonzero(vs[1])):
                    assert (center(Ra,b,4)-center(ka0,b,2))**2<=Fraction(2*er,q)
        for a,L in [(xc,D),(xd,F),(z,La),(zz,Lb)]:
            assert (a,L) in high_tests
        if mode==7:
            for a,L in [(x,Ta),(x2,Tb),(ka,yl),(kb,yl2)]:
                assert (a,L) in high_tests
            assert all(u[xc]==u[xd]==0 for u in us)
            assert all(v[ka]==v[kb]==0 for v in vs)
        # Verify reference U4 via both exact square substitutions;
        # and the ordinary new cubic bounds used at m=4.
        xp,lp=downstream[i,j]
        assert all(u[p]==0 for p in xp for u in us) if mode in (5,9,12,14,16,18,19) else True
        assert all(v[P[l]]==0 for l in lp for v in vs) if mode in (5,9,12,14,16,18,19) else True
        for R,L,k0 in row_refs:
            RS={p for p in range(n) if f[p] in A[R]}
            e=np.array([int(p in RS)-int(p in A[L]) for p in range(n)],dtype=np.int64)
            for S,c0,T in col_refs:
                CS={f[a] for a in A[f[S]]}
                d=np.array([int(f[p] in CS)-int(f[p] in A[c0]) for p in range(n)],dtype=np.int64)
                assert sum(e)==sum(d)==0 and k0!=c0
                dot=lambda a,b:sum(int(x)*int(y) for x,y in zip(a,b))
                lead=Fraction(-1,n)
                want=lead+Fraction(int((N.T@e)[c0])+int((N@d)[k0]),q)+Fraction(dot(e,N@(N@d)),q*q)
                assert center(R,S,4)==want
                c2=downstream[i,j][0][int(S==ww)]
                row2=downstream[i,j][1][int(R==zz)]
                k2=P[row2]
                assert k0 not in A[f[c0]]
                assert e[c2]==0 and d[k2]==0,(mode,flip,e[c2],d[k2])
                # U5 uses U^3 between concentrated squares, with
                # two bounded centered middle substitutions.
                term=dot(e,N@(N@(N@d)))
                want5=center(k0,c0,1)
                want5+=Fraction(int((N.T@(N.T@e))[c0])+int((N@(N@d))[k0]),s*q)
                want5+=Fraction(term,q*s**3)
                assert center(R,S,5)==want5
                assert k0!=c2 and k0 not in A[f[c0]]
                # Exact centered sixth reference (two concentrated squares).
                want6=center(k0,c0,2)
                want6+=Fraction(int((N.T@(N.T@(N.T@e)))[c0])+int((N@(N@(N@d)))[k0]),s**4)
                want6+=Fraction(dot(e,N@(N@(N@(N@d)))),q*s**4)
                assert center(R,S,6)==want6
                # Entrywise O(q^-1) of U²_{k0,c0} follows from its
                # next concentrated square and k0!=c2.
                Cnext={f[a] for a in A[T]}
                dc=np.array([int(f[p] in Cnext)-int(f[p] in A[c2]) for p in range(n)],dtype=np.int64)
                assert center(k0,c0,2)==Fraction(-1,n)+Fraction(int((N@dc)[k0]),q)
                assert abs(int((N@dc)[k0]))<=sum(abs(int(z)) for z in dc)
                # Seventh reference; check the stronger vanishing geometry.
                c3=third[i,j][0][int(S==ww)]
                k3=P[third[i,j][1][int(R==zz)]]
                assert e[c3]==d[k3]==dc[k2]==0,(mode,flip,e[c3],d[k3],dc[k2])
                assert k0 not in A[f[c2]],(mode,flip,"unwanted k1-p2 incidence")
                want7=center(k0,c0,3)
                want7+=Fraction(int((N.T@(N.T@(N.T@(N.T@e))))[c0])+int((N@(N@(N@(N@d))))[k0]),s**5)
                want7+=Fraction(dot(e,N@(N@(N@(N@(N@d))))),q*s**5)
                assert center(R,S,7)==want7
                assert center(k0,c0,3)==center(k0,c2,1)+Fraction(int((N@(N@dc))[k0]),s**3)
                # Exact eighth reference identity; its central fourth power is
                # suppressed by the nonincident earlier row/column square.
                want8=center(k0,c0,4)
                want8+=Fraction(int((N.T@(N.T@(N.T@(N.T@(N.T@e)))))[c0])+int((N@(N@(N@(N@(N@d)))))[k0]),s**6)
                want8+=Fraction(dot(e,N@(N@(N@(N@(N@(N@d)))))),q*s**6)
                assert center(R,S,8)==want8
                assert center(k0,c0,4)==center(k0,c2,2)+Fraction(int((N@(N@(N@dc)))[k0]),s**4)
                assert k2!=c2
                # Ninth reference identity with the second-layer symmetric expansion.
                def power(v,h,T=False):
                    for j in range(h):
                        B=N.T if T else N
                        if v.dtype!=object and (q+1)*int(np.max(np.abs(v)))<2**63:v=B@v
                        else:v=final_mul(v,T)
                    return v
                want9=center(k0,c0,5)+Fraction(int(power(e,6,True)[c0])+int(power(d,6)[k0]),s**7)+Fraction(dot(e,power(d,7)),q*s**7)
                assert center(R,S,9)==want9
                e2=np.array([int(f[p] in A[k0])-int(p in A[row2]) for p in range(n)],dtype=np.int64)
                assert e2.sum()==0
                w5=center(k2,c2,1)+Fraction(int(power(e2,2,True)[c2])+int(power(dc,2)[k2]),s**3)+Fraction(dot(e2,power(dc,3)),q*s**3)
                assert w5==center(k0,c0,5)
                assert k2 not in A[f[c2]]
                assert e2[c3]==dc[k3]==0,(mode,flip,e2[c3],dc[k3])
                c4=fourth[i,j][0][int(S==ww)];k4=P[fourth[i,j][1][int(R==zz)]]
                assert e[c4]==d[k4]==0,(mode,flip,e[c4],d[k4])
                # Tenth reference and central sixth cancellation.
                want10=center(k0,c0,6)+Fraction(int(power(e,7,True)[c0])+int(power(d,7)[k0]),s**8)+Fraction(dot(e,power(d,8)),q*s**8)
                assert center(R,S,10)==want10
                w6=center(k2,c2,2)+Fraction(int(power(e2,3,True)[c2])+int(power(dc,3)[k2]),s**4)+Fraction(dot(e2,power(dc,4)),q*s**4)
                assert w6==center(k0,c0,6)
                assert k2!=c3
                # Eleventh reference, the central seventh, and nested third layer.
                want11=center(k0,c0,7)+Fraction(int(power(e,8,True)[c0])+int(power(d,8)[k0]),s**9)+Fraction(dot(e,power(d,9)),q*s**9)
                assert center(R,S,11)==want11
                w7=center(k2,c2,3)+Fraction(int(power(e2,4,True)[c2])+int(power(dc,4)[k2]),s**5)+Fraction(dot(e2,power(dc,5)),q*s**5)
                assert w7==center(k0,c0,7)
                row3=third[i,j][1][int(R==zz)]
                e3=np.array([int(f[p] in A[k2])-int(p in A[row3]) for p in range(n)],dtype=np.int64)
                T3=f[c2]
                C3={f[a] for a in A[T3]}
                d3=np.array([int(f[p] in C3)-int(f[p] in A[c3]) for p in range(n)],dtype=np.int64)
                assert e3.sum()==d3.sum()==0
                assert k3 not in A[f[c2]] and e3[c3]==0,(mode,flip,"row third",e3[c3])
                assert k2 not in A[f[c3]] and d3[k3]==0,(mode,flip,"col third",d3[k3])
                assert center(k2,c2,3)==center(k3,c2,1)+Fraction(int(power(e3,2,True)[c2]),s**3)
                assert center(k2,c2,3)==center(k2,c3,1)+Fraction(int(power(d3,2)[k2]),s**3)
                if mode!=12 or S==ww:assert e2[c4]==0,(mode,flip,"e2 fourth",e2[c4])
                if mode!=12 or R==zz:assert dc[k4]==0,(mode,flip,"d2 fourth",dc[k4])
                c5=fifth[i,j][0][int(S==ww)];k5=P[fifth[i,j][1][int(R==zz)]]
                if mode!=14 or S==ww:assert e[c5]==0
                if mode!=14 or R==zz:assert d[k5]==0

                # Twelfth reference and nested central eighth / third-layer fourth.
                assert e2[c4]==dc[k4]==0,(mode,flip,"fourth real cross",e2[c4],dc[k4])
                assert e[c5]==d[k5]==0,(mode,flip,"fifth real cross",e[c5],d[k5])
                want12=center(k0,c0,8)+Fraction(int(power(e,9,True)[c0])+int(power(d,9)[k0]),s**10)+Fraction(dot(e,power(d,10)),q*s**10)
                assert center(R,S,12)==want12
                w8=center(k2,c2,4)+Fraction(int(power(e2,5,True)[c2])+int(power(dc,5)[k2]),s**6)+Fraction(dot(e2,power(dc,6)),q*s**6)
                assert w8==center(k0,c0,8)
                w4=Fraction(-1,n)+Fraction(int(power(e3,1,True)[c3])+int(power(d3,1)[k3]),s**2)+Fraction(dot(e3,power(d3,2)),q*s**2)
                assert w4==center(k2,c2,4)
                assert k3!=c3
                c6=sixth[i,j][0][int(S==ww)];k6=P[sixth[i,j][1][int(R==zz)]]
                assert k3 not in A[f[c3]],(mode,flip,"nested thirteenth nonincidence")
                if mode!=12 or S==ww:assert e3[c4]==0,(mode,flip,"third layer e3",e3[c4])
                if mode!=12 or R==zz:assert d3[k4]==0,(mode,flip,"third layer d3",d3[k4])
                if mode not in (12,14) or S==ww:assert e2[c5]==0,(mode,flip,"e2 fifth",e2[c5])
                if mode not in (12,14) or R==zz:assert dc[k5]==0,(mode,flip,"d2 fifth",dc[k5])
                if mode not in (12,14,16) or S==ww:assert e[c6]==0,(mode,flip,"outer e sixth",e[c6])
                if mode not in (12,14,16) or R==zz:assert d[k6]==0,(mode,flip,"outer d sixth",d[k6])
                want13=center(k0,c0,9)+Fraction(int(power(e,10,True)[c0])+int(power(d,10)[k0]),s**11)+Fraction(dot(e,power(d,11)),q*s**11)
                assert center(R,S,13)==want13
                w9=center(k2,c2,5)+Fraction(int(power(e2,6,True)[c2])+int(power(dc,6)[k2]),s**7)+Fraction(dot(e2,power(dc,7)),q*s**7)
                assert w9==center(k0,c0,9)
                w5=center(k3,c3,1)+Fraction(int(power(e3,2,True)[c3])+int(power(d3,2)[k3]),s**3)+Fraction(dot(e3,power(d3,3)),q*s**3)
                assert w5==center(k2,c2,5)
                # Fourteenth reference: nested sixth, with all third-row/column
                # low two-step rectangles protected, especially the real cubic.
                raw=rawpow(k3,c3,2)
                assert (k3,f[c3]) in tests
                assert raw==sum(f[a] in A[k3] for a in A[f[c3]])
                assert raw<=low_count
                assert e3[c4]==d3[k4]==e2[c5]==dc[k5]==e[c6]==d[k6]==0
                want14=center(k0,c0,10)+Fraction(int(power(e,11,True)[c0])+int(power(d,11)[k0]),s**12)+Fraction(dot(e,power(d,12)),q*s**12)
                assert center(R,S,14)==want14
                w10=center(k2,c2,6)+Fraction(int(power(e2,7,True)[c2])+int(power(dc,7)[k2]),s**8)+Fraction(dot(e2,power(dc,8)),q*s**8)
                assert w10==center(k0,c0,10)
                w6=center(k3,c3,2)+Fraction(int(power(e3,3,True)[c3])+int(power(d3,3)[k3]),s**4)+Fraction(dot(e3,power(d3,4)),q*s**4)
                assert w6==center(k2,c2,6)
                # Fifteenth reference: nested cubic controlled by the cross-class lemma.
                c7=seventh[i,j][0][int(S==ww)];k7=P[seventh[i,j][1][int(R==zz)]]
                assert e3[c5]==d3[k5]==e2[c6]==dc[k6]==e[c7]==d[k7]==0,(mode,flip,"fifteenth reference reservations",e3[c5],d3[k5],e2[c6],dc[k6],e[c7],d[k7])
                RS3={a for a in range(n) if f[a] in A[k3]};CS3={f[a] for a in A[f[c3]]}
                row_real=mode==12 and R==z;col_real=mode==12 and S==w
                if row_real:RP,RL=planes[2*flip+1];RR=RP
                else:L4=f[k4];RR=A[L4]
                if col_real:CP,CL=planes[2*flip];CC=CL
                else:CC=A[c4]
                extraR=RS3-RR;extraC=CS3-CC;e0=len(extraR);f0=len(extraC)
                raw=rawpow(k3,c3,3);assert raw==sum(len(A[a]&CS3) for a in RS3)
                assert sum(len(A[a]&extraC) for a in extraR)**2<=e0*(sum(len(A[a]&extraC) for a in extraR)+f0*(f0-1))
                from math import isqrt
                rt=isqrt(e0)+int(isqrt(e0)**2<e0)
                if row_real and col_real:
                    aa=len(extraR&CP);bb=len(extraC&RL);baseline=q+s+1
                    assert baseline-2*s-e0-f0<=raw<=baseline+2*e0+f0+s*(aa+bb)+f0*rt
                elif col_real:
                    assert L4 not in CL and L4 not in CS3;aa=len(extraR&CP);baseline=q+s+1
                    assert baseline-2*s-e0-f0<=raw<=baseline+2*e0+f0+s*aa+f0*rt
                elif row_real:
                    assert c4 not in RP and c4 not in RS3;bb=len(extraC&RL);baseline=q+s+1
                    assert baseline-2*s-e0-f0<=raw<=baseline+2*e0+f0+s*bb+f0*rt
                else:
                    assert c4 not in A[L4] and c4 not in RS3 and L4 not in CS3
                    assert q+1-e0-f0<=raw<=q+1+2*e0+f0+f0*rt
                want15=center(k0,c0,11)+Fraction(int(power(e,12,True)[c0])+int(power(d,12)[k0]),s**13)+Fraction(dot(e,power(d,13)),q*s**13)
                assert center(R,S,15)==want15
                w11=center(k2,c2,7)+Fraction(int(power(e2,8,True)[c2])+int(power(dc,8)[k2]),s**9)+Fraction(dot(e2,power(dc,9)),q*s**9)
                assert w11==center(k0,c0,11)
                w7=center(k3,c3,3)+Fraction(int(power(e3,4,True)[c3])+int(power(d3,4)[k3]),s**5)+Fraction(dot(e3,power(d3,5)),q*s**5)
                assert w7==center(k2,c2,7)






        for c0,T,new in [(xc,Ta,xp[0]),(xd,Tb,xp[1])]:
            Cset={f[a] for a in A[T]}
            defect=len(Cset-A[new])
            for u in us:
                for a in np.flatnonzero(u):
                    Rset={b for b in range(n) if f[b] in A[a]}
                    raw=sum(len(A[b]&Cset) for b in Rset)
                    assert raw==rawpow(a,c0,3) and raw<=(2+defect)*(q+1)
        for k0,Lnew in [(ka,lp[0]),(kb,lp[1])]:
            Rset={a for a in range(n) if f[a] in A[k0]}
            defect=len(Rset-A[Lnew])
            for v in vs:
                for b in np.flatnonzero(v):
                    Cset={f[a] for a in A[f[b]]}
                    raw=sum(len(A[a]&Cset) for a in Rset)
                    assert raw==rawpow(k0,b,3) and raw<=(2+defect)*(q+1)
        # Audit geometry, not merely observed signs or approximate powers.
        for rr,R in enumerate(rowrefs):
            for tt,S in enumerate(colrefs):
                c0=(xd,xc)[tt]; k0=(ka,kb)[rr]
                for a in np.flatnonzero(us[rr]):
                    intentional=mode==7 and ((a==x and tt==1) or (a==x2 and tt==0))
                    assert ((a,f[c0]) in high_tests)==intentional
                    if not intentional:assert (a,f[c0]) in tests
                for b in np.flatnonzero(vs[tt]):
                    intentional=mode==7 and ((b==P[yl] and rr==0) or (b==P[yl2] and rr==1))
                    assert ((k0,f[b]) in high_tests)==intentional
                    if not intentional:assert (k0,f[b]) in tests
        xp3,lp3=third[i,j]
        assert [int(us[0][xp3[0]]),int(us[1][xp3[0]]),int(vs[0][P[lp3[0]]]),int(vs[1][P[lp3[0]]])]==([-1,0,0,-1] if mode==9 else [0,0,0,0])
        assert all(u[xp3[1]]==0 for u in us) and all(v[P[lp3[1]]]==0 for v in vs)
        xp4,lp4=fourth[i,j]
        assert [int(us[0][xp4[0]]),int(us[1][xp4[0]]),int(vs[0][P[lp4[0]]]),int(vs[1][P[lp4[0]]])]==([-1,0,0,-1] if mode==12 else [0,0,0,0])
        assert all(u[xp4[1]]==0 for u in us)
        assert all(v[P[lp4[1]]]==0 for v in vs)
        xp5,lp5=fifth[i,j]
        assert [int(us[0][xp5[0]]),int(us[1][xp5[0]]),int(vs[0][P[lp5[0]]]),int(vs[1][P[lp5[0]]])]==([-1,0,0,-1] if mode==14 else [0,0,0,0])
        assert all(u[xp5[1]]==0 for u in us) and all(v[P[lp5[1]]]==0 for v in vs)
        xp6,lp6=sixth[i,j]
        assert [int(us[0][xp6[0]]),int(us[1][xp6[0]]),int(vs[0][P[lp6[0]]]),int(vs[1][P[lp6[0]]])]==([-1,0,0,-1] if mode==16 else [0,0,0,0])
        assert all(u[xp6[1]]==0 for u in us) and all(v[P[lp6[1]]]==0 for v in vs)
        xp7,lp7=seventh[i,j]
        assert [int(us[0][xp7[0]]),int(us[1][xp7[0]]),int(vs[0][P[lp7[0]]]),int(vs[1][P[lp7[0]]])]==([-1,0,0,-1] if mode==18 else [0,0,0,0])
        assert all(u[xp7[1]]==0 for u in us) and all(v[P[lp7[1]]]==0 for v in vs)
        xp8,lp8=eighth[i,j]
        assert [int(us[0][xp8[0]]),int(us[1][xp8[0]]),int(vs[0][P[lp8[0]]]),int(vs[1][P[lp8[0]]])]==([-1,0,0,-1] if mode==19 else [0,0,0,0])
        assert all(u[xp8[1]]==0 for u in us) and all(v[P[lp8[1]]]==0 for v in vs)

        # Exact centered expansion for all fifteen reference powers.
        dot=lambda x,y:sum(int(a)*int(b) for a,b in zip(x,y))
        for tt,t in enumerate((i,j)):
            S=colrefs[tt];v=vs[tt].copy();v=raw_step(v,1)
            for m in range(1,16):
                v=raw_step(v,m+1);vnext=raw_step(v,m+2)
                rs=centered_basis(S,m);rsnext=centered_basis(S,m+1)
                obs=centered_basis(t,m+4)
                for rr,r in enumerate((i,j)):
                    R=rowrefs[rr]
                    lhs=int(obs[r])
                    rhs=q*q*int(rs[R])
                    rhs+=q*(dot(us[rr],rsnext)+n*int(v[R]))
                    rhs+=n*dot(us[rr],vnext)
                    assert lhs==rhs,(mode,flip,m,rr,tt)
        V=np.zeros((n,2),dtype=np.int64);V[i,0]=V[j,1]=n;V-=1
        for h in range(1,20):
            V=centered_step(V,h)
            raw=[[int(v) for v in row] for row in V[[i,j]]]
            first=[[1,0],[1,1]] if flip else [[1,1],[0,1]]
            penalty=[[0,-2],[0,0]]
            lead={1:first,2:[[0,0],[0,0]],3:[[1,0],[0,1]],4:[[0,0],[0,0]],5:penalty if mode in (5,9,12,14,16,18,19) else [[0,0],[0,0]],6:[[0,0],[0,0]],7:penalty if mode==7 else [[0,0],[0,0]],8:[[0,0],[0,0]],9:penalty if mode==9 else [[0,0],[0,0]],10:[[0,0],[0,0]],11:[[0,0],[0,0]],12:penalty if mode==12 else [[0,0],[0,0]],13:[[0,0],[0,0]],14:penalty if mode==14 else [[0,0],[0,0]],15:[[0,0],[0,0]],16:penalty if mode==16 else [[0,0],[0,0]],17:[[0,0],[0,0]],18:penalty if mode==18 else [[0,0],[0,0]],19:penalty if mode==19 else [[0,0],[0,0]]}[h]
            vals=[[Fraction(raw[x][y],n*s**h) for y in (0,1)] for x in (0,1)]
            for x in (0,1):
                for y in (0,1):
                    assert abs(vals[x][y]-Fraction(lead[x][y],s))<=Fraction(80,q)
            if h in (5,6,7,8,9,10,11,12,13,14,15,16,17,18,19):print(s,mode,flip,'absolute lag',h,[[float(s*v) for v in row] for row in vals],flush=True)

if __name__=='__main__':
    import sys
    fixture(int(sys.argv[2]) if len(sys.argv)>2 else 13,19,int(sys.argv[1]) if len(sys.argv)>1 else 120)
    print("one exact finite matching, sixteen signed penalty blocks and thirty-four signed probes: PASS")
