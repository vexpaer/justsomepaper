"""Construct the exact, y-polynomial five-factor moment pencil for d=3."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from functools import lru_cache
from math import lcm,prod
from fractions import Fraction as F
import numpy as np
import json,tarfile
from flint import fmpq_mat,fmpq
from verify_mixed5_aniso_limit import S,reps,ix,canon,compose,labels,m,ia,ib,ic,O,routes
from verify_mixed_three import P,local,cyc,inv,mul
# The proof checker needs only these explicit benchmark families, not
# the symbolic nullspace discovery used to choose the supplied vectors.
lev=(3,2,2,1,1)
families=[]
for u in range(5):
    sites=[i for i in range(5)if i!=u]
    for z in range(1,4):
        pairs=((sites[0],sites[z]),tuple(sites[i]for i in range(1,4)if i!=z))
        if sorted(min(lev[a],lev[b])for a,b in pairs)==[1,2]:
            families.append((u,*pairs))
def nabs(L):
    return max(abs(int(np.min(L))),abs(int(np.max(L)))) if L.size else 0

LOW=4
Root=Path(f'portable-d{LOW}')
Root.mkdir(exist_ok=True)
@lru_cache(None)
def kernel_tables():
    out={}
    with tarfile.open(Path(__file__).with_name('compression-kernels.tar.gz'),'r:gz') as tar:
        for e in tar.getmembers():
            assert e.isfile() and '/' not in e.name and e.name not in out
            assert e.size<1_000_000
            out[e.name]=json.loads(tar.extractfile(e).read())
    assert len(out)==432
    return out
def eval_i(sel,kind,t):
    U=np.ones((len(S),1,1),dtype=np.int64)
    table='A' if kind=='LA' else kind
    bound=1
    for i,k in enumerate(sel):
        y=([0,t,t,F(2,LOW-1),F(2,LOW-1)])[i]
        scale=(LOW-1)**2 if i>=3 else 1
        rs=[[[F(q)*scale for q in row]for row in local(y,table,k,p)]for p in P]
        assert all(q.denominator==1 for M in rs for w in M for q in w)
        V=np.asarray([[[int(q)for q in row]for row in M]for M in rs],dtype=np.int64)[labels[:,i]]
        bound*=nabs(V)
        assert 40*len(S)*bound<2**62,('raw overflow bound',sel,kind,t)
        n=U.shape[1];q=V.shape[1]
        U=np.einsum('pij,pkl->pikjl',U,V).reshape(len(S),n*q,n*q)
    U=U+U.transpose(0,2,1)
    A=np.zeros((m,U.shape[1],U.shape[2]),dtype=np.int64)
    if kind=='LA':
        np.add.at(A,O,-2*U)
        for route in routes:np.add.at(A,route,3*U)
    else:np.add.at(A,O,U)
    return A
@lru_cache(None)
def vand(deg):
    ts=[(-1)**k*((k+1)//2)for k in range(deg+1)]
    W=fmpq_mat([[t**j for j in range(deg+1)]for t in ts]).inv()
    cd=lcm(*(int(x.denominator)for row in W.tolist()for x in row))
    return ts,cd,np.array([[int(x*cd)for x in row]for row in W.tolist()],dtype=np.int64)
def interpolation(f,deg):
    ts,cd,W=vand(deg)
    A=np.stack([f(t)for t in ts])
    mag=max(abs(int(A.min())),abs(int(A.max())))
    if mag*sum(abs(int(x)) for x in W.flat)<2**63:
        Z=np.tensordot(W,A,axes=1)
        assert np.all(Z%cd==0)
        return Z//cd
    Z=np.tensordot(W.astype(object),A.astype(object),axes=1)
    assert np.all(Z%cd==0)
    return Z//cd

def Kread(kind,sel):
    name=kind+'-'+''.join(map(str,sel))
    rows=kernel_tables()[name+'.json']
    if not rows:return np.zeros((0,0,0),dtype=np.int64)
    degree=max(len(p)for row in rows for p in row)
    out=np.zeros((degree,len(rows),len(rows[0])),dtype=np.int64)
    for i,row in enumerate(rows):
        ss=[[F(w)for w in p]for p in row]
        L=lcm(*(u.denominator for p in ss for u in p))
        for j,p in enumerate(ss):
            for k,t in enumerate(p):out[k,i,j]=int(t*L)
    return out
def sym_convolve(K,A):
    deg=len(A)+2*len(K)-2
    r=K.shape[1]
    assert nabs(K)**2*nabs(A)*K.shape[2]**2*len(A)*len(K)**2<2**62
    Z=np.zeros((deg,m,r,r),dtype=np.int64)
    for i,Ki in enumerate(K):
        for k,Ak in enumerate(A):
            Tmp=np.einsum('ri,pij->prj',Ki,Ak)
            for j,Kj in enumerate(K):
                Z[i+k+j]+=np.einsum('prj,sj->prs',Tmp,Kj)
    used=[j for j,V in enumerate(Z)if np.any(V)]
    if not used:return 0,Z[:0]
    return used[0],Z[used[0]:used[-1]+1]

def trace_data(y):
    t=y+2
    Cs=np.array([cyc(p)for p in P],dtype=np.int64)
    G0=np.array([1,0,0,0,0,0],np.int64)
    Gh=np.array([t**c*y**(3-c)for c in Cs],np.int64)
    Gl=np.array([LOW**(c-1)for c in Cs],np.int64)
    return t,(G0,Gh,Gh,Gl,Gl)
def hist(v):
    a=np.zeros(m,dtype=v.dtype);np.add.at(a,O,v);return a
def moments(y):
    t,G=trace_data(y)
    assert len(S)*max(8*(LOW-1),32*LOW*abs(t))*prod(nabs(g)for g in G)<2**62
    tr=hist(np.prod([G[i][labels[:,i]]for i in range(5)],axis=0))
    orth=hist(np.prod([G[i][compose[ia,labels[:,i]]]for i in range(5)],axis=0))
    anti=hist(np.prod([(G[i]-G[i][compose[ia]])[labels[:,i]]for i in range(5)],axis=0))
    return np.stack([8*(LOW-1)*tr-LOW*t*anti,orth])
def newton_i(probe,sel,y):
    t,G=trace_data(y)
    out=np.zeros(m,dtype=np.int64)
    assert 2**62>6*len(S)*(abs(t+y)+abs(y)+abs(t)+2*(LOW+1))*prod(6*nabs(g)for g in G)
    for p in range(6):
        z=compose[labels,p];r=z[:,probe];W=G[probe]
        if probe==1: v=(t+y)*W[compose[r,ib]]-y*W[r]-t*W[compose[r,ic]]
        else: v=(LOW+1)*W[compose[r,ib]]-W[r]-LOW*W[compose[r,ic]]
        for i in range(5):
            if i!=probe:v*=np.sum(G[i])if i in sel else G[i][z[:,i]]
        out+=hist(v)
    return out

CC0=np.array([[cyc(mul(inv(p),q)) for q in P]for p in P])
EFL=fmpq_mat([[fmpq(1,LOW**(3-int(k)))for k in row]for row in CC0]).inv()
Ed=lcm(*(int(t.denominator) for row in EFL.tolist()for t in row))
EF_LOW=np.array([[int(t*Ed)for t in row]for row in EFL.tolist()])
def benchmark_rows(y):
    A=np.array(reps,dtype=np.int64)
    cc=np.array([[cyc(mul(inv(p),q)) for q in P]for p in P])-1
    E=np.choose(cc,[2*y*y,-2*y-y*y,4+4*y-y*y])
    FF=EF_LOW
    L=FF
    ID=np.eye(6,dtype=np.int64)
    arr=[None,L,E,ID]
    su=np.array([1,1,0,0,0,0])
    # Choose one representative of each independent paired configuration.
    data=np.zeros((4,m),dtype=E.dtype)
    for u,pair0,pair1 in families:
        i0,j0=pair0
        i1,j1=pair1
        partner=(j0 if i0==0 else i0 if j0==0 else j1 if i1==0 else i1)
        cat=0 if u==0 else 1 if u in (1,2) else 2 if partner in (1,2) else 3
        v=(arr[lev[u]]@su)[A[:,u]]
        for i,j in (pair0,pair1):v=v*arr[max(lev[i],lev[j])][A[:,i],A[:,j]]
        data[cat]+=v
    return data

def run():
    packs=[]
    for kind in ('reg','A','B','LA'):
        for a,g,h in product(range(3),combinations_with_replacement(range(3),2),combinations_with_replacement(range(3),2)):
            sel=(a,*g,*h)
            K=Kread(kind,sel)
            if not K.shape[1]:continue
            M=interpolation(lambda t:eval_i(sel,kind,t),4)
            e,C=sym_convolve(K,M)
            if not len(C):continue
            name=kind+'-'+''.join(map(str,sel))
            np.savez_compressed(Root/(name+'.npz'),exp=e,K=K,C=C)
            packs.append((name,kind,sel,e,int(K.shape[1])))
        print(kind,len(packs),flush=True)
    for i in (1,3):
        for flags in product((0,1),repeat=4):
            sel=tuple(j for j,k in zip([p for p in range(5)if p!=i],flags)if k)
            name='newton-'+str(i)+'-'+''.join(map(str,sel))
            C=interpolation(lambda y:newton_i(i,sel,y),7)
            ix0=np.flatnonzero(np.any(C,axis=1))
            if len(ix0):
                e,j=map(int,(ix0[0],ix0[-1]))
                np.savez_compressed(Root/(name+'.npz'),exp=e,C=C[e:j+1,:,None,None])
                packs.append((name,'newton',(i,*sel),e,1))
    np.save(Root/'core.npy',interpolation(moments,7))
    (Root/'groups.json').write_text(json.dumps(packs))
    print('portable groups=',len(packs),flush=True)
if __name__=='__main__':run()
