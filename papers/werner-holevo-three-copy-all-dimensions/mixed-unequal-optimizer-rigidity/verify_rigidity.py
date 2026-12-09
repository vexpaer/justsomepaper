"""Strict, exact perturbation-margin audit for both preceding value proofs."""
import gzip,importlib,json,os,subprocess,sys
from fractions import Fraction as F
from pathlib import Path

HERE=Path(__file__).resolve().parent
def name(d):
    assert d in (3,4)
    return 'mixed-fourth-qutrit' if d==3 else 'mixed-fourth-ququart'

def child(d,shard,work):
    import numpy as np
    from flint import fmpq_mat,nmod_mat
    sys.path.insert(0,str(work))
    P=importlib.import_module('portable_d3' if d==3 else 'portable_pencil')
    C=importlib.import_module('portable_chart')
    V=importlib.import_module('verify_coverage')
    assert __debug__ and V.N==8
    def exec_exact(filename,old,new,args):
        f=work/filename
        src=f.read_text()
        assert src.count(old)==1
        sys.argv=[str(f),*map(str,args)]
        exec(compile(src.replace(old,new),str(f),'exec'),
             {'__name__':'__main__','__file__':str(f)})
    if shard:
        for a,b,l,h in V.pieces[shard-1]:
            exec_exact('portable_integer_cover.py','return 2*F(dev,aD*wD*T*T)<=eta',
                       'return 2*F(dev,aD*wD*T*T)<eta',[V.fn(a),V.fn(b),l,h])
        return

    def pd(H):
        H=H.tolist()
        for i in range(len(H)):
            pivot=H[i][i]
            if pivot<=0:return False
            for j in range(i+1,len(H)):
                q=H[i][j]/pivot
                for k in range(j,len(H)):H[j][k]-=q*H[i][k]
        return True

    p=1000000007
    def evmod(M,y):
        z=y.numerator*pow(y.denominator,-1,p)%p
        v=np.zeros(M.shape[1:],dtype=np.int64)
        for a in M[::-1]:v=(v*z+a)%p
        return v

    B=C.bench_poly()
    for q in range(16):
        sel=tuple(i for j,i in enumerate((0,1,2,4))if q>>j&1)
        F0=P.interpolation(lambda y:P.newton_i(3,sel,y),7)
        C.vanish(F0[:,:,None],B)
    print('All sixteen low-site Newton probes lie in the benchmark annihilator',flush=True)
    core=np.load(P.Root/'core.npy')
    C.vanish(C.COM.T[None,:,:],B)
    C.vanish(core[:,1,:,None],B)
    C.vanish(core[:,0,:,None],B)
    seen=set()
    for b in range(d+1,20):
        fn=V.fn(b)
        data=json.loads(gzip.decompress(Path(fn).read_bytes())); y=F(data['y'])
        raw,_,A=C.read(dict(data,y='0'))
        sys.argv=[fn,fn]
        importlib.import_module('verify_portable_point').verify(fn)
        for k,H in data['H'].items():
            assert pd(fmpq_mat(H)),(b,k,'strict Gram')
            if k not in seen:
                Q=raw[k]
                C.vanish(Q.reshape(len(Q),P.m,-1),B)
                seen.add(k)
        rows=data['rows'];comp=sorted(set(range(P.m))-set(rows))
        assert nmod_mat(evmod(A[:,rows,:],y).tolist(),p).det()!=0,(b,'selected columns')
        assert nmod_mat(evmod(B[:,:,comp],y).tolist(),p).det()!=0,(b,'complement')
        print('Exact strict direct witness',d,b,flush=True)
    exec_exact('portable_interp.py','return a<1 and b<1 and a+c<=1',
               'return a<1 and b<1 and a+c<1',[V.fn(0),V.fn(513)])

def run(d,i):
    assert 0<=i<8
    base=HERE.parent
    work=base/name(d)
    env=dict(os.environ)
    paths=[str(work),str(base/'mixed-three'),str(base/'mixed-ppt-heterogeneous')]
    env.update(PYTHONPATH=os.pathsep.join(paths+[env.get('PYTHONPATH','')]),OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    if not (work/'portable-d3'/'groups.json').exists() and not (work/'portable-d4'/'groups.json').exists():
        p=work/('portable_d3.py' if d==3 else 'portable_pencil.py')
        subprocess.run([sys.executable,str(p)],cwd=work,env=env,check=True)
    subprocess.run([sys.executable,str(Path(__file__).resolve()),'--child',str(d),str(i),str(work)],
                   cwd=work,env=env,check=True)
    print('Verified strict rigidity margin for dimension',d,'shard',i,flush=True)

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='--child':
        child(int(sys.argv[2]),int(sys.argv[3]),Path(sys.argv[4]))
    elif len(sys.argv)==3:
        run(int(sys.argv[1]),int(sys.argv[2]))
    else:
        assert len(sys.argv)==1
        for d in (3,4):
            for i in range(8):run(d,i)
