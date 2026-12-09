"""Exact robust-chart verification for the portable d=3 five-factor pencil.

Floating point only chooses dyadic seeds, safe size proposals, and a candidate
preconditioner during generation. Replay verifies every bound over integers.
"""
from fractions import Fraction as F
from pathlib import Path
import gzip,json,sys
import numpy as np
from flint import fmpq,fmpz_mat,fmpq_mat
from portable_pencil import Root,m,reps,ix,canon,compose,benchmark_rows
COM=np.zeros((m,m),np.int64)
for j,h in enumerate(reps):
    for s in range(6):
        COM[j,ix[canon(tuple(int(compose[s,p])for p in h))]]+=1
        COM[j,ix[canon(tuple(int(compose[p,s])for p in h))]]-=1
from verify_mixed5_aniso_limit import is_psd

def bench_poly():
    a,b,c=map(benchmark_rows,(0,1,-1))
    assert np.all((b-c)%2==0) and np.all((b+c)%2==0)
    return np.stack([a,(b-c)//2,(b+c)//2-a])
def vanish(A,B):
    # A powers x orbit x independent coordinates; B powers x family x orbit.
    # Use FLINT integer multiplication to retain overflow safety.
    dims=(B.shape[1],A.shape[2]); Z=[fmpz_mat(*dims) for _ in range(len(A)+len(B)-1)]
    C=[fmpz_mat([list(map(int,r))for r in a])for a in A]
    D=[fmpz_mat([list(map(int,r))for r in b])for b in B]
    for i,d in enumerate(D):
        for j,c in enumerate(C):Z[i+j]+=d*c
    assert all(z.is_zero()for z in Z)

def read(doc,generate=False):
    # For replay these exact polynomials must be reconstructed, not accepted
    # as external facts. See portable_d3.py and the accompanying group kernels.
    raw=json.loads((Root/'groups.json').read_text())
    E=np.load(Root/'core.npy')
    cs={name:np.load(Root/(name+'.npz'))['C'] for name in doc['H']}
    assert F(doc.get('y','0'))==0
    rr=doc['rows'];cols=[tuple(c)for c in doc['columns']]
    assert len(rr)==len(cols)==454 and len(set(rr))==454
    assert all(0<=i<m for i in rr) and len(set(cols))==454
    gsz=max(max(len(c)for c in cs.values()),len(E))
    def column(k,a,b):
        if k=='eq':
            assert b==0 and 0<=a<=m
            return COM[a][None,:] if a<m else E[:,1,:]
        assert 0<=a<=b<cs[k].shape[2]
        return cs[k][:,:,a,b]*(2 if a!=b else 1)
    A=np.zeros((gsz,m,454),np.int64)
    for j,(k,a,b)in enumerate(cols):
        C=column(k,a,b); A[:len(C),:,j]=C
    Eseen={i for i,t in doc['E']}
    assert len(Eseen)==len(doc['E']) and all(0<=i<=m for i in Eseen)
    if generate:
        H0={k:np.array([[float(F(v))for v in p]for p in r])for k,r in doc['H'].items()}
        L={k:np.linalg.eigvalsh(r)[0]for k,r in H0.items()}
        assert all(x>0 for x in L.values())
        D=2**110
        H={k:[[int(round(F(float(v))*D))for v in row]for row in w]for k,w in H0.items()}
        E0=[[i,int(round(F(v)*D))]for i,v in doc['E']]
        def dyad_floor(z):
            n=int(np.floor(np.log2(z)))
            return F(2)**n
        s=[];S=2**72
        for k,a,b in cols:
            if k=='eq':s.append(S)
            else:s.append(int(dyad_floor(L[k]/(3*len(H[k])))*S))
        assert min(s)>0
        rrscale=A[0,rr,:].astype(float)*np.array([v/S for v in s])[None,:]
        P=np.linalg.inv(rrscale)
        T=2**60
        R=[[int(round(F(float(v))*T))for v in row]for row in P]
        # Certify the tiny complementary 4×4 minor, not a numerical rank.
        B=bench_poly()
        rem=list(sorted(set(range(m))-set(rr)))
        U=np.linalg.inv(B[0][:,rem].astype(float))
        TT=2**60
        RR=[[int(round(F(float(v))*TT))for v in row]for row in U]
        return {'y':'0','H':H,'E':E0,'D':D,'S':S,'s':s,'T':T,'R':R,'TT':TT,'RR':RR,'rows':rr,'columns':doc['columns']}
    return cs,E,A

def verify(doc,make=False):
    cs,E,A=read(doc)
    D,S,T,TT=map(int,(doc['D'],doc['S'],doc['T'],doc['TT']))
    assert min(D,S,T,TT)>0
    rr=doc['rows'];cols=[tuple(c)for c in doc['columns']]
    s=[int(v)for v in doc['s']]
    assert min(s)>0 and len(s)==454
    assert all(len(r)==454 for r in doc['R']) and len(doc['R'])==454
    B=bench_poly()
    for r,v in doc['E']:
        e=COM[r][None,:,None]if r<m else E[:,1,:,None]
        vanish(e,B)
    vanish(E[:,0,:,None],B)
    vanish(A,B)
    for k,C in cs.items():
        vanish(C.reshape(C.shape[0],m,-1),B)
    print('all exact polynomial annihilations',flush=True)
    # Entrywise Gram budgets imply a Loewner margin by an absolute row sum.
    margins={k:[0]*len(h)for k,h in doc['H'].items()}
    for (k,i,j),u in zip(cols,s,strict=True):
        if k!='eq':
            margins[k][i]+=u
            if j!=i:margins[k][j]+=u
    for k,H in doc['H'].items():
        r=cs[k].shape[2]
        assert len(H)==r and all(len(t)==r for t in H)
        p=max(margins[k])
        Q=fmpq_mat([[fmpq(v,D)-(fmpq(p,S) if i==j else 0)
                    for j,v in enumerate(row)]for i,row in enumerate(H)])
        assert is_psd(Q),('not PSD with entry budget',k)
    print('all exact baseline Gram budgets positive',flush=True)
    # Obtain residual polynomial b(y)-M(y)H with a shared integer scalar D.
    MAX=max(len(E),A.shape[0])
    W=[fmpz_mat(m,1)for _ in range(MAX)]
    for i,q in enumerate(E[:,0,:]):W[i]=fmpz_mat([[int(v)*D]for v in q])
    for k,H in doc['H'].items():
        C=cs[k];r=C.shape[2];ii=[(i,j)for i in range(r)for j in range(i,r)]
        h=fmpz_mat([[(2 if i<j else 1)*H[i][j]]for i,j in ii])
        for i,w in enumerate(C):
            Mat=fmpz_mat([[int(line[a,b])for a,b in ii]for line in w])
            W[i]-=Mat*h
    for i,z in doc['E']:
        for j,w in enumerate(COM[i][None,:]if i<m else E[:,1,:]):
            W[j]-=fmpz_mat([[int(q)*int(z)]for q in w])
    # Upper bound weighted coefficient sums of the two Neumann inequalities.
    R=fmpz_mat(doc['R'])
    n=R.nrows()
    Amax=[]
    Vmax=[]
    for i,p in enumerate(A):
        Ak=fmpz_mat([[int(v)*s[j]for j,v in enumerate(row)]for row in p[rr,:]])
        Pr=R*Ak
        if i==0:
            for j in range(n):Pr[j,j]-=S*T
        Amax.append(F(max(sum(abs(int(v))for v in row)for row in Pr.tolist()),S*T))
    for w in W:
        q=R*fmpz_mat([[int(w[j,0])]for j in rr])
        Vmax.append(F(max(abs(int(v[0]))for v in q.tolist()),T*D))
    rem=list(sorted(set(range(m))-set(rr)))
    RB=fmpz_mat(doc['RR']);assert RB.nrows()==RB.ncols()==len(rem)==4
    coeff=[]
    for i,U in enumerate(B):
        w=RB*fmpz_mat([[int(v)for v in row]for row in U[:,rem]])
        if i==0:
            for k in range(4):w[k,k]-=TT
        coeff.append(F(max(sum(abs(int(v))for v in row)for row in w.tolist()),TT))
    norm=lambda seq,rho:sum(t*rho**i for i,t in enumerate(seq))
    if make:
        rho=F(1,2)
        while max(norm(Amax,rho),norm(Vmax,rho),norm(coeff,rho))>F(1,2):
            rho/=2
            assert rho>=F(1,2**40)
        doc['rho']=str(rho)
    rho=F(doc['rho'])
    assert 0<rho<=F(2,3)
    assert norm(Amax,rho)<=F(1,2)
    assert norm(Vmax,rho)<=F(1,2)
    assert norm(coeff,rho)<=F(1,2)
    print('EXACT CHART on 0..'+str(rho),
          'bounds',*(float(norm(seq,rho))for seq in (Amax,Vmax,coeff)),flush=True)

def main():
    filename=sys.argv[1]
    old=json.loads(gzip.decompress(Path(filename).read_bytes()))
    if len(sys.argv)>2:
        doc=read(old,generate=True)
        verify(doc,make=True)
        with gzip.GzipFile('portable-d3-chart.json.gz','wb',mtime=0)as f:
            f.write(json.dumps(doc,separators=(',',':')).encode())
    else:
        verify(old)
if __name__=='__main__':main()
