"""Certify [u,v] by affine interpolation of two positive endpoint Gram tuples.
Candidate inverses come from double linear algebra and are certified exactly.
"""
from pathlib import Path
from math import comb,lcm
import gzip,json,sys
from fractions import Fraction as F
import numpy as np
from flint import fmpz_mat,fmpq_mat,fmpq
from portable_chart import read,bench_poly,vanish,COM,m
from verify_mixed5_aniso_limit import is_psd

def fp(q):return float(F(q))
def qmat(X):
    return fmpq_mat([[fmpq(a.numerator,a.denominator)if isinstance(a,F) else fmpq(a)for a in row]for row in X])
def mnorm(X):return max(sum(abs(q)for q in row)for row in X.tolist())
def Bernstein(n,u,v):
    # Conversion of power coefficients in y to degree-n Bernstein
    # coefficients under y=u+(v-u)t. Tensor with exact matrix data.
    out=[[sum(F(comb(k,j)*comb(i,j),comb(n,j))*u**(k-j)*(v-u)**j
             for j in range(min(i,k)+1))for k in range(n+1)]for i in range(n+1)]
    D=lcm(*(q.denominator for row in out for q in row))
    return D,[[int(q*D)for q in row]for row in out]
def poly_B(In,u,v):
    n=len(In)-1;D,C=Bernstein(n,u,v)
    return D,[sum((a*M for a,M in zip(row,In)if a),fmpz_mat(In[0].nrows(),In[0].ncols()))for row in C]
def setting(doc,other,detail=False,basis_right=False):
    assert set(doc['H'])==set(other['H'])
    left,right=F(doc["y"]),F(other["y"])
    assert 0<=left<right<=F(2,3)
    D=2**110
    mat=lambda P:{k:[[int(round(F(x)*D))for x in row]for row in H]for k,H in P['H'].items()}
    def eq(P):
        assert len({i for i,v in P['E']})==len(P['E'])
        assert all(type(i) is int and 0<=i<=m for i,v in P['E'])
        return {i:int(round(F(v)*D))for i,v in P['E']}
    HL,HR=mat(doc),mat(other)
    EL,ER=eq(doc),eq(other)
    pivot=other if basis_right else doc
    Seed={'y':'0','H':HL,'E':list(EL.items()),'rows':pivot['rows'],'columns':pivot['columns']}
    G,E,A=read(Seed)
    # Build an integer common numerator for the two endpoint affine baseline.
    X=lcm(left.denominator,right.denominator)
    ia,ib=int(left*X),int(right*X); diff=ib-ia
    coeffD=diff*D
    M=max(len(A)+1,len(E)+1)
    W=[fmpz_mat(m,1)for _ in range(M)]
    for i,q in enumerate(E[:,0,:]):W[i]=fmpz_mat([[int(t)*coeffD]for t in q])
    for name,C in G.items():
        L,H=HL[name],HR[name]
        pos=[(i,j)for i in range(len(L))for j in range(i,len(L))]
        U0=fmpz_mat([[(2 if i!=j else 1)*(ib*L[i][j]-ia*H[i][j])]for i,j in pos])
        U1=fmpz_mat([[(2 if i!=j else 1)*X*(H[i][j]-L[i][j])]for i,j in pos])
        for i,z in enumerate(C):
            T=fmpz_mat([[int(g[a,b])for a,b in pos]for g in z])
            W[i]-=T*U0
            W[i+1]-=T*U1
    for j in set(EL)|set(ER):
        L,H=EL.get(j,0),ER.get(j,0)
        for i,k in enumerate(COM[j][None,:] if j<m else E[:,1,:]):
            W[i]-=fmpz_mat([[int(p)*(ib*L-ia*H)]for p in k])
            W[i+1]-=fmpz_mat([[int(p)*X*(H-L)]for p in k])
    B=bench_poly()
    vanish(E[:,0,:,None],B);vanish(A,B)
    for C in G.values():vanish(C.reshape(C.shape[0],m,-1),B)
    for j in set(EL)|set(ER):
        vanish(COM[j][None,:,None]if j<m else E[:,1,:,None],B)
    # Validate same positive additive perturbation budget at both ends.
    Hmin={}
    for name,L in HL.items():
        H=HR[name]
        eig=lambda q:float(np.linalg.eigvalsh(np.array(q,dtype=float)/D)[0])
        z=min(eig(L),eig(H))
        assert z>0
        Hmin[name]=F(2)**int(np.floor(np.log2(z*0.96)))
    S=2**72
    s=[]
    rr=Seed['rows']
    for k,a,b in Seed['columns']:
        if k=='eq':s.append(S)
        else:s.append(int(Hmin[k]*S/len(HL[k])))
    assert min(s)>0
    margin={k:[0]*len(v)for k,v in HL.items()}
    for (k,a,b),p in zip(Seed['columns'],s):
        if k=='eq':continue
        margin[k][a]+=p
        if a!=b:margin[k][b]+=p
    for HH in (HL,HR):
        for name,v in HH.items():
            p=max(margin[name])
            K=fmpq_mat([[fmpq(q,D)-(fmpq(p,S)if i==j else 0)for j,q in enumerate(row)]for i,row in enumerate(v)])
            assert is_psd(K)
    rem=list(sorted(set(range(m))-set(rr)))
    Abase=[fmpz_mat([[int(x)*s[j]for j,x in enumerate(row)]for row in Y[rr,:]])for Y in A]
    Wbase=[fmpz_mat([[int(q[i,0])]for i in rr])for q in W]
    Bbase=[fmpz_mat([[int(x)for x in row]for row in M[:,rem]])for M in B]
    if detail: return left,right,Abase,Wbase,Bbase,S,coeffD,(HL,HR,D,s,Seed["columns"])
    return left,right,Abase,Wbase,Bbase,S,coeffD
def dyadic_inverse(center):
    P=np.linalg.inv(np.asarray(center.tolist(),dtype=float))
    # Matrix powers at the evaluation point have been normalized by their
    # common integer denominator separately, outside this helper.
    return P
def check_interval(A,W,B,S,D,u,v,split=0.5):
    d,AA=poly_B(A,u,v)
    dB,BB=poly_B(B,u,v)
    dW,WW=poly_B(W,u,v)
    def pre(C,norm):
        mid=(C[0]+C[-1])
        P=np.linalg.inv(np.asarray(mid.tolist(),dtype=float)/(2*norm))
        Pscale=2**63
        return Pscale,fmpz_mat([[int(round(float(x)*Pscale))for x in q]for q in P])
    T,P=pre(AA,d*S)
    Tq,Q=pre(BB,dB)
    def good(P,T,inp,denom,M):
        v=F(0)
        for X in inp:
            Z=P*X
            if M:
                for i in range(len(Z.tolist())):Z[i,i]-=denom*T
            v=max(v,F(int(mnorm(Z)),denom*T))
        return v
    a=good(P,T,AA,d*S,True)
    b=good(Q,Tq,BB,dB,True)
    c=good(P,T,WW,dW*D,False)
    print('CHECKED',u,v,'bounds',float(a),float(b),float(c),flush=True)
    return a<1 and b<1 and a+c<=1

def main():
    series=[json.loads(gzip.decompress(Path(file).read_bytes()))for file in sys.argv[1:]]
    for old,new in zip(series,series[1:]):
        u,v,A,W,B,S,D=setting(old,new)
        print('Affine exact baseline',u,v,'coeff lengths',len(A),len(W),len(B),flush=True)
        queue=[(u,v,0)];bad=[];verified=[]
        while queue:
            a,b,n=queue.pop(0)
            if check_interval(A,W,B,S,D,a,b):verified.append((a,b))
            elif n<4:
                mid=(a+b)/2
                queue.extend([(a,mid,n+1),(mid,b,n+1)])
            else:bad.append((a,b))
        print('RESULT',u,v,'verified',verified,'bad',bad,flush=True)
        assert not bad
if __name__=='__main__':main()
