"""Exact subinterval charts with a verified dyadic recentering."""
import sys,json,gzip
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import numpy as np
from flint import fmpq_mat,fmpz_mat
from portable_interp_low import setting,poly_B,mnorm
from portable_integer_strict_low import poly_y
from verify_mixed5_aniso_limit import is_psd

def bounds(y0,y1,u,v,A,W,B,S,D,detail):
    mid=(y0+y1)/2
    am,ad=poly_y(A,mid); wm,wd=poly_y(W,mid)
    Ap=np.asarray(am.tolist(),dtype=float)/(ad*S)
    wp=np.asarray(wm.tolist(),dtype=float).ravel()/(wd*D)
    P=np.linalg.inv(Ap)
    X=P@wp
    T=2**60
    pk=[int(round(float(x)*T))for x in X]
    HL,HR,HD,budget,cols=detail
    touched={}
    for z,(g,i,j) in enumerate(cols):
        if g!='eq':touched.setdefault(g,[]).append((i,j,F(pk[z]*budget[z],T*S),F(budget[z],S)))
    hcache={};eta=F(1)
    for q in [y0,y1]:
        t=(q-u)/(v-u)
        for g,zs in touched.items():
            a0,b0=HL[g],HR[g];n=len(a0)
            H1=[[F(a0[i][j],HD)*(1-t)+F(b0[i][j],HD)*t for j in range(n)]for i in range(n)]
            d0=[F(0)]*n
            for i,j,step,ba in zs:
                H1[i][j]+=step;d0[i]+=ba
                if i!=j:H1[j][i]+=step;d0[j]+=ba
            eig=np.linalg.eigvalsh(np.asarray(H1,dtype=float))[0]
            if eig<=0:return False,float(eig),0,0
            r=max(d0)
            er=eig/float(r)
            if er<1.5:eta=min(eta,F(2)**int(np.floor(np.log2(er/2))))
            hcache[q,g]=(H1,r)
    Xq=fmpz_mat([[q]for q in pk])
    dW,Wq=poly_B([W[i]*(S*T)-(A[i]*Xq*D if i<len(A) else fmpz_mat(W[i].nrows(),1))for i in range(len(W))],y0,y1)
    dA,Aq=poly_B(A,y0,y1)
    dB,Bq=poly_B(B,y0,y1)
    pp=fmpz_mat([[int(round(float(x)*T))for x in r]for r in P])
    invB=np.linalg.inv(np.asarray((Bq[0]+Bq[-1]).tolist(),float)/(2*dB))
    qq=fmpz_mat([[int(round(float(x)*T))for x in r]for r in invB])
    def how_far(Q,seq,den,ident):
        v=0
        for X in seq:
            Z=Q*X
            if ident:
                for i in range(Z.nrows()):Z[i,i]-=den*T
            v=max(v,int(mnorm(Z)))
        return F(v,den*T)
    ae=how_far(pp,Aq,dA*S,True)
    be=how_far(qq,Bq,dB,True)
    we=how_far(pp,Wq,dW*D*S*T,False)
    if ae>=1 or be>=1 or we>=eta*(1-ae):return False,float(ae),float(be),float(we/eta)
    for H,r in hcache.values():
        cd=lcm(*(q.denominator for row in H for q in row),(r*eta).denominator)
        Q=fmpq_mat([[int((q-(r*eta if i==j else 0))*cd)for j,q in enumerate(row)]for i,row in enumerate(H)])
        if not is_psd(Q):return False,float(ae),float(be),float(we/eta)
    return True,float(ae),float(be),float(we/eta)

def main():
    old,new=[json.loads(gzip.decompress(Path(p).read_bytes()))for p in sys.argv[1:3]]
    u,v,A,W,B,S,D,detail=setting(old,new,detail=True)
    a0,b0=(map(F,sys.argv[3:5]))if len(sys.argv)>3 else (u,v)
    assert u<=a0<b0<=v
    todo=[(a0,b0,0)];bad=[];verified=[]
    while todo:
        a,b,n=todo.pop()
        good,*d=bounds(a,b,u,v,A,W,B,S,D,detail)
        print('CENTER',a,b,good,d,flush=True)
        if good:verified.append((a,b))
        elif n<7:
            mid=(a+b)/2;todo.extend([(mid,b,n+1),(a,mid,n+1)])
        else:bad.append((a,b))
    print('ALL',a0,b0,'verified',len(verified),'bad',bad,flush=True)
    assert not bad
if __name__=='__main__':main()
