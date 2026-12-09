"""Independent integer-gap verification for portable d=3 five-factor certificates.
All inequalities determining success are exact. Numpy inverses and eigenvalue
estimates only choose fixed-point witnesses and are independently bounded.
"""
import sys,gzip,json
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import numpy as np
from flint import fmpz_mat,fmpq_mat,fmpq
from portable_interp_low import setting
from verify_mixed5_aniso_limit import is_psd

def poly_y(M,y):
    # Return numerator and denominator, discarding one common rational factor
    # only by a proved exact arithmetic normalization.
    n=len(M)-1;p,q=y.numerator,y.denominator
    Z=fmpz_mat(M[0].nrows(),M[0].ncols())
    for i,C in enumerate(M):
        coeff=p**i*q**(n-i)
        if coeff:Z+=C*coeff
    return Z,q**n

def verify_point(y,u,v,A,W,B,S,D,detail):
    a,da=poly_y(A,y)
    w,dw=poly_y(W,y)
    Bm,db=poly_y(B,y)
    assert Bm.det()!=0
    aD=da*S;wD=dw*D
    Ap=np.asarray(a.tolist(),dtype=float)/aD
    wp=np.asarray(w.tolist(),dtype=float).ravel()/wD
    P=np.linalg.inv(Ap)
    dx=P@wp
    T=2**60
    pk=[int(round(float(st)*T))for st in dx]
    HL,HR,HD,budget,cols=detail
    X={}
    for z,(g,i,j) in enumerate(cols):
        if g=='eq':continue
        h=X.setdefault(g,[])
        h.append((i,j,F(pk[z]*budget[z],T*S),F(budget[z],S)))
    t=(y-u)/(v-u)
    eta=F(1)
    hcache={}
    for g,zs in X.items():
        a0,b0=HL[g],HR[g]
        n=len(a0)
        H1=[[F(a0[i][j],HD)*(1-t)+F(b0[i][j],HD)*t for j in range(n)]for i in range(n)]
        d0=[F(0)]*n
        for i,j,step,ba in zs:
            H1[i][j]+=step;d0[i]+=ba
            if i!=j:H1[j][i]+=step;d0[j]+=ba
        eig=np.linalg.eigvalsh(np.asarray(H1,dtype=float))[0]
        if eig<=0:return False
        r=max(d0)
        er=eig/float(r)
        if er<1.5:eta=min(eta,F(2)**int(np.floor(np.log2(er/2))))
        hcache[g]=(H1,r)
    assert eta>0
    for g,(H1,r)in hcache.items():
        cd=lcm(*(q.denominator for row in H1 for q in row),(r*eta).denominator)
        H=fmpq_mat([[int((q-(r*eta if i==j else 0))*cd)for j,q in enumerate(row)]for i,row in enumerate(H1)])
        if not is_psd(H):return False
    # All the unaffected Gram matrices interpolate between exactly positive endpoints.
    R=fmpz_mat([[int(round(float(x)*T))for x in r]for r in P])
    C=R*a
    n=C.nrows()
    for i in range(n):C[i,i]-=T*aD
    norm=max(sum(abs(int(x))for x in r)for r in C.tolist())
    if 2*norm>T*aD:return False
    z=w*(aD*T) - a*fmpz_mat([[q]for q in pk])*wD
    h=R*z
    dev=max(abs(int(h[i,0]))for i in range(n))
    return 2*F(dev,aD*wD*T*T)<eta

def main():
    doc1,doc2=[json.loads(gzip.decompress(Path(p).read_bytes()))for p in sys.argv[1:3]]
    lo,hi=F(doc1['y']),F(doc2['y']);assert 0<=lo<hi<=F(2,3)
    b0,b1=map(int,sys.argv[3:5])
    reps=[b for b in range(b0,b1+1)if lo<=F(2,b-1)<=hi]
    assert reps
    u,v,A,W,B,S,D,detail=setting(doc1,doc2,detail=True)
    print("start",u,v,len(reps),flush=True)
    bad=[]
    for b in reps:
        result=verify_point(F(2,b-1),u,v,A,W,B,S,D,detail)
        if not result:bad.append(b)
        print("exact point",b,result,flush=True)
    if bad:
        u,v,A,W,B,S,D,detail=setting(doc1,doc2,detail=True,basis_right=True)
        left=bad;bad=[]
        for b in left:
            result=verify_point(F(2,b-1),u,v,A,W,B,S,D,detail)
            if not result:bad.append(b)
            print("alternate basis exact point",b,result,flush=True)
    print('COVER',lo,hi,len(reps),'failed',bad,flush=True)
    assert not bad
if __name__=='__main__':main()
