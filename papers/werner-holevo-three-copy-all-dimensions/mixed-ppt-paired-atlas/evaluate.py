"""Exact evaluator and independent 32-sector verification of the PPT atlas.

CLI: python evaluate.py D b d
      python evaluate.py --verify
Only Python's standard library is required.
"""
import json
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from atlas import charts, geometry, partition

S=list(product((0,1),repeat=5))
K=list(product(range(2),range(3),range(3)))
def orbit(s):
    return K.index((s[0],s[1]+s[2],s[3]+s[4]))
classes=[[i for i,s in enumerate(S) if orbit(s)==j] for j in range(18)]
ROOT=Path(__file__).resolve().parent

def solve(A,b):
    n=len(b)
    assert len(A)==n and all(len(row)==n for row in A)
    mat=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]
    for j in range(n):
        i=next(i for i in range(j,n) if mat[i][j])
        mat[j],mat[i]=mat[i],mat[j]
        q=mat[j][j]
        mat[j]=[v/q for v in mat[j]]
        for i in range(n):
            if i!=j:
                v=mat[i][j]
                if v:mat[i]=[x-v*y for x,y in zip(mat[i],mat[j])]
    return [row[-1] for row in mat]

def finite_table():
    data=json.loads((ROOT/'finite-3-4.json').read_text())
    seeds={(D,b,d):ab for D,b,d,ab in data}
    expected={(D,b,d) for d in (3,4)
              for b in range(d,d*d if d==3 else 2*d)
              for D in range(b,b*d*d)}
    assert len(data)==len(seeds)==len(expected)==594 and set(seeds)==expected
    return seeds
SEEDS=finite_table()

def select(D,b,d):
    if not D>=b>=d>=3:raise ValueError('expected integers D >= b >= d >= 3')
    x,y,z=F(1,b),F(1,d),F(1,D)
    g=geometry(x,y)
    ends=partition(*g)
    f=g[-1]
    if z<=ends[3]:grid=0
    elif b>=d*d:grid=1
    elif d>=4 and b>=2*d:grid=2
    elif d>=5:grid=3
    else:return 'finite', SEEDS[D,b,d]
    for label,grid0,sign,l,r,C,I in charts:
        if grid0==grid and (not sign or sign*f>=0) and ends[l]<=z<=ends[r]:
            return label,(C,I,C,I)
    raise AssertionError(('chart coverage failed',D,b,d,grid))

def independent_audit(D,b,d):
    label,(Cp,Ip,Cd,Id)=select(D,b,d)
    a=[F(1,D),F(1,b),F(1,b),F(1,d),F(1,d)]
    # Build the original unsymmetrized moment rows independently of the
    # symbolic checker and independently of the closed two-site formula.
    A=[[prod(a[i]+2*s[i]-1 for i in range(5) if row[i]) for s in S] for row in S]
    w=[prod(1+(2*s[i]-1)*a[i] for i in range(5)) for s in S]
    for C,I in [(Cp,Ip),(Cd,Id)]:
        assert C and len(C)==len(I) and len(set(C))==len(C) and len(set(I))==len(I)
        assert all(isinstance(j,int) and 1<=j<18 for j in C)
        assert all(isinstance(i,int) and 0<=i<18 for i in I)
    def B(i,j):
        return sum(A[classes[i][0]][k] for k in classes[j])/len(classes[j])
    p=solve([[B(i,j) for j in Cp] for i in Ip],[-A[classes[i][0]][0] for i in Ip])
    k=solve([[B(i,j) for i in Id] for j in Cd],[w[classes[j][0]] for j in Cd])
    q=[F(0)]*32;q[0]=1
    ell=[F(0)]*32
    for j,c in zip(Cp,p):
        for col in classes[j]:q[col]=c/len(classes[j])
    for i,c in zip(Id,k):
        for row in classes[i]:ell[row]=c/len(classes[i])
    moment=[sum(v*c for v,c in zip(row,q)) for row in A]
    residual=[w0-sum(v*c for v,c in zip(col,ell)) for w0,col in zip(w,zip(*A))]
    assert min(q)>=0 and min(moment)>=0 and min(ell)>=0 and min(residual[1:])>=0
    assert sum(v*c for v,c in zip(w,q))==residual[0]>0
    return label,w[0]/residual[0]

def verify():
    for point in sorted(SEEDS):
        assert independent_audit(*point)[0]=='finite'
    print('Independently verified all 594 finite cases in 32 sectors.',flush=True)
    picks={}
    for d in range(3,16):
        for b in range(d,4*d+4):
            for D in list(range(b,min(b+70,b*d*d)))+[2*b*d,b*d*d,b*b*d,b*b*d*d,2*b*b*d*d]:
                label,_=select(D,b,d)
                if label not in picks:
                    picks[label]=(D,b,d,independent_audit(D,b,d)[1])
    assert set(picks)=={r[0] for r in charts}|{'finite'},set(r[0] for r in charts)-set(picks)
    print('Independently verified a dimension triple from each of the 18 analytic charts.')
    for lab,(D,b,d,h) in picks.items():print(lab,(D,b,d),h)

if __name__=='__main__':
    import sys
    assert __debug__
    if sys.argv[1:]==['--verify']:verify()
    else:
        label,h=independent_audit(*map(int,sys.argv[1:]))
        print(f'{h} (chart {label})')
