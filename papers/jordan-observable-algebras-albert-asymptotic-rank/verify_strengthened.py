"""Exact rational log lower bounds and dimension/fiber checks."""
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict

@lru_cache(None)
def raw(x):
    z=(x-1)/(x+1)
    t=sum((z**(2*j+1)/F(2*j+1) for j in range(36)), F(0))*2
    return t,t+2*z**73/(73*(1-z*z))

@lru_cache(None)
def ln(x):
    x=F(x)
    if x<1:
        a,b=ln(1/x)
        return -b,-a
    k=0
    while x>=2:
        x/=2
        k+=1
    a,b=raw(x)
    c,d=raw(F(2))
    return a+k*c,b+k*d

def h_low(p):
    return -sum((u*ln(u)[1] for u in p if u),F(0))

def lower(rows, p, v):
    assert sum(p)==1
    h=[]
    for j in range(3):
        m=defaultdict(F)
        for row,f in zip(rows,p):
            m[row[j]]+=f
        h.append(h_low(m.values()))
    return min(h)+sum((f*l for f,l in zip(p,v)),F(0))

def mat_rank(rows):
    M=[list(map(F,r)) for r in rows]
    k=0
    for j in range(len(M[0])):
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None: continue
        M[i],M[k]=M[k],M[i]
        for r in range(k+1,len(M)):
            v=M[r][j]/M[k][j]
            M[r]=[a-v*b for a,b in zip(M[r],M[k])]
        k+=1
    return k

def unique(rows):
    mat=[[int(r[j]==i) for r in rows] for j in range(3) for i in set(r[j] for r in rows)]
    assert mat_rank(mat)==len(rows)
    return rows

e=lambda q:F(3,4)*ln(F(q))[0]
alt=ln(F(3))[0]+ln(F(2))[0]/12
C=lower(unique([(0,0,0),(0,1,1),(1,0,1),(1,1,2)]),
        [F(6,125),F(47,125),F(47,125),F(1,5)], [e(2),e(6),e(6),alt])
W=lower(unique([(0,2,1),(2,0,1),(1,1,1),(1,2,0),(2,1,0)]),
        [F(29,1000),F(29,1000),F(62,125),F(223,1000),F(223,1000)],
        [e(3),e(3),e(2)+alt,e(6),e(6)])
G=lower(unique([(0,4,1),(4,0,1),(2,2,1),(2,4,-1),(4,2,-1)]),
        [F(1,40),F(1,40),F(229,500),F(123,500),F(123,500)],[e(5),e(5),W,C,C])
a=F(69,500)
D=h_low([a/3,2*(1-a)/3,(1+a)/3])+a*e(10)+(1-a)*G
T=h_low([F(1,3),F(2,3)])+G
for name,l,v in zip('CWGDT',[C,W,G,D,T],['7.01696','8.72114','14.93736','29.86649','28.22985']):
    assert l>ln(F(v))[1],name
print('Five exact entropy bounds verified, including Cartan > 29.86649 and Albert trace > 28.22985.')

count=0
for n0,n1,kind in [(5,10,'M'),(20,32,'S'),(6,14,'Q')]:
    for traceless,lo in [(False,n0),(True,n1)]:
        for n in range(lo,64):
            a=(2*n+traceless)//3 if kind=='M' else (n+1)//3
            b=n-(a if kind=='M' else 2*a)
            s=2 if kind=='Q' else 1
            m=(s*a-traceless)**2*s*b
            dim={'M':n*n,'S':n*(n+1)//2,'Q':n*(2*n-1)}[kind]-traceless
            assert 81*m**3>dim**4,(kind,traceless,n,a,b)
            count+=1
for kind,factor,dim in [('M',4,64**2),('S',1,64*65//2),('Q',8,2*64**2)]:
    assert 81*(F(factor)*(F(59,3)**3))**3>dim**4,kind
    count+=1
print(f'{count} exact dimensional comparisons verified.')

