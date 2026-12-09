"""Independent exact spot audit with the unsubdivided 32x32 sector operator."""
from fractions import Fraction as F
from itertools import product
from math import prod
S=list(product((0,1),repeat=5))
G=list(product(range(2),range(3),range(3)))
def orbit(s):
    return G.index((s[0],s[1]+s[2],s[3]+s[4]))
classes=[[i for i,s in enumerate(S) if orbit(s)==j] for j in range(18)]

def solve(A,b):
    a=[row+[v] for row,v in zip(A,b)]
    for j in range(len(A)):
        i=next(i for i in range(j,len(A)) if a[i][j])
        a[j],a[i]=a[i],a[j]
        q=a[j][j]
        a[j]=[v/q for v in a[j]]
        for i in range(len(A)):
            if i!=j:
                v=a[i][j]
                a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]

def audit(D,b,d):
    z,x,y=(1/F(k) for k in (D,b,d))
    args=[z,x,x,y,y]
    A=[[prod(args[i]+2*s[i]-1 for i in range(5) if row[i]) for s in S] for row in S]
    w=[prod(1+(2*s[i]-1)*args[i] for i in range(5)) for s in S]
    P=x*x*y*y
    E=1+2*x+y*y
    r=(P,x*x*y,x*y*y,(x*x*(1+y*y)+2*x*y*y)/E)
    k=sum(z>f for f in r)
    I0=[1,3,5,7,9,11,13,15,17]
    I=[I0,I0[:-1],I0[:-2],[1,3,5,7,9,11],[1,3,5,9,11]][k]
    C=[list(range(9,18)),list(range(10,18)),list(range(11,18)),
       [11,13,14,15,16,17],[13,14,15,16,17]][k]
    rows=[classes[i][0] for i in I]
    B=[[sum(A[i][g] for g in classes[j])/len(classes[j]) for j in C] for i in rows]
    coeff=solve(B,[-A[i][0] for i in rows])
    lam=solve([list(row) for row in zip(*B)],[w[classes[j][0]] for j in C])
    q=[F(0)]*32;q[0]=1
    l=[F(0)]*32
    for j,c in zip(C,coeff):
        for col in classes[j]:q[col]=c/len(classes[j])
    for j,c in zip(I,lam):
        for row in classes[j]:l[row]=c/len(classes[j])
    m=[sum(p*q0 for p,q0 in zip(row,q)) for row in A]
    red=[w0-sum(v*c for v,c in zip(col,l)) for w0,col in zip(w,zip(*A))]
    assert min(q)>=0 and min(m)>=0 and min(l)>=0 and min(red[1:])>=0
    assert sum(v*c for v,c in zip(q,w))==red[0]
    a=(16*P,8*x*x*(1-2*y)*(1+y),8*x*(1+x)*(2*y-2*y*y-x),4*x*x*E)
    D0=(1-x)**2*(1-y)**2*((1+2*x)**2*(1+2*y)**2+1-2*z)
    assert red[0]==D0+sum(v*max(z-t,0) for v,t in zip(a,r))
    return k,w[0]/red[0]

if __name__=='__main__':
    assert __debug__
    samples=[(D,9,3) for D in (900,729,400,243,150,81,60,12,9)]
    samples += [(D,1021,7) for D in (1021,2042,50000,500001,100000001)]
    samples += [(117,16,4),(9,9,3)]
    done=set()
    for p in samples:
        k,h=audit(*p);done.add(k)
        print(f'{p}: chamber {k+1}, 32-sector certificates, h={h}')
    assert done==set(range(5))
    assert audit(60,9,3)[1]==F(12744,66391)
    assert audit(12,9,3)[1]==F(528,2923)
    assert audit(9,9,3)[1]==F(16,91)
