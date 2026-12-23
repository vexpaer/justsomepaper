"""Independent exact arithmetic for the dimension-29 lift and Zauner count.
All arithmetic uses Python integers in Z[z]/(1+z+...+z^28).
"""
from itertools import product
from fractions import Fraction
p=29

def red(v):
    z=v[-1]
    return tuple(a-z for a in v[:-1])+(0,)
def add(v,w):return tuple(a+b for a,b in zip(v,w))
def scale(v,a):return tuple(a*x for x in v)
def rot(v,k):
    k%=p
    return v[-k:]+v[:-k] if k else v
def mul(v,w):
    a=[0]*p
    for i,b in enumerate(v):
        if b:
            for j,c in enumerate(w):
                if c:a[(i+j)%p]+=b*c
    return red(a)
zero=(0,)*p;one=(1,)+(0,)*(p-1)
G=red(tuple(sum(j*j%p==k for j in range(p)) for k in range(p)))
assert mul(G,G)==scale(one,p)

# B_{jk}= z^{-2j^2+jk}, U_F=-B/G. Multiply by B using rotations.
exponents=[[(-2*j*j+j*k)%p for k in range(p)] for j in range(p)]
current=[[one if i==j else zero for j in range(p)] for i in range(p)]
power_G=one
for h in range(1,16):
    nxt=[]
    for i in range(p):
        row=[]
        for j in range(p):
            out=[0]*p
            for k in range(p):
                v=rot(current[i][k],exponents[k][j])
                for r,x in enumerate(v):out[r]+=x
            row.append(red(out))
        nxt.append(row)
    current=nxt
    power_G=mul(power_G,G)
    if h<15:
        tr=red(tuple(sum(current[i][i][r] for i in range(p)) for r in range(p)))
        assert tr==scale(power_G,(-1)**(h+1)),h
    else:
        assert all(current[i][j]==(scale(power_G,-1) if i==j else zero) for i in range(p) for j in range(p))
    print("exact cyclotomic power",h,"PASS",flush=True)

def mm(A,B):
    return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))
F=(0,-1,1,4);I=(1,0,0,1);C=I;H=[]
for k in range(1,16):
    C=mm(C,F);H.append(C)
    if k==3:assert C==(25,14,15,27)
    if k==5:assert C==(2,23,6,26)
assert C==I and len(set(H))==15
negI=(28,0,0,28);h=(28,25,0,1)
assert mm(h,h)==I and mm(mm(h,F),h)==H[-2]
G0=set(H)|{mm(negI,x) for x in H};G1={mm(h,x) for x in G0};assert len(G0)==len(G1)==30 and not (G0&G1)
# The candidates preserving the two specified orbit labels are finite;
# their exclusions are certified by the independent interval checker.
def orbit(v):
    return {( (f[0]*v[0]+f[1]*v[1])%p,(f[2]*v[0]+f[3]*v[1])%p) for f in G0}
cands={(a,b,c,d) for (a,c),(b,d) in product(orbit((1,0)),orbit((0,1))) if (a*d-b*c)%p in (1,p-1)}
assert G0|G1 <= cands and len(G0|G1)==60
assert (p*p*2*p*(p*p-1))//15==2731568
print('exact symplectic powers, candidate count',len(cands),'and stabilizer orbit arithmetic PASS')
