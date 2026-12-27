"""Self-contained exact GP signing certificate. No floating-point operations."""
import json
from pathlib import Path
S=10**18
def lo(n,d):return n//d
def hi(n,d):return -((-n)//d)
def I(n):return n*S,n*S
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def mul(a,b):
    p=[i*j for i in a for j in b]
    return lo(min(p),S),hi(max(p),S)
def div(a,b):return lo(a[0],b),hi(a[1],b)
def atan(q,n):
    v=I(0)
    for j in range(n):
        d=(2*j+1)*q**(2*j+1)
        t=lo(S,d),hi(S,d)
        v=add(v,neg(t) if j%2 else t)
    d=(2*n+1)*q**(2*n+1)
    return add(v,(-hi(S,d),0) if n%2 else (0,hi(S,d)))
pi=add(mul(I(16),atan(5,32)),neg(mul(I(4),atan(239,12))))
B=(2828427124746190097,2828427124746190098)
assert B[0]**2<8*S*S<B[1]**2
def cos2(n,j):
    j=min(j,n-j)
    x=div(mul(pi,I(2*j)),n)
    x2=mul(x,x);t=I(1);z=I(1)
    for k in range(1,23):
        t=div(mul(t,x2),(2*k-1)*2*k)
        z=add(z,neg(t) if k%2 else t)
    t=div(mul(t,x2),45*46)
    return mul(I(2),add(z,(-t[1],0)))
# j=0 yields +3,1; for bipartite GP j=n/2 yields -3,-1. Otherwise two blocks are strictly bounded.
# 17 residues j*k/n in 16 equal bins give j in 1..16 with ||jk/n||<1/16;
# for n>=256 j/n<=1/16, both cosines>=cos(pi/8). 1+2cos(pi/8)>sqrt(8).
assert cos2(16,1)[0]+S>B[1]
good=[];modes=0;min_pos=10*S;test_count=0
for n in range(3,256):
    cs=[cos2(n,j) for j in range(n)]
    for k in range(1,(n-1)//2+1):
        test_count+=1
        bad=False
        for j in range(1,n):
            if n%2==0 and k%2==1 and j==n//2:continue
            a,b=cs[j],cs[k*j%n]
            v=add(I(7),mul(a,b));x=mul(B,add(a,b))
            for w in (add(v,x),add(v,neg(x))):
                modes+=1
                if w[1]<0:bad=True;break
                if w[0]<=0:
                    raise AssertionError(('unresolved determinant',n,k,j,w))
                min_pos=min(min_pos,w[0])
            if bad:break
        if not bad:good.append((n,k))
data=json.loads(Path(__file__).with_name('cert.json').read_text())
assert good==[tuple(x) for x in data['candidates']]
needed=set(good)
assert needed=={(x['n'],x['k']) for x in data['signs']}
print('classification:',test_count,'parameter pairs;',modes,'interval determinants; Ramanujan pairs:',len(good),'nonbipartite:',sum(not(n%2==0 and k%2==1) for n,k in good),'largest n:',max(n for n,k in good),'min-positive interval numerator:',min_pos,flush=True)
# Bareiss fraction-free elimination on symmetric positive definite integer 8I-A^2
# (all leading principal minors positive iff strictly positive definite).
def certify(n,k,signs):
    E=[(i,(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]+[(n+i,n+(i+k)%n) for i in range(n)]
    assert len(set(tuple(sorted(e)) for e in E))==3*n and len(signs)==3*n and set(signs)<={-1,1}
    adj=[{} for _ in range(2*n)]
    for (i,j),s in zip(E,signs):adj[i][j]=s;adj[j][i]=s
    A=[[0]*(2*n) for _ in range(2*n)]
    for i in range(2*n):
        A[i][i]=8
        for j,s in adj[i].items():
            for k,t in adj[j].items():A[i][k]-=s*t
    d=1
    for r in range(2*n):
        p=A[r][r]
        assert p>0,('not PD',n,k,r)
        for i in range(r+1,2*n):
            for j in range(i,2*n):
                z=A[i][j]*p-A[i][r]*A[r][j]
                assert z%d==0
                A[i][j]=A[j][i]=z//d
        d=p
    return 2*n
certs=0
for x in data['signs']:certs+=certify(x['n'],x['k'],[1 if b=='1' else -1 for b in x['bits']])
print('strict signed PD certificates:',len(needed),'positive Bareiss pivots:',certs)
