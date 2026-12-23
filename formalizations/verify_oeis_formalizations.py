"""Exact finite independent arithmetic checks; not a substitute for Lean."""
from math import comb, factorial, isqrt
from pathlib import Path
import re
import urllib.request

# Read-only public data download. No OEIS account, edit, or submission.
SOURCES = {f"a{n}": f"https://oeis.org/A{n}/internal" for n in (383410, 379458)}
SOURCES.update({f"b{n:06d}": f"https://oeis.org/A{n:06d}/b{n:06d}.txt" for n in (326602, 371798, 5649, 217061)})
for filename, url in SOURCES.items():
    if not Path(filename).exists():
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "OEIS arithmetic audit"}), timeout=30) as response:
            Path(filename).write_bytes(response.read())

def bfile(path):
    return dict(tuple(map(int,l.split())) for l in Path(path).read_text().splitlines() if re.fullmatch(r'\s*\d+\s+-?\d+\s*',l))

def listed(n):
    fields = re.findall(r'%[STU]\s+([\d,\-\s]+)</tt>',Path(f'a{n}').read_text())
    return [int(x) for x in ''.join(fields).replace('\n','').split(',') if x.strip()]

# A326602: directly expand each rational summand, by positive/negative-binomial coefficients.
def hanna(N):
    a=[0]*(2*N+1)
    for n in range(2*N+1):
        if n==0:
            for k in range(2*N+1):a[k]+=(-1)**k
            continue
        for j in range(n+1):
            d=n+j*(2*n-1)
            if d>2*N:break
            for k in range((2*N-d)//(2*n+1)+1):
                a[d+k*(2*n+1)]+=comb(n,j)*(-1)**k*comb(n+k,k)
    assert all(v==0 for v in a[1::2])
    return a[::2]
a=hanna(300); b=bfile('b326602')
assert all(a[i]==b[i] for i in range(len(a)))
assert all(v%2==(isqrt(i)**2==i) for i,v in b.items())
print('A326602: 301 exact rational-series coefficients; all',len(b),'published parity checks')

# A383410: direct triangular recurrence versus Stirling formula.
N=16;K=16
S=[[0]*(N+1) for _ in range(N+1)];S[0][0]=1
for n in range(1,N+1):
    for m in range(1,n+1):S[n][m]=S[n-1][m-1]+m*S[n-1][m]
def array383(r):
    a=[[r**k for k in range(K+N+1)]]
    for n in range(1,N+1):
        a.append([sum(comb(n-1,i)*comb(k+1,j)*a[i][j] for i in range(n) for j in range(k+2)) for k in range(K+N-n+1)])
    return a
count=0
for r in range(5):
    a=array383(r)
    for n in range(N+1):
        for k in range(K+1):
            assert a[n][k]==sum(comb(m+r,r)*factorial(m)*S[n][m]*(m+r)**k for m in range(n+1))
            count+=1
    if r==1:
        terms=[a[n][d-n] for d in range(N+1) for n in range(d+1)]
        assert terms[:len(listed(383410))]==listed(383410)
        b=bfile('b005649');assert all(a[n][0]==b[n] for n in range(N+1))
print('A383410:',count,'recurrence/closed-form cases,',len(listed(383410)),'public array terms, 17 A005649 terms')

# A379458: row recurrence versus independent exponential-series ODE.
N=40;K=10
def flow(c):
    p=[0]*(N+2);h=[0]*(N+2);h[0]=1
    for n in range(N+1):
        p[n+1]=(n==0)+(c-1)*p[n]+sum(comb(n,i)*p[i]*p[n-i+1] for i in range(1,n+1))
        h[n+1]=sum(comb(n,i)*p[i+1]*h[n-i] for i in range(n+1))
    return h
count=0
for c in [-2,-1,0,1,2,3,4]:
    a=[[1]*(K+N+1)];h=flow(c)
    for n in range(1,N+1):
        prev=a[-1];a.append([prev[k+1]+c*sum((factorial(k+1)//factorial(j))*prev[j] for j in range(k+1)) for k in range(len(prev)-1)])
    for n in range(N+1):
        assert a[n][0]==h[n+1];count+=1
    if c==2:
        terms=[a[n][d-n] for d in range(K+1) for n in range(d+1)]
        assert terms[:len(listed(379458))]==listed(379458)
        b=bfile('b217061');assert all(h[n]==v for n,v in b.items() if n<len(h))
        print('A217061 matched',sum(n<len(h) for n in b),'b-file terms')
print('A379458:',count,'independent ODE coefficients,',len(listed(379458)),'public array terms')

# A371798: direct binomial formula against linear GF identity with sqrt(1-4x).
N=300
s=[1]+[-2*comb(2*n-2,n-1)//n for n in range(1,N+1)]
# coefficient for sqrt is -2 Catalan(n-1); use exact division
def conv(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
assert conv(s,s)==[1,-4]+[0]*(N-1)
for q in [-3,-2,-1,0,1,2,3]:
    a=[1]+[sum(q**k*comb(2*n-2*k-1,n-2*k) for k in range(n//2+1)) for n in range(1,N+1)]
    d=[(2-q)*v+ (2*q*s[i-1] if i else 0) + (q if i==0 else -4*q if i==1 else 0) for i,v in enumerate(s)]
    assert conv(d,a)==[2]+s[1:]
    if q==-1:
        b=bfile('b371798');assert all(a[n]==b[n] for n in range(N+1))
        # Check distinct published alternative formula.
        assert all(a[n]==sum((-2)**k*comb(2*n+k+1,n-k) for k in range(n+1)) for n in range(N+1))
print('A371798:',7*(N+1),'linear-GF coefficients; 301 independent binomial formula and b-file checks')
