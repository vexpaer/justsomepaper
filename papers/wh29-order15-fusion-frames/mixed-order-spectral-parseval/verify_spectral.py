"""Integer spectral multiplicities and independent trace Parseval checks."""
from fractions import Fraction as F
from math import lcm,prod,isqrt
from itertools import combinations, product
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def counts(p,l,s):
    if l==1:return [p]
    assert (p-s)%l==0 and l%2==1
    return [(p-s)//l+(s if j==0 else 0) for j in range(l)]
def conv(fs):
    L=lcm(*(l for p,l,s in fs)); a=[1]+[0]*(L-1)
    for p,l,s in fs:
        b=[0]*L
        for j,x in enumerate(a):
            for k,y in enumerate(counts(p,l,s)):b[(j+k*(L//l))%L]+=x*y
        a=b
    return a
def trace_check(fs):
    M=prod(p for p,l,s in fs);L=lcm(*(l for p,l,s in fs));a=conv(fs)
    assert sum(a)==M and len(a)==L and all(x>=0 for x in a)
    # integer Ramanujan-class sum or full cyclic autocorrelation:
    # sum_j a_j^2 = (1/L) sum_h |Tr U^h|^2, traces are exact integers.
    tr=[prod(p if h%l==0 else s for p,l,s in fs) for h in range(L)]
    assert L*sum(x*x for x in a)==sum(x*x for x in tr)
    assert L*a[0]==sum(tr)
    return M,L,a
def main():
    cases=[(5,[(11,1),(31,1)]),(5,[(19,-1),(29,-1)]),(5,[(11,1),(19,-1)]),(5,[(11,1),(19,-1),(29,-1)]),(7,[(29,1),(13,-1)]),(7,[(13,-1),(41,-1)]),(9,[(19,1),(17,-1)]),(15,[(31,1),(29,-1)])]
    for ell,ps in cases:
        fs=[(p,ell,s) for p,s in ps]
        M,L,a=trace_check(fs);m=L-1;sgn=prod(s for p,s in ps)
        formal=L*L*a[0]*(M-a[0])
        formula=m*M*M+sgn*m*(m-1)*M-m*m
        assert formal==formula
        assert F(M*M*(M-a[0]),(M*M-1)*a[0])>F(24,7)
        print('R417 trace identity',ell,M,'multiplicities',a,'weighted sum',formula)
    local=[]; n=0
    for p in range(3,400):
        if not prime(p):continue
        for s in (1,-1):
            for l in range(3,p+2,2):
                if (p-s)%l:continue
                c=counts(p,l,s);assert sum(c)==p and min(c)>=0
                if l>=5 and (p,l,s)!=(11,5,1):assert F(max(c),p)<=F(7,31)
                if l==3:assert F(max(c),p)<=F(3,7)
                local.append((p,l,s));n+=1
    # Test variable orders and every phase on all pairs of small distinct primes;
    # the proof covers arbitrary size and factors.
    t=0
    for u,v in combinations([x for x in local if x[0]<=83],2):
        if u[0]==v[0] or max(u[1],v[1])<5:continue
        M,L,a=trace_check([u,v])
        assert F(max(a),M)<=F(7,31);t+=L
    assert F(1857202,10**6)**2>F(24,7)
    assert F(3,11)*F(3,7)<F(7,31)
    print('local spectra',n,'mixed-order phase entries',t,'R417 exact identities',len(cases),'PASS')
if __name__=='__main__':main()
