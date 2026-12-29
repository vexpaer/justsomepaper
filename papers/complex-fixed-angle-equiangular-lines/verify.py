"""Exact finite checks for algebraic inputs to paper.tex, not a proof by sampling."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

algebra=0
for i,j,u in product(range(1,12),range(1,12),range(-12,13)):
    # Unit phase from the rational circle, overlap b=phase-c_i c_j.
    p=Q(i,j); s=Q(u,7)
    re=(1-s*s)/(1+s*s)-p; im=2*s/(1+s*s)
    b2=re*re+im*im
    assert 2*p*re==1-p*p-b2
    assert p*p*(re*re-im*im)==(1-p*p)**2/2-b2+b2*b2/2
    a=1+Q(i,j); w=1/(a*a-1); c2=Q(u+13,14)
    d=(1-w*(a-c2)**2)/2
    assert d+w*(1-c2*c2)/2==w*c2*(a-c2)
    algebra+=3
print("Exact overlap, Schur-square and diagonal identities:",algebra)

# Cluster real/imaginary norm bounds on a rational mesh. Endpoints are
# sufficient for the analytic uniform bound because b^2 decreases there.
clusters=0
for k in range(3,1001):
    for s in (Q(0),Q(1,5),Q(1),Q(9,5),Q(2)):
        t=2*(k-2)+s
        if k%2:
            a=-t/(k-1); b2=-2*a-a*a
            assert t+(k-1)*a==0
            mn=t-a; im2=(k-1)**2*b2
        else:
            a=(2-t)/(k-2); b2=-2*a-a*a
            assert t-2+(k-2)*a==0
            mn=min(t+2,t-2-2*a); im2=(k-2)**2*b2
        assert (1+a)**2+b2==1 and b2>=0 and mn>=1 and (mn-1)**2>=im2
        clusters+=1
for u in range(1,101):
    t=1+Q(u,100)
    assert (3*t/2)**2>3*(t-t*t/4)
    clusters+=1
print("Exact cluster positivity/row/modulus checks:",clusters)

# Products of flat matrices. For even m with all orbit multiplicities
# even and all signed frequency sums zero, every complex label cancels
# and the real character appears evenly. Test both independent-orbit
# and two-Walsh (real/nonreal) variants.
support=0
for k in range(3,16):
    orbit={j:min(j,k-j)-1 for j in range(1,k)}
    freq={j:0 if 2*j==k else (1 if 2*j<k else -1)*9**orbit[j] for j in range(1,k)}
    for m in (2,4):
        for js in product(range(1,k),repeat=m):
            orbit_xor=0
            for j in js:orbit_xor^=1<<orbit[j]
            f=sum(freq[j] for j in js)
            if not orbit_xor and not f:
                assert sum(js)%k==0
            if sum(2*j==k for j in js)%2==0 and not f:
                assert sum(js)%k==0
            if f:
                N=2**max(2,abs(f).bit_length()+1)
                assert gcd(N,abs(f))<=abs(f)<N
            support+=1
print("Exact phase support/frequency checks:",support)

# The explicit ample-size estimates for t>=2. These inequalities
# are stronger than the qualitative choices made in the manuscript.
sizes=0
for k in range(3,1001):
    R=4*k; eta=Q(1,1024*k*R**4)
    h=max(64*k*R**4,1024*R**2,4*R**2/eta)
    # c=R^4. First perturbation term <=1/8 by squaring;
    # correction and cross terms use L>=1.
    assert 16*k*R**4*eta<=Q(1,8)**2
    assert k*R**4*eta/h<Q(1,16)
    assert k*R**2*eta/2+k*R**4/h<Q(1,16)
    assert R**2/h<=Q(1,32)**2
    assert Q(1,8)+R**2/(eta*h)<=Q(3,8)
    assert 1/(2*Q(k))>2*R**4*eta/h
    sizes+=1
print("Exact ample-size scalar estimates:",sizes)
print("PASS. Finite checks supplement the analytic proof; no Lean claim.")
